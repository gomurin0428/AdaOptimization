#!/usr/bin/env python3
"""Deal the mutants to the parallel jobs of the mutation workflow.

Usage: mutation_shards.py [--since REF] [--mutate FILE]... --plan
       mutation_shards.py [--since REF] [--mutate FILE]... K/N [OPTION]...

The first form prints the shards to run, as a JSON list of "K/N": a job for
about 400 lines, but no more than 20. It needs git only, not AdaMutant.

The second form runs AdaMutant (tests/adamutant_run.sh, with the OPTIONs) on
the mutants of shard K of N, out of those that "adamutant list" reports. The
small files share a shard; a file with many mutants goes to several, each
with some of the mutators, so that every shard has about the same amount of
work. Every mutant runs in exactly one shard, also in a file added later.

With --since, only the lines count that changed since the merge base of REF
and HEAD, as in AdaMutant. With --mutate, only the files named count.
"""

import argparse
import json
import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

from mutation_units import mutated_units

ROOT = Path(__file__).resolve().parents[1]
CONFIG = ROOT / "adamutant.toml"
SHARD_CONFIG = ROOT / "adamutant-shard.toml"
MOST_SHARDS = 20  # what GitHub runs at once for a free account
LINES_PER_SHARD = 400
# "#12 src/optimization-qp.adb:82:27 ArithmeticOperator + -> -"; mutants that
# AdaMutant ignores end with "(ignored)" and do not run.
MUTANT = re.compile(r"^#\d+ (\S+):\d+:\d+ (\w+)\b(?!.*\(ignored\)$)", re.M)
# AdaMutant leaves out the mutants of the first that the second makes too, so
# they stay together.
TOGETHER = {"LogicalOperator": "ConditionalExpression"}
# The tests hardly ever detect a contract that says less, so the proof runs.
CONTRACTS = {"ConjunctDeletion", "AssertionDeletion"}
# The seconds that a mutant of each file took on a runner in January 2027, on
# average, with four of them at a time. What a specification says matters to
# many subprograms, and the proof of its mutants takes one after the other.
SECONDS = {
    "optimization_c.adb": 15,  # not proved
    "optimization-certificates.ads": 90,
    "optimization-certificates.adb": 100,
    "optimization-flow.ads": 50,
    "optimization-flow.adb": 45,
    "optimization-linalg.ads": 185,
    "optimization-linalg.adb": 75,
    "optimization-mip.ads": 55,
    "optimization-mip.adb": 60,
    "optimization-qp.adb": 65,
    "optimization-tableau.ads": 205,
    "optimization-tableau.adb": 30,
}
# For the files that are not in this list
SECONDS_SPEC, SECONDS_BODY = 150, 50


def output(*command: str) -> str:
    result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE,
                            text=True)
    if result.returncode != 0:
        sys.exit(f"{command[0]} failed")
    return result.stdout


def mutated_files() -> list[str]:
    return sorted([f"src/{name}" for name in mutated_units()]
                  + [path.relative_to(ROOT).as_posix()
                     for path in (ROOT / "src" / "c_api").glob("*.adb")])


def plan(files: list[str], since: str | None) -> list[str]:
    if since is None:
        lines = sum(len((ROOT / name).read_bytes().splitlines())
                    for name in files)
    else:
        lines = sum(int(line.split("\t")[0]) for line in output(
            "git", "diff", "--numstat", f"{since}...HEAD", "--",
            *files).splitlines())
    shards = min(MOST_SHARDS, -(-lines // LINES_PER_SHARD))
    return [f"{shard}/{shards}" for shard in range(1, shards + 1)]


def work_of(file: str, mutator: str) -> float:
    """What a mutant costs, compared with the others"""
    seconds = SECONDS.get(
        Path(file).name,
        SECONDS_SPEC if file.endswith(".ads") else SECONDS_BODY)
    return seconds * (
        2 if file.endswith(".adb") and mutator in CONTRACTS else 1)


def hands_of(work: Counter[str], count: int) -> list[list[str]]:
    """The mutators in COUNT parts with about the same work"""
    hands: list[list[str]] = [[] for _ in range(count)]
    for mutator, _ in sorted(work.items(), key=lambda m: (-m[1], m[0])):
        min(hands, key=lambda hand: sum(work[m] for m in hand)).append(mutator)
    return hands


def deal_up_to(work: dict[str, Counter[str]],
               most: float) -> list[tuple[list[str], list[str], bool]]:
    """Shards with no more work than MOST, if a mutator has no more in a file"""
    groups: list[tuple[list[str], Counter[str]]] = []
    for file, own in sorted(work.items(),
                            key=lambda w: (-w[1].total(), w[0])):
        for files, shared in groups:
            if shared.total() + own.total() <= most:
                files.append(file)
                shared.update(own)
                break
        else:
            groups.append(([file], Counter(own)))

    dealt = []
    for files, shared in groups:
        for count in range(1, len(shared) + 1):
            hands = hands_of(shared, count)
            largest = max(sum(shared[m] for m in hand) for hand in hands)
            if largest <= max(most, *shared.values()):
                break
        for hand in hands:
            hand += [m for m, with_ in TOGETHER.items() if with_ in hand]
            dealt.append((sorted(files), sorted(hand), hand is hands[0]))
    return dealt


def deal(mutants: Counter[tuple[str, str]],
         shards: int) -> list[tuple[list[str], list[str], bool]]:
    """The files and the mutators of each shard, and whether it is the first
    one with these files: no more shards than SHARDS, and the one with the
    most work has as little as possible"""
    work: dict[str, Counter[str]] = {}
    for (file, mutator), count in mutants.items():
        work.setdefault(file, Counter())[TOGETHER.get(mutator, mutator)] += (
            count * work_of(file, mutator))
    most = sum(own.total() for own in work.values()) / shards
    while len(dealt := deal_up_to(work, most)) > shards:
        most *= 1.01
    return dealt


def run(shard: int, shards: int, files: list[str], since: str | None,
        options: list[str]) -> int:
    listed = MUTANT.findall(output(
        os.environ.get("ADAMUTANT", "adamutant"), "list",
        *(["--since", since] if since else [])))
    dealt = deal(Counter(m for m in listed if m[0] in files), shards)
    if shard > len(dealt):
        print("no mutants for this shard")
        return 0
    mine, mutators, first = dealt[shard - 1]
    config = CONFIG.read_text(encoding="utf-8")
    SHARD_CONFIG.write_text(f"mutators = {json.dumps(mutators)}\n{config}",
                            encoding="utf-8", newline="\n")
    print(f"shard {shard} of {shards}: {' '.join(mine)}; "
          f"{', '.join(mutators)}", flush=True)
    # One shard for each file looks for where the proof proves anything
    # (tests/mutant_prove.py).
    units = {Path(name).name for name in mine} & mutated_units()
    environment = dict(os.environ, ADAOPT_MUTATION_UNITS=" ".join(
        sorted(units) if first else []))
    return subprocess.run(
        ["sh", "tests/adamutant_run.sh", "--config", SHARD_CONFIG.name,
         *(["--since", since] if since else []),
         *(word for name in mine for word in ("--mutate", name)), *options],
        cwd=ROOT, env=environment).returncode


def main() -> int:
    parser = argparse.ArgumentParser(
        usage=__doc__.split("Usage: ")[1].split("\n\n")[0])
    parser.add_argument("--since")
    parser.add_argument("--mutate", action="append", default=[])
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("shard", nargs="?")
    arguments, options = parser.parse_known_args()
    known = mutated_files()
    if unknown := set(arguments.mutate) - set(known):
        sys.exit(f"adamutant.toml does not mutate {' '.join(sorted(unknown))}")
    files = arguments.mutate or known
    if arguments.plan:
        print(json.dumps(plan(files, arguments.since)))
        return 0
    match = re.fullmatch(r"(\d+)/(\d+)", arguments.shard or "")
    if not match or not 1 <= int(match[1]) <= int(match[2]):
        parser.error("no shard K/N")
    return run(int(match[1]), int(match[2]), files, arguments.since, options)


if __name__ == "__main__":
    sys.exit(main())
