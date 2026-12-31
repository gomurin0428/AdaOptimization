#!/usr/bin/env python3
"""Deal the mutants to the parallel jobs of the mutation workflow.

Usage: mutation_shards.py [--since REF] [--mutate FILE]... --plan
       mutation_shards.py [--since REF] [--mutate FILE]... K/N [OPTION]...

The first form prints the shards to run, as a JSON list of "K/N": a job for
about 400 lines, but no more than 16. It needs git only, not AdaMutant.

The second form runs AdaMutant (tests/adamutant_run.sh, with the OPTIONs) on
the mutants of shard K of N, out of those that "adamutant list" reports. The
small files share a shard; a file with many mutants goes to several, each
with some of the mutators, so that every shard has about the same amount of
work. Every mutant runs in exactly one shard, also in a file added later.

The mutants of the specifications have shards of their own, which leave out
the long tests of the solvers that a specification does not belong to: the
tests of the C API call every solver with every contract checked, and what
they do not notice goes to the proof.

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
MOST_SHARDS = 16
LINES_PER_SHARD = 400
# "#12 src/optimization-qp.adb:82:27 ArithmeticOperator + -> -"; mutants that
# AdaMutant ignores end with "(ignored)" and do not run.
MUTANT = re.compile(r"^#\d+ (\S+):\d+:\d+ (\w+)\b(?!.*\(ignored\)$)", re.M)
# AdaMutant leaves out the mutants of the first that the second makes too, so
# they stay together.
TOGETHER = {"LogicalOperator": "ConditionalExpression"}
# The tests hardly ever detect a contract that says less, so the proof runs.
CONTRACTS = {"ConjunctDeletion", "AssertionDeletion"}
# The long tests, and the specifications whose shards run them
LONG_TESTS = re.compile(r"^(lp|mip|qp) = .*\n", re.M)
OWN_TESTS = {
    "optimization-lp.ads": {"lp"},
    "optimization-mip.ads": {"mip"},
    "optimization-qp.ads": {"qp"},
    "optimization-sparse.ads": {"lp"},
    "optimization-types.ads": {"lp", "mip", "qp"},
}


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
    """What a mutant costs, compared with the others. The C API is not
    proved, and its tests take a second."""
    if file.startswith("src/c_api/"):
        return 0.1
    return 2 if mutator in CONTRACTS else 1


Work = dict[str, Counter[str]]  # by file and mutator


def amount(work: Work) -> float:
    return sum(sum(w.values()) for w in work.values())


def deal(mutants: Counter[tuple[str, str]],
         shards: int) -> list[tuple[list[str], list[str], bool]]:
    """The files and the mutators of each shard, and whether it is the first
    one with these files"""
    bodies: Work = {}
    specs: Work = {}
    for (file, mutator), count in mutants.items():
        work = specs if file.endswith(".ads") else bodies
        work.setdefault(file, Counter())[TOGETHER.get(mutator, mutator)] += (
            count * work_of(file, mutator))
    if not bodies or not specs or shards == 1:
        return deal_work(bodies | specs, shards)
    part = amount(specs) / (amount(bodies) + amount(specs))
    for_specs = min(max(round(part * shards), 1), shards - 1)
    return (deal_work(bodies, shards - for_specs)
            + deal_work(specs, for_specs))


def deal_work(work: Work,
              shards: int) -> list[tuple[list[str], list[str], bool]]:
    # Small files share a shard: the two with the least work, while they have
    # no more than an even share.
    share = amount(work) / shards
    groups = [([file], work[file]) for file in sorted(work)]
    while len(groups) > 1:
        groups.sort(key=lambda group: sum(group[1].values()))
        (first, a), (second, b) = groups[:2]
        if (len(groups) <= shards
                and sum(a.values()) + sum(b.values()) > share):
            break
        groups[:2] = [(first + second, a + b)]

    # Each further shard helps the group with the most work for each shard.
    parts = [1] * len(groups)
    while sum(parts) < shards:
        able = [i for i, (_, w) in enumerate(groups) if parts[i] < len(w)]
        if not able:
            break
        parts[max(able, key=lambda i: sum(groups[i][1].values())
                  / parts[i])] += 1

    dealt = []
    for (files, w), count in zip(groups, parts):
        hands: list[list[str]] = [[] for _ in range(count)]
        for mutator, _ in sorted(w.items(), key=lambda m: (-m[1], m[0])):
            min(hands, key=lambda hand: sum(w[m] for m in hand)
                ).append(mutator)
        for hand in hands:
            hand += [m for m, with_ in TOGETHER.items() if with_ in hand]
            dealt.append((sorted(files), sorted(hand), hand is hands[0]))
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
    if all(name.endswith(".ads") for name in mine):
        own = set().union(*(OWN_TESTS.get(Path(name).name, set())
                            for name in mine))
        config = LONG_TESTS.sub(
            lambda test: test[0] if test[1] in own else "", config)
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
