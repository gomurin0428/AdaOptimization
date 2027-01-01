#!/usr/bin/env python3
"""Deal the mutants to the parallel jobs of the mutation workflow.

Usage: mutation_shards.py [--since REF] [--mutate FILE]... --plan
       mutation_shards.py [--since REF] [--mutate FILE]... K/N [OPTION]...

The first form prints the shards to run, as a JSON list of "K/N": a job for
about 400 lines, but no more than 40. It needs git only, not AdaMutant.

The second form runs AdaMutant (tests/adamutant_run.sh, with the OPTIONs) on
the mutants of shard K of N, out of those that "adamutant list" reports. The
small files share a shard; a file with many mutants goes to several, each with
some of its declarations, so that every shard has about the same amount of
work. Every mutant runs in exactly one shard, also in a file added later.

AdaMutant takes the files to mutate, but no lines, unless a commit tells them
apart: with its --since, it mutates the lines that changed since then. So a
shard gives it a git repository where those are the lines of the shard. The
report has the mutants on all lines of a file, though, and says of the others
that they are ignored: .adamutant/lines.json tells tests/mutation_survivors.py
which lines count.

With --since, only the lines count that changed since the merge base of REF
and HEAD, as in AdaMutant. With --mutate, only the files named count.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from bisect import bisect_right
from functools import cache
from pathlib import Path

from affected_subprograms import declarations
from mutant_prove import to_prove
from mutation_units import mutated_units

ROOT = Path(__file__).resolve().parents[1]
LINES = ROOT / ".adamutant" / "lines.json"
MOST_SHARDS = 40
LINES_PER_SHARD = 400
# "#12 src/optimization-qp.adb:82:27 ArithmeticOperator + -> -"; mutants that
# AdaMutant ignores end with "(ignored)" and do not run.
MUTANT = re.compile(r"^#\d+ (\S+):(\d+):\d+ (\w+)\b(?!.*\(ignored\)$)", re.M)
# What a mutant takes on a runner, in seconds, with four of them at a time, as
# measured in January 2027: the tests, and the proof. In a declaration, it
# matters to other subprograms too, which are proved one after the other.
TESTS, PROOF, PROOF_OF_ANOTHER = 3, 110, 5
# The tests detect two thirds of the mutants, which need no proof then, but
# hardly ever a contract that says less.
UNDETECTED_BY_TESTS = 1 / 3
CONTRACTS = {"ConjunctDeletion", "AssertionDeletion"}

# The first and the last line of some declarations, and the seconds for their
# mutants
Piece = tuple[int, int, float]
# The lines of a shard: the first and the last ones of each part of a file
Lines = dict[str, list[tuple[int, int]]]


def output(*command: str, given: bytes | None = None,
           environment: dict[str, str] | None = None) -> str:
    result = subprocess.run(command, cwd=ROOT, input=given, env=environment,
                            stdout=subprocess.PIPE)
    if result.returncode != 0:
        sys.exit(f"{command[0]} failed")
    return result.stdout.decode("utf-8")


def mutated_files() -> list[str]:
    return sorted([f"src/{name}" for name in mutated_units()]
                  + [path.relative_to(ROOT).as_posix()
                     for path in (ROOT / "src" / "c_api").glob("*.adb")])


def changed_lines(file: str, since: str) -> set[int]:
    """The lines that changed since the merge base of SINCE and HEAD"""
    found: set[int] = set()
    for first, count in re.findall(
            r"^@@ -\S+ \+(\d+)(?:,(\d+))? @@",
            output("git", "diff", "--unified=0", f"{since}...HEAD", "--",
                   file), re.M):
        found.update(range(int(first), int(first) + int(count or 1)))
    return found


def plan(files: list[str], since: str | None) -> list[str]:
    lines = sum(len((ROOT / name).read_bytes().splitlines())
                if since is None else len(changed_lines(name, since))
                for name in files)
    shards = min(MOST_SHARDS, -(-lines // LINES_PER_SHARD))
    return [f"{shard}/{shards}" for shard in range(1, shards + 1)]


@cache
def proof_of(file: str, line: int) -> float:
    """About how many seconds the proof of a mutant in this line takes"""
    return PROOF + PROOF_OF_ANOTHER * (len(to_prove(ROOT / file, line)) - 1)


def work_of(mutants: list[tuple[str, int, str]]) -> dict[str, list[Piece]]:
    """The declarations of each file, and what their mutants take"""
    proved = mutated_units()  # all but the C API
    pieces: dict[str, list[list]] = {}
    for file, line, mutator in mutants:
        if file not in pieces:
            # What is before a declaration goes with the one before.
            starts = [1, *(d.first for d in declarations(ROOT / file)[1:])]
            last = len((ROOT / file).read_bytes().splitlines())
            pieces[file] = [[first, following - 1, 0.0] for first, following
                            in zip(starts, [*starts[1:], last + 1])]
        own = pieces[file][
            bisect_right(pieces[file], line, key=lambda p: p[0]) - 1]
        own[2] += TESTS
        if Path(file).name in proved:
            own[2] += proof_of(file, line) * (
                1 if mutator in CONTRACTS else UNDETECTED_BY_TESTS)
    return {file: [tuple(piece) for piece in own]
            for file, own in pieces.items()}


def deal_up_to(work: dict[str, list[Piece]], most: float) -> list[Lines]:
    """Shards with no more work than MOST, or with a single declaration"""
    parts: list[list] = []  # the work, the file, its first and last line
    for file, pieces in sorted(work.items()):
        for first, last, seconds in pieces:
            if first > 1 and parts[-1][0] + seconds <= most:
                parts[-1][0] += seconds
                parts[-1][3] = last
            else:
                parts.append([seconds, file, first, last])
    dealt: list[tuple[list[float], Lines]] = []
    for seconds, file, first, last in sorted(
            parts, key=lambda part: (-part[0], part[1:])):
        for total, lines in dealt:
            if total[0] + seconds <= most:
                break
        else:
            total, lines = [0.0], {}
            dealt.append((total, lines))
        total[0] += seconds
        lines.setdefault(file, []).append((first, last))
    return [lines for _, lines in dealt]


def deal(mutants: list[tuple[str, int, str]], shards: int) -> list[Lines]:
    """The lines of each shard: no more shards than SHARDS, and the one with
    the most work has as little as possible"""
    work = work_of(mutants)
    most = sum(piece[2] for own in work.values() for piece in own) / shards
    while len(dealt := deal_up_to(work, most)) > shards:
        most *= 1.01
    return dealt


def repository(lines: dict[str, set[int]],
               folder: str) -> tuple[str, dict[str, str]]:
    """Makes a git repository in FOLDER whose files are those of this one and
    changed in the LINES of each file in the last commit: the commit before,
    and the environment that makes git use the repository"""
    head = output("git", "rev-parse", "HEAD").strip()
    objects = output("git", "rev-parse", "--path-format=absolute",
                     "--git-path", "objects").strip()
    output("git", "init", "--quiet", folder)
    (Path(folder) / ".git/objects/info/alternates").write_text(
        f"{objects}\n", encoding="utf-8", newline="\n")
    environment = dict(
        os.environ, GIT_DIR=f"{folder}/.git", GIT_WORK_TREE=str(ROOT),
        **{f"GIT_{who}_{what}": "shard" for who in ("AUTHOR", "COMMITTER")
           for what in ("NAME", "EMAIL")})

    def git(*arguments: str, given: bytes | None = None) -> str:
        return output("git", *arguments, given=given,
                      environment=environment).strip()

    git("read-tree", head)
    for file, chosen in lines.items():
        text = (ROOT / file).read_bytes().splitlines(keepends=True)
        other = b"".join(b"--  Another line %d\n" % number
                         if number in chosen else line
                         for number, line in enumerate(text, 1))
        blob = git("hash-object", "-w", "--stdin", given=other)
        git("update-index", "--cacheinfo", f"100644,{blob},{file}")
    before = git("commit-tree", "-m", "before", git("write-tree"))
    git("update-ref", "HEAD", git("commit-tree", "-m", "after", "-p", before,
                                  f"{head}^{{tree}}"))
    git("read-tree", head)
    return before, environment


def run(shard: int, shards: int, files: list[str], since: str | None,
        options: list[str]) -> int:
    listed = [(file, int(line), mutator) for file, line, mutator
              in MUTANT.findall(output(
                  os.environ.get("ADAMUTANT", "adamutant"), "list",
                  *(["--since", since] if since else []))) if file in files]
    dealt = deal(listed, shards)
    if shard > len(dealt):
        print("no mutants for this shard")
        return 0
    mine = dealt[shard - 1]
    print(f"shard {shard} of {shards}: " + "; ".join(
        f"{file}, lines " + ", ".join(f"{first}-{last}"
                                      for first, last in parts)
        for file, parts in mine.items()), flush=True)
    LINES.parent.mkdir(exist_ok=True)
    LINES.write_text(json.dumps(mine), encoding="utf-8", newline="\n")
    lines = {file: {line for first, last in parts
                    for line in range(first, last + 1)}
             for file, parts in mine.items()}
    if since:
        lines = {file: own & changed_lines(file, since)
                 for file, own in lines.items()}
    with tempfile.TemporaryDirectory() as folder:
        before, environment = repository(lines, folder)
        # The shard with the start of a file looks for where the proof of
        # its unit proves anything (tests/mutant_prove.py).
        environment["ADAOPT_MUTATION_UNITS"] = " ".join(sorted(
            {Path(file).name for file, parts in mine.items()
             if any(first == 1 for first, _ in parts)} & mutated_units()))
        return subprocess.run(
            ["sh", "tests/adamutant_run.sh", "--since", before,
             *(word for file in mine for word in ("--mutate", file)),
             *options], cwd=ROOT, env=environment).returncode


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
