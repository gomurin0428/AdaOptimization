#!/usr/bin/env python3
"""What the proof took, from the results of `make prove`, and steps limits.

GNATprove leaves a file for each unit in build/proof-obj/gnatprove. This
script sums them up as Markdown, for the job summary: how many checks are
proved, and the most steps and seconds that a goal took. PROOF_STEPS and
PROOF_TIMEOUT in the Makefile have to leave a margin over these. The provers
work on a goal at the same time until one of them has proved it, so the
numbers differ a little from run to run.

tests/proof_limits.txt has lower steps limits for the proofs of mutants
(tests/mutant_prove.py), because a goal that a mutant breaks fails sooner at a
lower limit. Every line is a unit, a subprogram and the lowest of LIMITS that
leaves half of its steps to spare. tests/prove_singly.py checks that they
suffice. A subprogram that needs more steps is not listed: its mutants are
proved with the switches of `make prove`.

A step is not the same for every prover: Z3 needs few, but each takes long. So
a proof that took more than QUICK seconds counts only if no prover was faster:
on a slower machine, it could run out of time.

Usage: proof_steps.py                  the summary
       proof_steps.py --write-limits   writes tests/proof_limits.txt
Both look only at the units that have results. The summary also names the
subprograms that needed more than tests/proof_limits.txt allows.
"""

import json
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "build" / "proof-obj" / "gnatprove"
LIMITS_FILE = ROOT / "tests" / "proof_limits.txt"
LIMITS = [10000, 20000, 50000, 100000, 200000, 400000]
QUICK = 10


class Proof(NamedTuple):
    """What the easiest proof of a goal took, and where the goal is"""
    amount: float = 0
    prover: str = ""
    place: str = ""


class Unit:
    def __init__(self, path: Path):
        results = json.loads(path.read_text(encoding="utf-8"))
        self.name = path.stem
        self.checks = len(results["proof"]) + len(results["flow"])
        self.unproved = [
            f"{item['file']}:{item['line']}: {item['rule']}"
            for item in results["proof"] + results["flow"]
            if item["severity"] != "info"]
        self.how = Counter(item["how_proved"] for item in results["proof"])
        self.steps: dict[str, Proof] = defaultdict(Proof)
        self.seconds: dict[str, Proof] = defaultdict(Proof)
        self.spent: Counter[str] = Counter()
        entities = {key.strip(): value["name"]
                    for key, value in results["entities"].items()}
        for item in results["proof"]:
            subprogram = entities[str(item["entity"])].rsplit(".", 1)[-1]
            place = f"{item['file']}:{item['line']}"
            self._add(item["check_tree"], subprogram, place)

    def _add(self, tree: list, subprogram: str, place: str) -> None:
        for node in tree:
            attempts = node["proof_attempts"]
            self.spent[subprogram] += sum(a["time"] for a in attempts.values())
            valid = {prover: attempt for prover, attempt in attempts.items()
                     if attempt["result"] == "Valid" and prover != "Trivial"}
            quick = {prover: attempt for prover, attempt in valid.items()
                     if attempt["time"] <= QUICK}
            for most, measure in ((self.steps, "steps"),
                                  (self.seconds, "time")):
                proofs = [Proof(attempt[measure], prover, place)
                          for prover, attempt in (quick or valid).items()]
                if proofs:
                    most[subprogram] = max(most[subprogram], min(proofs))
            for transformation in node["transformations"].values():
                self._add(transformation, subprogram, place)


def units() -> list[Unit]:
    # The root package has nothing to prove.
    return [unit for unit in map(Unit, sorted(RESULTS.glob("*.spark")))
            if unit.checks]


def limits_of(unit: Unit) -> dict[str, int]:
    found = {}
    for subprogram, most in unit.steps.items():
        enough = [limit for limit in LIMITS if 2 * most.amount <= limit]
        if enough:
            found[subprogram] = enough[0]
    return found


def read_limits() -> dict[tuple[str, str], int]:
    """The limits of tests/proof_limits.txt by unit and subprogram"""
    if not LIMITS_FILE.is_file():
        return {}
    lines = LIMITS_FILE.read_text(encoding="utf-8").splitlines()
    return {(unit, subprogram): int(limit)
            for unit, subprogram, limit in map(str.split, lines)}


def write_limits(found: list[Unit]) -> None:
    limits = read_limits()
    names = {unit.name for unit in found}
    limits = {key: limit for key, limit in limits.items()
              if key[0] not in names}
    for unit in found:
        for subprogram, limit in limits_of(unit).items():
            limits[unit.name, subprogram] = limit
    LIMITS_FILE.write_text(
        "".join(f"{unit} {subprogram} {limit}\n"
                for (unit, subprogram), limit in sorted(limits.items())),
        encoding="utf-8", newline="\n")


def print_summary(found: list[Unit]) -> None:
    print("### Proof\n")
    if not found:
        print("No proof ran.")
        return
    print("| Unit | Checks | Most steps | Longest proof | All provers |")
    print("| --- | ---: | --- | --- | ---: |")
    for unit in found:
        steps = max(unit.steps.values(), default=Proof())
        seconds = max(unit.seconds.values(), default=Proof())
        print(f"| {unit.name} | {unit.checks:,} "
              f"| {steps.amount:,} ({steps.prover}, `{steps.place}`) "
              f"| {seconds.amount:.1f} s ({seconds.prover}, "
              f"`{seconds.place}`) | {sum(unit.spent.values()):,.0f} s |")
    print(f"| {len(found)} units | {sum(u.checks for u in found):,} | | "
          f"| {sum(sum(u.spent.values()) for u in found):,.0f} s |")
    unproved = [place for unit in found for place in unit.unproved]
    print(f"\n{len(unproved)} checks are not proved"
          + (": " + ", ".join(unproved[:20]) if unproved else "."))


def main() -> int:
    found = units()
    if sys.argv[1:] == ["--write-limits"]:
        write_limits(found)
        return 0
    if sys.argv[1:]:
        sys.exit(__doc__)
    print_summary(found)
    limits = read_limits()
    over = [
        f"{unit.name} {subprogram}: {most.amount:,} steps of {limit:,}"
        for unit in found for subprogram, most in sorted(unit.steps.items())
        if (limit := limits.get((unit.name, subprogram)))
        and most.amount > limit]
    if over:
        print("\nMore steps than in tests/proof_limits.txt, which "
              "`proof_steps.py --write-limits` makes again:\n")
        print("\n".join(f"- {line}" for line in over))
    return 0


if __name__ == "__main__":
    sys.exit(main())
