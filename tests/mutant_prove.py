#!/usr/bin/env python3
"""The AdaMutant prove command (see adamutant.toml): the proof of one mutant.

AdaMutant runs it for each mutant that the tests do not detect. It proves the
unit of the mutated file with the switches of `make prove`, plus the
counterexamples that AdaMutant needs to tell a confirmed failure from a
contract that says too little. A mutant of a body changes only the proof goals
of its own unit, because the other units see only its specification.

A mutant inside a subprogram with a contract changes only the goals of that
subprogram, which is then proved alone (tests/enclosing_subprogram.py), at the
lower steps limit that tests/proof_limits.txt has for it, if any, so that a
goal which the mutant breaks fails sooner. A lower limit can make a mutant
count as detected without breaking anything: one that leaves every goal true,
but one of them so hard that the steps do not suffice. The limits leave a
margin of a half, which makes that unlikely; such a mutant shows among those
that only the proof detected, as undecided, for a person to judge.

The proof uses GNATprove's proof cache, so that only the goals a mutant
changes are proved. AdaMutant gives each sandbox a cache directory of its
own in ADAMUTANT_PROVE_CACHE, and removes what a proof wrote when the proof
runs out of time (an entry cut short stops GNATprove). PROOF_CACHE, when
set, is a cache that `make prove PROOF_CACHE=...` has filled: the baseline run
of each sandbox links its entries into the sandbox's cache. The keys in the
cache hold the provers' limits, so only proofs with the limits of `make prove`
find them.

A mutated file that proof.gpr does not prove (the C API, which is not SPARK)
passes: no proof can detect its mutants. The baseline run, with no mutant,
proves one small unit: the whole project is proved before AdaMutant runs,
and the baseline only has to show that the command works.

AdaMutant passes the switches in ADAMUTANT_PROVE_SWITCHES as arguments
(adamutant.toml), and they go to GNATprove. With `--proof-warnings=on`,
AdaMutant runs this once more on the unmodified project, in a copy with a
cache of its own, to find where the proof proves anything (a precondition
that is always False, code that is never reached): that run proves the
units to mutate, which the workflow and the Makefile name in
ADAOPT_MUTATION_UNITS (tests/mutation_units.py): none when it is empty, the
baseline unit when it is not set.
"""

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

from enclosing_subprogram import enclosing
from mutation_units import proved_sources
from proof_steps import read_limits

ROOT = Path(__file__).resolve().parents[1]
BASELINE_UNIT = "optimization-sparse.adb"
# The time limit for a goal of a subprogram in tests/proof_limits.txt, in
# seconds
SHORT_TIMEOUT = 60


def setting(name: str) -> str:
    """PROOF_STEPS or PROOF_TIMEOUT, as in the Makefile"""
    text = (ROOT / "Makefile").read_text(encoding="utf-8")
    found = re.search(rf"^{name}\s*\?=\s*(\d+)\s*$", text, re.M)
    if found is None:
        sys.exit(f"mutant_prove.py: no {name} in the Makefile")
    return os.environ.get(name) or found.group(1)


def forget_results() -> None:
    """Removes what the proof of the last mutant in this sandbox left. Its
    unproved checks would count for this one, and GNATprove would limit a
    goal that has changed to the steps that it took the last time."""
    shutil.rmtree(ROOT / "build" / "proof-obj", ignore_errors=True)


def fill_cache(cache: str) -> None:
    """Hard-links (or copies) every entry of PROOF_CACHE into the cache."""
    shared = os.environ.get("PROOF_CACHE", "")
    if not shared or not cache:
        return
    count = 0
    for path in Path(shared).resolve().rglob("*"):
        destination = Path(cache) / path.relative_to(Path(shared).resolve())
        if not path.is_file() or destination.exists():
            continue
        destination.parent.mkdir(parents=True, exist_ok=True)
        try:
            os.link(path, destination)
        except OSError:
            shutil.copy2(path, destination)
        count += 1
    print(f"mutant_prove.py: {count} cache entries linked into {cache}",
          flush=True)


def prove(units: list[str], jobs: int, place: str = "",
          limits: tuple[str, str] | None = None) -> int:
    steps, timeout = limits or (setting("PROOF_STEPS"),
                                setting("PROOF_TIMEOUT"))
    command = [
        os.environ.get("GNATPROVE", "gnatprove"), "-P", "proof.gpr",
        "--mode=all", "--level=2", "--proof=progressive",
        f"--steps={steps}", f"--timeout={timeout}",
        "--checks-as-errors=on", "--prover=cvc5,z3,altergo",
        "--counterexamples=on", f"-j{jobs}", *sys.argv[1:], "-u", *units,
    ]
    if place:
        command.append(f"--limit-subp={place}")
    if cache := os.environ.get("ADAMUTANT_PROVE_CACHE"):
        command.append(f"--memcached-server=file:{cache}")
    forget_results()
    print("+", " ".join(command), flush=True)
    return subprocess.run(command, cwd=ROOT).returncode


def main() -> int:
    mutated = os.environ.get("ADAMUTANT_MUTANT_FILE", "")
    if not mutated and "--proof-warnings=on" in sys.argv[1:]:
        named = os.environ.get("ADAOPT_MUTATION_UNITS", BASELINE_UNIT)
        units = sorted(set(named.split()) & proved_sources())
        if not units:
            # AdaMutant does not count this proof's exit status.
            print("mutant_prove.py: no proved unit to mutate; "
                  "no proof warnings to look for", flush=True)
            return 0
        return prove(units, 4)
    if not mutated:
        fill_cache(os.environ.get("ADAMUTANT_PROVE_CACHE", ""))
        return prove([BASELINE_UNIT], 1)

    unit = Path(mutated).name
    if unit not in proved_sources():
        print(f"mutant_prove.py: {unit} is not proved; nothing to do")
        return 0
    line = os.environ.get("ADAMUTANT_MUTANT_LINE", "")
    found = enclosing(ROOT / mutated, int(line)) if line.isdigit() else None
    if found is None:
        return prove([unit], 1)
    subprogram, place = found
    steps = read_limits().get((Path(unit).stem, subprogram))
    return prove([unit], 1, place,
                 (str(steps), str(SHORT_TIMEOUT)) if steps else None)


if __name__ == "__main__":
    sys.exit(main())
