#!/usr/bin/env python3
"""Which files a mutation run mutates and the proof covers.

AdaMutant's proof with proof warnings, which looks for where the proof proves
anything, proves their units (tests/mutant_prove.py reads
ADAOPT_MUTATION_UNITS).

Usage: mutation_units.py (--all | --since BASE | [--mutate] FILE...)
prints the files in src that are both.
"""

import subprocess
import sys
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# What proof.gpr proves: the library, but not src/c_api, and the callers that
# test its contracts
FOLDERS = [ROOT / "src", ROOT / "tests" / "proof"]


@cache
def proved_files() -> list[Path]:
    return [path for folder in FOLDERS
            for path in sorted(folder.glob("*.ad[bs]"))]


@cache
def proved_sources() -> set[str]:
    """The names of the files that proof.gpr proves"""
    return {path.name for path in proved_files()}


def mutated_units() -> set[str]:
    """The proved files that adamutant.toml mutates: not the root package,
    which has nothing to mutate, nor the theorems and the callers"""
    return {name for name in proved_sources()
            if name.startswith("optimization-") and "lemmas" not in name}


def unit_file(name: str) -> str:
    """What GNATprove wants for the unit of a file: its body, if it has one"""
    body = Path(name).with_suffix(".adb").name
    return body if body in proved_sources() else name


def changed_units(base: str) -> set[str]:
    names = subprocess.run(
        ["git", "diff", "--name-only", f"{base}...HEAD", "--", "src"],
        cwd=ROOT, stdout=subprocess.PIPE, text=True, check=True,
    ).stdout.split()
    return {Path(name).name for name in names} & mutated_units()


def main() -> int:
    arguments = sys.argv[1:]
    if arguments == ["--all"]:
        units = mutated_units()
    elif len(arguments) == 2 and arguments[0] == "--since":
        units = changed_units(arguments[1])
    else:
        units = {Path(name).name for name in arguments
                 if name != "--mutate"} & mutated_units()
    print(" ".join(sorted(units)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
