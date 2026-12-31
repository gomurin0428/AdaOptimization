#!/usr/bin/env python3
"""Which units a mutation run mutates and the proof covers.

AdaMutant's proof with proof warnings, which looks for where the proof proves
anything, proves them (tests/mutant_prove.py reads ADAOPT_MUTATION_UNITS).

Usage: mutation_units.py (--all | --since BASE | [--mutate] FILE...)
prints the bodies in src that are both.
"""

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def proved_sources() -> set[str]:
    """The files that proof.gpr proves: all of src, but not src/c_api."""
    return {path.name for path in (ROOT / "src").glob("*.ad[bs]")}


def mutated_units() -> set[str]:
    """The proved bodies that adamutant.toml mutates: those that run."""
    return {name for name in proved_sources() if name.endswith(".adb")
            and not name.startswith("optimization-spec")}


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
