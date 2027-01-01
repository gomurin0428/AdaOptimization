#!/usr/bin/env python3
"""Prove each subprogram alone, as tests/mutant_prove.py does for a mutant.

Usage: prove_singly.py [--jobs N] [UNIT]...     (every unit when none is
named)

The steps limits of tests/proof_limits.txt have to suffice for the project as
it is: every mutant of a subprogram that fails here would count as detected.
And with PROOF_CACHE set, the results go into that cache, so that the proof of
a mutant proves only the goals that the mutant changes.

N proofs run at a time, by default as many as there are processors, each in a
copy of the sources of its own, because GNATprove writes beside the project
file.
"""

import argparse
import os
import queue
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

from affected_subprograms import subprograms
from mutant_prove import NOTHING_TO_PROVE, command_for, forget_results
from mutation_units import FOLDERS, ROOT, proved_sources, unit_file
from proof_steps import read_limits

# A message of GNATprove: its place is before it, or, since release 16, in the
# line after it.
FAILED = re.compile(r"^(?:\S+:)? (?:high|medium|low|error): .*(?:\n--> .*)?"
                    r"|^gnatprove: .*", re.M)


def copy_project(folder: Path) -> Path:
    for path in FOLDERS:
        shutil.copytree(path, folder / path.relative_to(ROOT))
    for path in [ROOT / "proof.gpr", *ROOT.glob("*.adc")]:
        shutil.copy2(path, folder)
    return folder


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("units", nargs="*", metavar="UNIT")
    arguments = parser.parse_args()
    jobs = arguments.jobs
    units = sorted({unit_file(name) for name in
                    arguments.units or proved_sources()})
    limits = read_limits()
    todo = [(unit, name, place, limits.get((Path(unit).stem, name)))
            for unit in units for name, place in subprograms(unit)]
    cache = os.environ.get("PROOF_CACHE")
    start = time.monotonic()
    failed = []

    with tempfile.TemporaryDirectory() as folder:
        copies: queue.Queue[Path] = queue.Queue()
        for number in range(jobs):
            copies.put(copy_project(Path(folder) / str(number)))

        def prove(unit: str, name: str, place: str, limit: int | None) -> str:
            command = command_for([unit], 1, place, limit)
            if cache:
                command.append(f"--memcached-server=file:"
                               f"{Path(cache).resolve()}")
            copy = copies.get()
            try:
                forget_results(copy)
                result = subprocess.run(command, cwd=copy,
                                        stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT)
            finally:
                copies.put(copy)
            if result.returncode == 0 or NOTHING_TO_PROVE in result.stdout:
                return ""
            text = result.stdout.decode("utf-8", "replace")
            return (f"{Path(unit).stem} {name} (limit {limit}):\n  "
                    + "\n  ".join(FAILED.findall(text) or [text[-500:]]))

        with ThreadPoolExecutor(jobs) as pool:
            for done in as_completed([pool.submit(prove, *task)
                                      for task in todo]):
                if message := done.result():
                    failed.append(message)
                    print(message, flush=True)

    print(f"{len(todo) - len(failed)} of {len(todo)} subprograms are proved "
          f"alone, in {time.monotonic() - start:.0f} s")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
