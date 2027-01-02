#!/usr/bin/env python3
"""Print the units that one of N parallel proofs proves (PROOF_UNITS).

Usage: proof_shards.py K/N

Deals the units that proof.gpr proves to N shards with about the same work
each: the lines of a unit, times its factor in SLOW. Every unit lands in
exactly one shard, including units added later.
"""

import re
import sys

from mutation_units import proved_files

# The units whose lines take longer to prove than those of the others: how
# many times as long, from the seconds of all provers in the summary that
# tests/proof_steps.py writes
SLOW = {
    "optimization-basis.adb": 2.5,
    "optimization-certificates.adb": 2.5,
    "optimization-lp.adb": 2.5,
    "optimization-mip.adb": 2.5,
    "optimization-qp.adb": 7.0,
    "optimization-simplex.adb": 3.0,
    "optimization-spec-lemmas.adb": 4.0,
}


def main() -> int:
    match = re.fullmatch(r"(\d+)/(\d+)", " ".join(sys.argv[1:]))
    if not match or not 1 <= int(match[1]) <= int(match[2]):
        sys.exit(__doc__)
    work: dict[str, float] = {}
    for spec in proved_files():
        if spec.suffix != ".ads":
            continue
        body = spec.with_suffix(".adb")
        unit = body if body.is_file() else spec
        lines = sum(
            len(path.read_bytes().splitlines()) for path in {spec, unit})
        work[unit.name] = lines * SLOW.get(unit.name, 1.0)
    shards: list[list[str]] = [[] for _ in range(int(match[2]))]
    sizes = [0.0] * len(shards)
    for name, size in sorted(work.items(), key=lambda item: (-item[1], item[0])):
        smallest = sizes.index(min(sizes))
        shards[smallest].append(name)
        sizes[smallest] += size
    print(" ".join(sorted(shards[int(match[1]) - 1])))
    return 0


if __name__ == "__main__":
    sys.exit(main())
