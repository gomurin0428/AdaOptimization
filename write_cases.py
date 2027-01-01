"""Writes the problems that HiGHS 1.12 to 1.15 get wrong for other reasons than
issue 3274 as MPS files: write_cases.py FOLDER"""
import random
import sys
from pathlib import Path

import problems

CASES = {"infeasible": ("mip feasible", "404", 136259),
         "unbounded": ("mip random", "808", 17523),
         "value": ("mip feasible", "808", 73258)}
INF = problems.INFINITY


def text(v):
    return str(int(v)) if v == int(v) else repr(float(v))


def mps(name, p):
    n, m = len(p["cost"]), len(p["a"])
    lines = [f"NAME {name}"] + (["OBJSENSE", "    MAX"] if p["sense"] else [])
    lines += ["ROWS", " N obj"]
    rhs, ranges = [], []
    for i in range(m):
        low, high = p["row_min"][i], p["row_max"][i]
        kind = ("E" if low == high else "L" if high < INF else
                "G" if low > -INF else "N")
        lines.append(f" {kind} r{i + 1}")
        value = low if kind == "G" else 0 if kind == "N" else high
        if value:
            rhs.append(f"    RHS r{i + 1} {text(value)}")
        if low != high and low > -INF and high < INF:
            ranges.append(f"    RNG r{i + 1} {text(high - low)}")
    lines.append("COLUMNS")
    for j in range(n):
        if p["integer"][j]:
            lines.append("    MARK 'MARKER' 'INTORG'")
        lines.append(f"    x{j + 1} obj {text(p['cost'][j])}")
        lines += [f"    x{j + 1} r{i + 1} {text(p['a'][i][j])}"
                  for i in range(m) if p["a"][i][j]]
        if p["integer"][j]:
            lines.append("    MARK 'MARKER' 'INTEND'")
    lines += ["RHS", *rhs] + (["RANGES", *ranges] if ranges else [])
    lines.append("BOUNDS")
    for j in range(n):
        low, high = p["lower"][j], p["upper"][j]
        if low == high:
            lines.append(f" FX BND x{j + 1} {text(low)}")
            continue
        lines.append(f" MI BND x{j + 1}" if low <= -INF else
                     f" LO BND x{j + 1} {text(low)}")
        lines.append(f" PL BND x{j + 1}" if high >= INF else
                     f" UP BND x{j + 1} {text(high)}")
    return "\n".join([*lines, "ENDATA", ""])


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    folder.mkdir(exist_ok=True)
    for name, (kind, seed, number) in CASES.items():
        p = problems.MIXED[kind](random.Random(f"{seed}/{kind}/{number}"))
        (folder / f"{name}.mps").write_text(mps(name, p), newline="\n")
