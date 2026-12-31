#!/usr/bin/env python3
"""Which subprogram a line belongs to, for GNATprove's --limit-subp.

A change inside the body of a subprogram with a contract changes the proof of
that subprogram only: the others see its contract. enclosing gives its name
and the place that --limit-subp wants, or None if the whole unit has to be proved:
the line is in a contract or a declaration, or the subprogram has no contract
of its own (GNATprove then proves it as a part of its callers), or it has
subprograms inside.

The sources are read as this project writes them: subprograms of a package
start in column 4, and end with their name.

Usage: enclosing_subprogram.py FILE LINE     prints NAME FILE:LINE or nothing
"""

import re
import sys
from pathlib import Path

START = re.compile(r"^   (?:overriding )?(?:procedure|function) (\w+)")
NESTED = re.compile(r"^ {4,}(?:procedure|function) \w+")
CONTRACT = re.compile(r"^\s+(?:Pre|Post)\s*=>")


def _declarations(lines: list[str]) -> list[tuple[str, int, int]]:
    """Name, first and last line (from 1) of the head of each subprogram: up
    to its "is" or semicolon at the outer level"""
    found = []
    for index, line in enumerate(lines):
        start = START.match(line)
        if not start:
            continue
        depth = 0
        for last in range(index, len(lines)):
            text = lines[last].split("--")[0]
            ends = False
            for token in re.findall(r"\(|\)|\bis\b|;", text):
                if token == "(":
                    depth += 1
                elif token == ")":
                    depth -= 1
                elif depth == 0:
                    ends = True
                    break
            if ends:
                break
        found.append((start.group(1), index + 1, last + 1))
    return found


def enclosing(source: Path, line: int) -> tuple[str, str] | None:
    lines = source.read_text(encoding="utf-8").splitlines()
    heads = _declarations(lines)
    for name, first, last in heads:
        end = next((i for i in range(last, len(lines) + 1)
                    if lines[i - 1] == f"   end {name};"), None)
        inner = next((f for _, f, _ in heads if f > first), len(lines) + 1)
        if end is None or end > inner or not last < line <= end:
            continue
        if any(NESTED.match(text) for text in lines[last:end]):
            return None
        places = [(source, first, last)]
        spec = source.with_suffix(".ads")
        if spec.is_file():
            text = spec.read_text(encoding="utf-8").splitlines()
            places += [(spec, f, l) for n, f, l in _declarations(text)
                       if n == name]
        places += [(source, f, l) for n, f, l in heads
                   if n == name and l < first]
        same = [n for n, _, _ in heads if n == name]
        if len(places) > 2 or len(same) > 2:
            return None  # overloaded: which one is not known
        path, first, last = places[-1]
        head = path.read_text(encoding="utf-8").splitlines()[first - 1:last]
        if not any(CONTRACT.match(text) for text in head):
            return None
        return name, f"{path.name}:{first}"
    return None


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    found = enclosing(Path(sys.argv[1]), int(sys.argv[2]))
    if found:
        print(*found)
