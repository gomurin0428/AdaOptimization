#!/usr/bin/env python3
"""Which subprogram a line belongs to, for GNATprove's --limit-subp.

A change inside the body of a subprogram with a contract changes the proof of
that subprogram only: the others see its contract. enclosing gives its name
and the place that --limit-subp wants, or None if the whole unit has to be proved:
the line is in a contract or a declaration, or the subprogram has no contract
of its own (GNATprove then proves it as a part of its callers), or it has
subprograms inside.

The sources are read as this project writes them: the subprograms of a package
start in column 4, those of a package inside in column 7, and both end with
their name.

Usage: enclosing_subprogram.py FILE LINE     prints NAME FILE:LINE or nothing
"""

import re
import sys
from pathlib import Path

PACKAGE = re.compile(r"^   package (?:body )?\w+(?! is new\b)")
START = re.compile(r"^( +)(?:overriding )?(?:procedure|function) (\w+)")
CONTRACT = re.compile(r"^\s+(?:Pre|Post)\s*=>")


def _declarations(lines: list[str]) -> list[tuple[str, int, int, str]]:
    """Name, first and last line (from 1) of the head of each subprogram, up
    to its "is" or semicolon at the outer level, and the blanks before it"""
    found = []
    margin = " " * 3
    for index, line in enumerate(lines):
        if PACKAGE.match(line):
            margin = " " * 6
        elif line.startswith("   end "):
            margin = " " * 3
        start = START.match(line)
        if not start or start[1] != margin:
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
        found.append((start[2], index + 1, last + 1, margin))
    return found


def enclosing(source: Path, line: int) -> tuple[str, str] | None:
    lines = source.read_text(encoding="utf-8").splitlines()
    heads = _declarations(lines)
    for name, first, last, margin in heads:
        end = next((i for i in range(last, len(lines) + 1)
                    if lines[i - 1] == f"{margin}end {name};"), None)
        inner = next((f for _, f, _, _ in heads if f > first), len(lines) + 1)
        if end is None or end > inner or not last < line <= end:
            continue
        if any(START.match(text) for text in lines[last:end]):
            return None
        places = [(source, first, last)]
        spec = source.with_suffix(".ads")
        if spec.is_file():
            text = spec.read_text(encoding="utf-8").splitlines()
            places += [(spec, f, l) for n, f, l, _ in _declarations(text)
                       if n == name]
        places += [(source, f, l) for n, f, l, _ in heads
                   if n == name and l < first]
        bodies = [n for n, _, l, _ in heads if n == name
                  and re.search(r"\bis\b", lines[l - 1].split("--")[0])]
        if len(places) > 2 or len(bodies) > 1:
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
