#!/usr/bin/env python3
"""Which subprograms GNATprove has to prove again after a change in a package
specification.

A proof sees of another subprogram its contract, and of an expression
function its expression too, but no body. So a change in a declaration
matters to every subprogram that names it, and to those that name a
declaration which others see change with it: Dual_Value sums Bound_Term,
Proves_Optimal compares with Dual_Value, and Verify_LP_Optimal promises
Proves_Optimal. affected gives these subprograms, the nearest first, with the
place that --limit-subp wants.

The sources are read as this project writes them: the declarations of a
package start in column 4, those of a package inside in column 7, and a body
ends with the name of its subprogram. Names count without regard to
overloading, which can only add subprograms, but only in the units that see
the package.

Usage: affected_subprograms.py FILE LINE     prints UNIT PLACE NAME of each
"""

import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

from mutation_units import unit_file

SOURCES = Path(__file__).resolve().parents[1] / "src"
SUBPROGRAM = re.compile(r"(?:overriding )?(?:procedure|function) (\w+)")
PACKAGE = re.compile(r"package (?:body )?(\w+)")
OTHER = re.compile(r"(?:type|subtype) (\w+)|(\w+(?:, \w+)*) :(?!=)")
CONTEXT = re.compile(r"^(?:private )?(?:with|package(?: body)?) "
                     r"(Optimization[\w.]*)", re.M)
WORD = re.compile(r"\w+")
# What starts a line in the column of the declarations without being one
PARTS = {"with", "is", "begin", "end", "record", "exception", "return"}


@dataclass
class Declaration:
    file: str
    names: list[str]
    first: int                 # its lines, from 1
    last: int
    subprogram: bool
    contract: bool = False
    seen: set[str] = field(default_factory=set)    # by who uses it
    hidden: set[str] = field(default_factory=set)  # in the body


def _code(line: str) -> str:
    """The line without its comment, strings and character literals"""
    return re.sub(r'"[^"]*"|\'.\'', '""', line).split("--")[0]


def _head(lines: list[str], first: int, last: int) -> int:
    """The last line of what others see of the subprogram: up to the "is" of
    a body, or all of it"""
    depth = 0
    for index in range(first, last + 1):
        text = lines[index - 1]
        for token in re.finditer(r"[()]|\bis\b|;", text):
            if token[0] == "(":
                depth += 1
            elif token[0] == ")":
                depth -= 1
            elif depth == 0:
                if token[0] == ";":
                    return last
                rest = " ".join([text[token.end():], *lines[index:last]])
                return last if rest.lstrip().startswith("(") else index
    return last


def declarations(path: Path) -> list[Declaration]:
    lines = [_code(line) for line in
             path.read_text(encoding="utf-8").splitlines()]
    found: list[Declaration] = []
    column = 3
    index = 0
    while index < len(lines):
        line = lines[index]
        index += 1
        if column == 6 and re.match(r"   end\b", line):
            column = 3
            continue
        if not re.match(rf" {{{column}}}\w", line):
            continue
        text = line.strip()
        if WORD.match(text)[0].lower() in PARTS:
            continue
        if column == 3 and PACKAGE.match(text) and " new " not in line:
            column = 6
            continue
        first = last = index
        subprogram = SUBPROGRAM.match(text)
        other = PACKAGE.match(text) or OTHER.match(text)
        names = ([subprogram[1]] if subprogram else
                 re.findall(r"\w+", other[1] or other[2]) if other else [])
        end = subprogram and f"{' ' * column}end {subprogram[1]};"
        while last < len(lines):
            following = lines[last]
            if (re.match(r"\w", following)
                    or re.match(r"   end\b", following) and column == 6):
                break
            if following.rstrip() == end:
                last += 1
                break
            if (re.match(rf" {{{column}}}\w", following) and WORD.match(
                    following.strip())[0].lower() not in PARTS):
                break
            last += 1
        head = _head(lines, first, last) if subprogram else last
        seen = "\n".join(lines[first - 1:head])
        found.append(Declaration(
            path.name, names, first, last, bool(subprogram),
            bool(re.search(r"\b(?:Pre|Post)\s*=>", seen)),
            set(WORD.findall(seen)),
            set(WORD.findall("\n".join(lines[head:last])))))
        index = last
    return found


def _named(path: Path) -> set[str]:
    """The units that the file names in its context clauses, their parents
    and its own, as file names without extension"""
    if not path.is_file():
        return set()
    found = set()
    for name in CONTEXT.findall(path.read_text(encoding="utf-8")):
        parts = name.lower().split(".")
        found |= {"-".join(parts[:n]) for n in range(1, len(parts) + 1)}
    return found


def _sees(unit: str, other: str) -> bool:
    """Whether the body or the specification of a unit sees another one:
    through its own context clauses, and those of specifications after that"""
    reached = _named(SOURCES / f"{unit}.ads") | _named(
        SOURCES / f"{unit}.adb") | {unit}
    waiting = list(reached)
    while waiting:
        for name in _named(SOURCES / f"{waiting.pop()}.ads") - reached:
            reached.add(name)
            waiting.append(name)
    return other in reached


def affected(source: Path, line: int) -> list[tuple[str, str, str]]:
    """The unit to prove, the place for --limit-subp and the name of each"""
    paths = sorted(SOURCES.glob("optimization*.ad[sb]"))
    seers = {stem for stem in {path.stem for path in paths}
             if _sees(stem, source.stem)}
    everything = [d for path in paths if path.stem in seers
                  for d in declarations(path)]
    start = [d for d in everything
             if d.file == source.name and d.first <= line <= d.last]
    changed = {name for d in start for name in d.names}
    order: list[Declaration] = list(start)
    known = {id(d) for d in start}
    while True:
        # Those that name what has changed, with a body that does not show
        near = [d for d in everything if id(d) not in known
                and (d.seen | d.hidden) & changed]
        if not near:
            break
        for d in near:
            # A subprogram without a contract is proved in its callers.
            if d.seen & changed or not d.contract and not has_contract(
                    d, everything):
                changed |= set(d.names)
            known.add(id(d))
        # The theorems first: they say what a certificate means.
        order += sorted(near, key=lambda d: "lemmas" not in d.file)
    result = []
    for d in order:
        if not d.subprogram:
            continue
        for place in places(d, everything):
            entry = (unit_file(d.file), f"{place.file}:{place.first}",
                     place.names[0])
            if entry not in result:
                result.append(entry)
    return result


def places(d: Declaration,
           everything: list[Declaration]) -> list[Declaration]:
    """Where the subprogram d, or each one with its name in this unit, is
    declared first: in the specification if it is there"""
    same = [e for e in everything if e.names == d.names and e.subprogram
            and Path(e.file).stem == Path(d.file).stem]
    visible = [e for e in same if e.file.endswith(".ads")]
    if d.file.endswith(".ads"):
        return [d]
    return visible or [min(same, key=lambda e: e.first)]


def has_contract(d: Declaration, everything: list[Declaration]) -> bool:
    return d.subprogram and any(p.contract for p in places(d, everything))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    for entry in affected(Path(sys.argv[1]), int(sys.argv[2])):
        print(*entry)
