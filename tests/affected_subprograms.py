#!/usr/bin/env python3
"""Which subprograms GNATprove has to prove again after a change in a
declaration, of a package specification or of a body.

A proof sees of another subprogram its contract, and of an expression
function its expression too, but no body. So a change in a declaration
matters to every subprogram that names it, and to those that name a
declaration which others see change with it: Dual_Value sums Bound_Term,
Proves_Optimal compares with Dual_Value, and Verify_LP_Optimal promises
Proves_Optimal. A subprogram without a contract counts as such a declaration:
GNATprove proves it in its callers too. affected gives these subprograms, the
nearest first, with the place that --limit-subp wants.

The default value of a record component is another matter: it is part of the
proof of a subprogram only if that declares an object of the type.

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
from functools import cache
from pathlib import Path

from mutation_units import proved_files, unit_file

FILES = {path.name: path for path in proved_files()}
SUBPROGRAM = re.compile(r"(?:overriding )?(?:procedure|function) (\w+)")
PACKAGE = re.compile(r"package (?:body )?(\w+)")
OTHER = re.compile(r"(?:type|subtype) (\w+)|(\w+(?:, \w+)*) :(?!=)")
CONTEXT = re.compile(r"^(?:private )?(?:with|package(?: body)?) "
                     r"(Optimization[\w.]*)", re.M)
WORD = re.compile(r"\w+")
# The steps of a proof that takes a few seconds
FEW_STEPS = 10_000
# What starts a line in the column of the declarations without being one
PARTS = {"with", "is", "begin", "end", "record", "exception", "return"}


@dataclass
class Declaration:
    file: str
    names: list[str]
    first: int                 # its lines, from 1
    last: int
    subprogram: bool
    type: bool
    profile: str = ""          # its parameters, as they are written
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


def _profile(text: str) -> str:
    """The parameters of the subprogram that is declared here"""
    found = re.match(r"[^(;]*?\w+ \w+\s*\(([^)]*)\)", text)
    return "".join(found[1].split()) if found else ""


@cache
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
            bool(re.match(r"(?:sub)?type\b", text)), _profile(seen),
            bool(re.search(r"\b(?:Pre|Post)\s*=>", seen)),
            set(WORD.findall(seen)),
            set(WORD.findall("\n".join(lines[head:last])))))
        index = last
    return found


@cache
def _named(file: str) -> set[str]:
    """The units that the file names in its context clauses, their parents
    and its own, as file names without extension"""
    if file not in FILES:
        return set()
    found = set()
    for name in CONTEXT.findall(FILES[file].read_text(encoding="utf-8")):
        parts = name.lower().split(".")
        found |= {"-".join(parts[:n]) for n in range(1, len(parts) + 1)}
    return found


@cache
def _sees(unit: str, other: str) -> bool:
    """Whether the body or the specification of a unit sees another one:
    through its own context clauses, and those of specifications after that"""
    reached = _named(f"{unit}.ads") | _named(f"{unit}.adb") | {unit}
    waiting = list(reached)
    while waiting:
        for name in _named(f"{waiting.pop()}.ads") - reached:
            reached.add(name)
            waiting.append(name)
    return other in reached


def _is_default(source: Path, line: int) -> bool:
    """Whether the line has a default value: the := of a component, or what
    follows it on the next lines"""
    before = "\n".join(_code(text) for text in source.read_text(
        encoding="utf-8").splitlines()[:line])
    return ":=" in before.rstrip().rstrip(";").rsplit(";", 1)[-1]


def _users_of_default(types: set[str],
                      everything: list[Declaration]) -> list[Declaration]:
    """What declares an object of these types, or of one with a component of
    them"""
    while more := [d for d in everything if d.type and d.seen & types
                   and not set(d.names) <= types]:
        types |= {name for d in more for name in d.names}
    return [d for d in everything if not d.type
            and (d.hidden if d.subprogram else d.seen) & types]


def region(source: Path, line: int) -> str:
    """What --limit-region wants for the declaration that has the line, if it
    is not a subprogram, which --limit-subp is for"""
    for d in declarations(source):
        if d.first <= line <= d.last:
            return "" if d.subprogram else f"{d.file}:{d.first}:{d.last}"
    return f"{source.name}:{line}:{line}"


def _turn(d: Declaration, source: Path,
          steps: dict[tuple[str, str], int]) -> tuple[bool, bool, int]:
    """What sorts the subprograms that are equally near to a change in this
    source"""
    needs = max([steps.get((Path(d.file).stem, name), 0) for name in d.names],
                default=0)
    return (
        # First the small ones beside it: a function that reads X (J) fails at
        # once if the condition before it no longer says how long X is.
        d.file != source.name or needs > FEW_STEPS,
        # Then the theorems, which say what a certificate means, and the
        # callers, which say what a contract is for
        "lemmas" not in d.file and "callers" not in d.file,
        needs)


def affected(source: Path, line: int,
             steps: dict[tuple[str, str], int] | None = None
             ) -> list[tuple[str, str, str]]:
    """The unit to prove, the place for --limit-subp and the name of each.
    steps has the steps that the proof of a unit and a name takes: of those
    that are equally near, the easy ones come first."""
    paths = list(FILES.values())
    # No other unit sees what is in a body.
    seers = {stem for stem in {path.stem for path in paths}
             if _sees(stem, source.stem)
             and (source.suffix == ".ads" or stem == source.stem)}
    everything = [d for path in paths if path.stem in seers
                  for d in declarations(path)]
    start = [d for d in everything
             if d.file == source.name and d.first <= line <= d.last]
    changed = {name for d in start for name in d.names}
    if any(d.type for d in start) and _is_default(source, line):
        start = _users_of_default(changed, everything)
        # Their callers see nothing of it, unless they have no contract.
        changed = {name for d in start if not has_contract(d, everything)
                   for name in d.names}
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
        order += sorted(near, key=lambda d: _turn(d, source, steps or {}))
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


def subprograms(unit: str) -> list[tuple[str, str]]:
    """The name of each subprogram of a unit, and the place that --limit-subp
    wants: where it is declared first"""
    everything = [d for path in FILES.values() if path.stem == Path(unit).stem
                  for d in declarations(path)]
    found = [(place.names[0], f"{place.file}:{place.first}")
             for d in everything if d.subprogram
             for place in places(d, everything)]
    return list(dict.fromkeys(found))


def places(d: Declaration,
           everything: list[Declaration]) -> list[Declaration]:
    """Where the subprogram d is declared first: in the specification if it is
    there. If its parameters are written differently there, these are all
    with its name."""
    if d.file.endswith(".ads"):
        return [d]
    same = [e for e in everything if e.names == d.names and e.subprogram
            and Path(e.file).stem == Path(d.file).stem]
    alike = [e for e in same if e.profile == d.profile]
    visible = [e for e in same if e.file.endswith(".ads")]
    return ([e for e in alike if e in visible] or visible
            or [min(alike, key=lambda e: e.first)])


def has_contract(d: Declaration, everything: list[Declaration]) -> bool:
    return d.subprogram and any(p.contract for p in places(d, everything))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    for entry in affected(Path(sys.argv[1]), int(sys.argv[2])):
        print(*entry)
