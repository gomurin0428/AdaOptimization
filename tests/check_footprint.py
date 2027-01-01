#!/usr/bin/env python3
"""Check what the library asks of a target: stack, and nothing else.

Reads the objects and GCC's call graphs (-fcallgraph-info=su) of the build
that "make check" makes under the restrictions of tests/embedded.adc, which
already exclude allocators, the secondary stack, recursion and more. This
script adds what restrictions cannot say:

- the stack frame of every subprogram has a size that is known when the
  library is compiled, however large the problem is;
- the frames along the deepest chain of calls below each public subprogram
  add up to no more than BUDGET bytes. The few runtime functions below
  (EXTERNAL) are not part of this sum;
- the objects refer to nothing outside the library but EXTERNAL.

Usage: check_footprint.py [--markdown] OBJECT_DIRECTORY
"""

import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BUDGET = 4096
PUBLIC_UNITS = ("Certificates", "Flow", "LP", "MIP", "QP", "Sparse")
EXTERNAL = re.compile(
    r"mem(cpy|set|move|cmp)|bzero"
    # What a failed run-time check or precondition calls, which the proof
    # shows never to happen as long as the callers keep the preconditions
    r"|__gnat_rcheck_CE_\w+"
    r"|system__assertions__raise_assert_failure"
    # 'Floor, 'Ceiling, 'Rounding
    r"|system__fat_lflt__attr_long_float__\w+"
    r"|floor|ceil|round|trunc"
)

NODE = re.compile(r'node: \{ title: "([^"]+)" label: "([^"]*)"')
EDGE = re.compile(r'edge: \{ sourcename: "([^"]+)" targetname: "([^"]+)"')
LABEL = re.compile(
    r"^(?P<name>[^\\]+)\\n.*?(?P<file>[^\\/:]+\.ad[bs]):\d+:\d+"
    r"\\n(?P<size>\d+) bytes \((?P<kind>[a-z,]+)\)")


def units() -> set[str]:
    """The names of the library's object files, without their ending."""
    return {path.stem for path in (ROOT / "src").glob("*.ad[bs]")}


def undefined(path: Path) -> list[str]:
    output = subprocess.run(
        [os.environ.get("NM", "nm"), "-u", str(path)],
        capture_output=True, text=True, check=True).stdout
    names = []
    for line in output.splitlines():
        if not line.strip() or line.rstrip().endswith(":"):
            continue
        name = line.split()[-1]
        # Mach-O puts an underscore in front of every name.
        names.append(name[1:] if sys.platform == "darwin" else name)
    return names


def main() -> int:
    arguments = [a for a in sys.argv[1:] if not a.startswith("--")]
    markdown = "--markdown" in sys.argv[1:]
    sys.stdout.reconfigure(encoding="utf-8")
    if len(arguments) != 1:
        sys.exit(__doc__)
    directory = Path(arguments[0])
    failures = []

    # A unit without a file would be missing from every check.
    for ending in ("o", "ci"):
        found = {path.stem for path in directory.glob(f"*.{ending}")}
        if missing := units() - found:
            sys.exit(f"no .{ending} file in {directory} for "
                     + ", ".join(sorted(missing)))

    frames: dict[str, re.Match] = {}
    edges: dict[str, set[str]] = {}
    for unit in sorted(units()):
        text = (directory / f"{unit}.ci").read_text(
            encoding="utf-8", errors="replace")
        for title, label in NODE.findall(text):
            if match := LABEL.match(label):
                frames[title] = match
        for source, target in EDGE.findall(text):
            edges.setdefault(source, set()).add(target)
    for title, frame in sorted(frames.items()):
        # "dynamic,bounded" is a frame with an upper bound, the one reported.
        if frame["kind"] not in ("static", "dynamic,bounded"):
            failures.append(f"the frame of {title} is {frame['kind']}")

    deepest: dict[str, tuple[int, tuple[str, ...]]] = {}

    def depth(title: str, path: tuple[str, ...]) -> tuple[int, tuple[str, ...]]:
        if title in path:
            sys.exit("recursion: " + " -> ".join(path + (title,)))
        if title not in deepest:
            below = max((depth(callee, path + (title,))
                         for callee in edges.get(title, ())
                         if callee in frames), default=(0, ()))
            deepest[title] = (int(frames[title]["size"]) + below[0],
                              (title,) + below[1])
        return deepest[title]

    rows = []
    for unit in PUBLIC_UNITS:
        spec = (ROOT / "src" / f"optimization-{unit.lower()}.ads").read_text(
            encoding="utf-8")
        visible = spec.split("\nprivate\n")[0]
        public = {name.lower() for name in
                  re.findall(r"^   (?:procedure|function)\s+(\w+)", visible,
                             re.M)}
        entries = [title for title in frames
                   if (m := re.fullmatch(
                       rf"_?optimization__{unit.lower()}__([a-z_0-9]+?)(?:__\d+)?",
                       title)) and m.group(1) in public]
        if not entries:
            failures.append(f"no public subprogram of {unit} in the graph")
        worst = max(((*depth(title, ()), title) for title in entries),
                    default=(0, (), ""))
        rows.append((unit, worst))
        if worst[0] > BUDGET:
            failures.append(
                f"{worst[2]} needs {worst[0]} bytes of stack (budget "
                f"{BUDGET}): " + " -> ".join(worst[1]))

    for unit in sorted(units()):
        for name in undefined(directory / f"{unit}.o"):
            if not re.match(r"optimization_(_|E$)", name) \
                    and not EXTERNAL.fullmatch(name):
                failures.append(f"{unit} refers to {name}")

    if markdown:
        print("| Package | Deepest chain of calls | Stack |")
        print("| --- | --- | ---: |")
    for unit, (size, chain, _) in rows:
        calls = (" → " if markdown else " -> ").join(
            frames[title]["name"] for title in chain)
        if markdown:
            print(f"| `Optimization.{unit}` | {calls} | {size:,} bytes |")
        else:
            print(f"{size:>6,} bytes  Optimization.{unit}: {calls}")
    if failures:
        sys.exit("footprint check failed:\n  " + "\n  ".join(failures))
    if not markdown:
        print(f"{len(frames)} stack frames, all of a fixed size; the objects "
              "refer to nothing but a few runtime functions")
    return 0


if __name__ == "__main__":
    sys.exit(main())
