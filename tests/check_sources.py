#!/usr/bin/env python3
"""Check the rules for the sources that no compiler checks.

- The core (src/*.ad?) is SPARK in every unit, assumes nothing, and uses
  nothing outside itself but the exact numbers of its ghost code. The same
  holds for the callers that test its contracts (tests/proof).
- The specification packages (Optimization.Spec and below) are ghost and do
  not depend on the code that is proved against them.
- The C header says the same as the Ada types, and the module-definition file
  for Visual C++ has all its functions.
- Lines are at most 79 characters long, and the comment boxes are closed.

Usage: check_sources.py [--fix]   (--fix closes the comment boxes)
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CORE = sorted((ROOT / "src").glob("*.ad[bs]"))
CALLERS = sorted((ROOT / "tests" / "proof").glob("*.ad[bs]"))
C_LAYER = sorted((ROOT / "src" / "c_api").glob("*.ad[bs]"))
OTHERS = sorted(path for folder in ("tests", "examples")
                for path in (ROOT / folder).glob("*.ad[bs]"))
FIX = "--fix" in sys.argv[1:]

# What would make the proof say less than it seems to, or what an embedded
# program cannot have
FORBIDDEN = {
    r"\bpragma\s+Assume\b": "an assumption",
    r"\bpragma\s+Annotate\b": "an annotation of the proof",
    r"\bSPARK_Mode\s*(=>|\()\s*Off\b": "code outside SPARK",
    r"\bpragma\s+(Import|Export|Suppress|Unsuppress|Machine_Code)\b":
        "a pragma that the proof cannot see through",
    r"\bwith\s+(Import|Export|Address)\b|'\s*Address\b": "an address",
    r"\bUnchecked_\w+": "an unchecked operation",
    r"\bnew\s+\w+(\.\w+)*\s*'": "an allocator",
    r"\baccess\b": "an access type",
    r"'\s*(Reduce|Parallel_Reduce|Image)\b":
        "an attribute that is kept to the tests",
}
ALLOWED_UNITS = re.compile(
    r"optimization(\.\w+)*|ada\.numerics\.big_numbers\.big_(reals|integers)")
SPEC_UNITS = re.compile(
    r"optimization(\.types|\.spec(\.\w+)*)?"
    r"|ada\.numerics\.big_numbers\.big_(reals|integers)")

failures: list[str] = []


def fail(path: Path, line: int, what: str) -> None:
    failures.append(f"{path.relative_to(ROOT).as_posix()}:{line}: {what}")


def code_of(text: str) -> str:
    """The text without comments and strings, with the same lines."""
    return re.sub(r'"[^"\n]*"', '""', re.sub(r"--[^\n]*", "", text))


def line_of(text: str, position: int) -> int:
    return text.count("\n", 0, position) + 1


def with_clauses(code: str) -> list[tuple[str, int]]:
    """The units that the context clause names."""
    start = re.search(r"^\s*(private\s+)?(package|procedure|function)\b", code,
                      re.M)
    context = code[:start.start()] if start else code
    return [(name.strip().lower(), line_of(code, clause.start()))
            for clause in re.finditer(
                r"^\s*(?:private\s+|limited\s+)*with\s+([\w.,\s]+);", context,
                re.M)
            for name in clause.group(1).split(",")]


def check_core(path: Path, code: str) -> None:
    for pattern, what in FORBIDDEN.items():
        for match in re.finditer(pattern, code, re.I):
            fail(path, line_of(code, match.start()), what)
    if not re.search(r"\bwith\b[^;]*?\bSPARK_Mode\b", code):
        # The child packages of a ghost package have to say it too.
        fail(path, 1, "SPARK_Mode is not explicit")
    is_spec = path.stem == "optimization-spec" \
        or path.stem.startswith("optimization-spec-")
    allowed = SPEC_UNITS if is_spec else ALLOWED_UNITS
    for name, line in with_clauses(code):
        if not allowed.fullmatch(name):
            fail(path, line, f"depends on {name}")
        elif not is_spec and "big_numbers" in name:
            fail(path, line, "exact numbers outside the specifications")
    if is_spec and path.suffix == ".ads" and not re.search(
            r"\bpackage\s+[\w.]+\s+with\b[^;]*?\bGhost\b(?!\s*=>\s*False)",
            code):
        fail(path, 1, "a specification that is not ghost")


def check_style(path: Path, text: str) -> str:
    """Checks lines and comment boxes; returns the text with these closed."""
    lines = text.split("\n")
    for number, line in enumerate(lines, 1):
        if len(line) > 79:
            fail(path, number, f"{len(line)} characters")
        if line != line.rstrip():
            fail(path, number, "spaces at the end")
        if "\t" in line:
            fail(path, number, "a tab")
    for i in range(1, len(lines) - 1):
        title = re.fullmatch(r"( *)-- (\S.*\S|\S) --", lines[i])
        if not title or not all(
                re.fullmatch(r" *-{5,}", lines[k]) for k in (i - 1, i + 1)):
            continue
        rule = title.group(1) + "-" * (len(lines[i]) - len(title.group(1)))
        for k in (i - 1, i + 1):
            if lines[k] != rule:
                if FIX:
                    lines[k] = rule
                else:
                    fail(path, k + 1, "a comment box that is not closed "
                         "(check_sources.py --fix)")
    return "\n".join(lines)


def check_header() -> None:
    """The enumerations and limits of the C header against the Ada types."""
    header = (ROOT / "src/c_api/ada_optimization.h").read_text(encoding="utf-8")
    root = code_of((ROOT / "src/optimization.ads").read_text(encoding="utf-8"))
    types = code_of(
        (ROOT / "src/optimization-types.ads").read_text(encoding="utf-8"))
    layer = code_of(
        (ROOT / "src/c_api/optimization_c.ads").read_text(encoding="utf-8"))
    path = ROOT / "src/c_api/ada_optimization.h"

    def c_names(enum: str) -> list[str]:
        body = re.search(rf"typedef enum {enum} \{{(.*?)\}}", header, re.S)
        body = re.sub(r"/\*.*?\*/", "", body.group(1), flags=re.S)
        pairs = re.findall(r"ADAOPT_(\w+)\s*=\s*(\d+)", body)
        if [int(value) for _, value in pairs] != list(range(len(pairs))):
            fail(path, 1, f"the values of {enum} are not 0, 1, 2 ...")
        return [name.lower() for name, _ in pairs]

    body = re.search(r"type Solve_Status is\s*\((.*?)\)", root, re.S).group(1)
    if c_names("adaopt_status") != [name.strip().lower()
                                    for name in body.split(",")]:
        fail(path, 1, "adaopt_status is not Solve_Status")
    codes = re.findall(r"(\w+)\s*:\s*constant Result_Code := (\d+);", layer)
    if [("success" if name == "ok" else name, str(value))
            for value, name in enumerate(c_names("adaopt_result"))] \
            != [(name.lower(), value) for name, value in codes]:
        fail(path, 1, "adaopt_result is not Result_Code")

    def ada_number(name: str) -> float:
        value = re.search(rf"\b{name}\s*:\s*constant(?:\s+\w+)?\s*:=\s*([^;]+);",
                          types).group(1).replace("_", "")
        value = value.replace(" ", "")
        if match := re.fullmatch(r"([\d.]+)\*\*(\d+)", value):
            return float(match.group(1)) ** int(match.group(2))
        return float(value)

    for macro, name in (("INFINITY", "Infinity_Bound"),
                        ("MAX_COEFFICIENT", "Max_Coefficient"),
                        ("MAX_DIMENSION", "Max_Dimension"),
                        ("MAX_COST", "Max_Cost"),
                        ("MAX_FLOW", "Max_Flow")):
        text = re.search(rf"#define ADAOPT_{macro} (?:INT64_C\()?([\w.]+)",
                         header).group(1)
        if float(text) != ada_number(name):
            fail(path, 1, f"ADAOPT_{macro} is not {name}")

    exports = ROOT / "src/c_api/adaoptimization.def"
    functions = re.findall(r"^ADAOPT_API[\s\w]*\b(adaopt_\w+)\(", header, re.M)
    if exports.read_text(encoding="utf-8").partition("EXPORTS")[2].split() \
            != functions or not functions:
        fail(exports, 1, "not the functions of the C header")


def main() -> int:
    for path in CORE + CALLERS:
        check_core(path, code_of(path.read_text(encoding="utf-8")))
    for path in CORE + CALLERS + C_LAYER + OTHERS:
        text = path.read_text(encoding="utf-8")
        if not text.startswith("pragma Ada_2022;"):
            # A caller's project may be Ada 2012, and reads the units then.
            fail(path, 1, "no pragma Ada_2022 at the top")
        fixed = check_style(path, text)
        if fixed != text:
            path.write_text(fixed, encoding="utf-8", newline="\n")
            print(f"closed the comment boxes of {path.name}")
    check_header()

    project = (ROOT / "proof.gpr").read_text(encoding="utf-8")
    if not re.search(r'for Source_Dirs use \("src", "tests/proof"\);',
                     project) \
            or "Source_Files" in project or "Excluded" in project:
        failures.append("proof.gpr does not prove all of src and tests/proof")
    if failures:
        sys.exit("source check failed:\n  " + "\n  ".join(failures))
    print(f"{len(CORE)} core sources: SPARK, no assumptions, no other units; "
          "the C header matches the Ada types")
    return 0


if __name__ == "__main__":
    sys.exit(main())
