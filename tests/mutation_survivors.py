#!/usr/bin/env python3
"""List the mutants of a mutation run for a person to judge.

Usage: mutation_survivors.py [--fail] [--merge FOLDER] [FOLDER]...

Reads what a run of tests/adamutant_run.sh left in .adamutant, or in the
FOLDERs, which are such folders that the jobs of the mutation workflow kept,
one for each shard: of its report, only the mutants on its own lines count,
which tests/mutation_shards.py wrote to lines.json. Prints, as Markdown and to
the GitHub step summary when there is one, the score of each file, every
mutant that went undetected (Survived or NoCoverage, a proof that ran out of
time included), and every mutant that only the proof detected, in AdaMutant's
three groups: confirmed by a counterexample run with the real code, a contract
that says too little, and undecided. Undetected mutants are not a failure;
with --fail, the script exits 1 if there is one.

The report does not say which mutants change a contract, which AdaMutant
leaves out of the candidates for a missing test (no test can detect a weaker
postcondition), nor where the proof proves anything. Both are in AdaMutant's
console output, which tests/adamutant_run.sh keeps in console.txt: when it is
there, the candidates are those the console lists, and its list of places
where the proof proves anything is added.

A folder without a report comes from a run that did not finish.
tests/adamutant_run.sh writes AdaMutant's exit status to the file status when
it exits: a non-zero status is an error (a baseline that fails, a mistake in
the configuration), and the script prints the console's errors and exits 1;
no status means that the run was stopped (the time limit), and the script
says how far it got.

--merge writes the mutants of all the folders to FOLDER as one report, as
AdaMutant does: mutation-report.json, which can be the --baseline of the next
run, and mutation-report.html.
"""

import argparse
import json
import os
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DETECTED = {"Killed", "Timeout"}
UNDETECTED = {"Survived", "NoCoverage"}
CANDIDATES = "Detected only by the proof"
VACUOUS = "The proof of the unmodified project proves anything here"
# Where AdaMutant's page holds the report
PAGE_DATA = re.compile(r'(<script id="data" type="application/json">).*?'
                       r"(</script>)", re.S)


class Run:
    """What one run of AdaMutant left in a folder"""

    def __init__(self, folder: Path):
        def text(name: str) -> str | None:
            path = folder / name
            return path.read_text(encoding="utf-8") if path.is_file() else None

        self.name = folder.name
        report = text("reports/mutation-report.json")
        self.report = json.loads(report) if report else None
        if self.report and (lines := text("lines.json")):
            own = json.loads(lines)
            for path, entry in self.report["files"].items():
                entry["mutants"] = [
                    mutant for mutant in entry["mutants"]
                    if any(first <= mutant["location"]["start"]["line"] <= last
                           for first, last in own.get(path, []))]
        self.page = text("reports/mutation-report.html")
        self.console = text("console.txt")
        self.status = (text("status") or "").strip()

    @property
    def failed(self) -> bool:
        return self.report is None and self.status not in ("", "0")

    def lists(self) -> tuple[set[str] | None, list[str]]:
        """The ids of the candidates for a missing test (None if not known),
        and the places where the proof proves anything, from AdaMutant's
        console output. A section starts with an unindented line and ends at
        the next one."""
        if self.console is None:
            return None, []
        candidates: set[str] = set()
        vacuous: list[str] = []
        section = ""
        for line in self.console.splitlines():
            if line and not line[0].isspace():
                section = (CANDIDATES if line.startswith(CANDIDATES)
                           else VACUOUS if line.startswith(VACUOUS) else "")
            elif section == CANDIDATES:
                match = re.match(r"\s+#(\d+) ", line)
                if match:
                    candidates.add(match.group(1))
            elif section == VACUOUS and line.strip():
                vacuous.append(line.strip())
        return candidates, vacuous

    def problem(self) -> str:
        """Why there is no report"""
        if self.failed:
            errors = [line for line in (self.console or "").splitlines()
                      if "error" in line.lower()]
            return (f"AdaMutant failed in {self.name} (exit status "
                    f"{self.status}):\n\n"
                    + "".join(f"    {line}\n" for line in errors[-20:]))
        if self.console is None:
            return f"{self.name} did not start or left no output.\n"
        done = re.findall(r"^\[(\d+)/(\d+)\] (\w+)", self.console, re.M)
        text = f"{self.name} was stopped before AdaMutant wrote its report"
        if done:
            counts = Counter(status for _, _, status in done)
            text += (f": {len(done)} of {done[-1][1]} mutants ran ("
                     + ", ".join(f"{n} {s}" for s, n in sorted(counts.items()))
                     + "); console.txt, kept with the reports, has their ids")
        return text + ".\n"


def cell(text: str) -> str:
    text = " ".join(text.split()).replace("|", "\\|").replace("`", "'")
    return f"`{text}`"


def by_proof(mutant: dict) -> bool:
    return (mutant["status"] == "Killed"
            and mutant.get("statusReason", "").startswith("proof failed"))


def proof_group(reason: str) -> str:
    if reason.startswith("proof failed, confirmed: "):
        return "Confirmed"
    if reason.startswith("proof failed, a contract says too little: "):
        return "A contract says too little"
    return "Undecided"


def row(path: str, lines: list[str], mutant: dict, *cells: str) -> str:
    start, end = mutant["location"]["start"], mutant["location"]["end"]
    text = lines[start["line"] - 1]
    original = (text[start["column"] - 1:end["column"] - 1]
                if start["line"] == end["line"]
                else text[start["column"] - 1:] + " ...")
    first, *rest = cells
    return " | ".join(["", f"{path}:{start['line']}", first,
                       mutant["mutatorName"], cell(original),
                       cell(mutant["replacement"]), *rest, ""]).strip()


def score(counts: Counter[str]) -> str:
    detected = counts["tests"] + counts["proof"]
    scored = detected + counts["undetected"]
    return f"{100 * detected / scored:.1f}%" if scored else "n/a"


def summary(runs: list[Run]) -> tuple[str, int]:
    """The Markdown text, and how many mutants went undetected"""
    files: dict[str, Counter[str]] = {}
    undetected: list[tuple[str, int, str]] = []
    proof_only: list[tuple[str, int, str]] = []
    vacuous: set[str] = set()
    for run in runs:
        if run.report is None:
            continue
        candidates, places = run.lists()
        vacuous.update(places)
        for path, entry in run.report["files"].items():
            counts = files.setdefault(path, Counter())
            lines = entry["source"].splitlines()
            for mutant in entry["mutants"]:
                status, reason = mutant["status"], mutant.get(
                    "statusReason", "")
                place = path, mutant["location"]["start"]["line"]
                if status in UNDETECTED:
                    counts["undetected"] += 1
                    if "the proof did not finish within the timeout" in reason:
                        status += " (proof timed out)"
                    undetected.append((*place, row(path, lines, mutant,
                                                   status)))
                elif by_proof(mutant):
                    counts["proof"] += 1
                    # The others change a contract: no test could detect them.
                    if candidates is None or str(mutant["id"]) in candidates:
                        proof_only.append((*place, row(
                            path, lines, mutant, proof_group(reason),
                            cell(reason))))
                elif status in DETECTED:
                    counts["tests"] += 1
                elif "unchanged since" not in reason:
                    counts[status] += 1

    total: Counter[str] = Counter()
    for counts in files.values():
        total += counts
    text = ["## Mutation testing", ""]
    text += [run.problem() for run in runs if run.report is None]
    if files:
        text += ["| File | Score | Detected by the tests | Only by the proof "
                 "| Undetected | Equivalent | Not compiled |",
                 "| --- | ---: | ---: | ---: | ---: | ---: | ---: |"]
        text += [f"| {name} | {score(counts)} | {counts['tests']:,} "
                 f"| {counts['proof']:,} | {counts['undetected']:,} "
                 f"| {counts['Ignored']:,} | {counts['CompileError']:,} |"
                 for name, counts in [*sorted(files.items()),
                                      ("All", total)] if counts]
    if undetected:
        text += ["", "Undetected by the tests and the proof:", "",
                 "| Location | Status | Mutator | Original | Replacement |",
                 "| --- | --- | --- | --- | --- |",
                 *(line for _, _, line in sorted(undetected))]
    if proof_only:
        text += ["", "Detected only by the proof (candidates for a missing "
                 "test):", "",
                 "| Location | Group | Mutator | Original | Replacement "
                 "| GNATprove |",
                 "| --- | --- | --- | --- | --- | --- |",
                 *(line for _, _, line in sorted(proof_only))]
    if vacuous:
        text += ["", "Where the proof of the unmodified project proves "
                 "anything (mutants there survive the proof):", "",
                 *(f"- {cell(place)}" for place in sorted(vacuous))]
    return "\n".join(text) + "\n", total["undetected"]


def merge(runs: list[Run], folder: Path) -> None:
    done = [run for run in runs if run.report is not None]
    if not done:
        return
    files: dict[str, dict] = {}
    for run in done:
        for path, entry in run.report["files"].items():
            files.setdefault(path, {**entry, "mutants": []})[
                "mutants"].extend(entry["mutants"])
    mutants = [mutant for _, entry in sorted(files.items())
               for mutant in entry["mutants"]]
    for number, mutant in enumerate(mutants, 1):
        mutant["id"] = str(number)
    text = json.dumps({**done[0].report, "files": dict(sorted(files.items()))},
                      ensure_ascii=False)
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "mutation-report.json").write_text(text, encoding="utf-8",
                                                 newline="\n")
    if done[0].page:
        data = text.replace("<", "\\u003c")
        (folder / "mutation-report.html").write_text(
            PAGE_DATA.sub(lambda m: m[1] + data + m[2], done[0].page, count=1),
            encoding="utf-8", newline="\n")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--fail", action="store_true",
                        help="exit 1 if any mutant went undetected")
    parser.add_argument("--merge", type=Path, metavar="FOLDER",
                        help="write one report of all the folders")
    parser.add_argument("folders", nargs="*", type=Path)
    arguments = parser.parse_args()
    runs = [Run(folder) for folder in
            arguments.folders or [ROOT / ".adamutant"]]
    text, undetected = summary(runs)
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stdout.write(text)
    if step_summary := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(step_summary, "a", encoding="utf-8") as out:
            out.write(text)
    if arguments.merge:
        merge(runs, arguments.merge)
    return 1 if (any(run.failed for run in runs)
                 or arguments.fail and undetected) else 0


if __name__ == "__main__":
    sys.exit(main())
