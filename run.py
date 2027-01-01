"""Solves the cases with the HiGHS that was just built and prints what it says.

usage: python3 run.py PATH_OF_HIGHS
"""
import csv
import re
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
HIGHS = sys.argv[1]
MOST_RULES = 25


def solve(model, **options):
    """Status, objective value and iterations, from the log"""
    options.setdefault("time_limit", 5)
    with tempfile.NamedTemporaryFile("w", suffix=".txt") as file:
        file.write("".join(f"{k} = {v}\n" for k, v in options.items()))
        file.flush()
        text = subprocess.run([HIGHS, "--options_file", file.name, str(model)],
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, timeout=300).stdout
    status = (re.search(r"^\s*(?:Model status\s*:|Status  )\s*(.+?)\s*$", text, re.M)
              or [None, "? " + text[-300:]])[1]
    value = (re.search(r"^\s*(?:Objective value\s*:|Primal bound  )\s*(\S+)", text, re.M)
             or [None, ""])[1]
    steps = (re.search(r"^QP ASM\s+iterations:\s*(\d+)", text, re.M)
             or re.search(r"^\s*QP.*iterations\D*(\d+)", text, re.M) or [None, ""])[1]
    return status, value, steps


print("==", subprocess.run([HIGHS, "--version"], stdout=subprocess.PIPE,
                           text=True).stdout.splitlines()[0])
print("\n== mixed-integer programs")
for model in sorted((HERE / "mip").glob("*.*")):
    normal = solve(model)
    print(model.name, "| default:", *normal, "| presolve off:",
          *solve(model, presolve="off"))
    for rule in range(MOST_RULES):
        other = solve(model, presolve_rule_off=1 << rule)
        if other != normal:
            print(f"    without presolve rule {rule}:", *other)
    print("    mip_feasibility_tolerance 1e-9:",
          *solve(model, mip_feasibility_tolerance=1e-9))
    with tempfile.NamedTemporaryFile("w", suffix=".txt") as file:
        file.write("log_dev_level = 1\n")
        file.flush()
        print(subprocess.run([HIGHS, "--options_file", file.name, str(model)],
                             stdout=subprocess.PIPE, text=True).stdout)

