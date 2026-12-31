#!/usr/bin/env python3
"""Check the proposal without adding the samples to either library."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2]
SECURITY = FORMAL / "security"
SAMPLES = ("Native", "Draws", "Reference", "History", "Release", "Calldata", "Key", "Composition")
ALLOWED = {"propext", "Classical.choice", "choice", "Quot.sound"}


def build(directory, *modules):
    subprocess.run(["lake", "build", *("+" + name for name in modules)], cwd=directory, check=True)


def check(folder):
    path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=SECURITY, text=True
    ).strip()
    env = dict(os.environ, LEAN_PATH=str(folder) + os.pathsep + path)
    total = 0
    # The sample files intentionally use top-level theorem names and explicit
    # axiom printouts. Check for missing or unrecognized results, too.
    for name in SAMPLES:
        src = HERE / (name + ".lean")
        code = src.read_text()
        expected = set(re.findall(r"^theorem (\w+)", code, re.M))
        printed = re.findall(r"^#print axioms (\w+)$", code, re.M)
        if not expected or set(printed) != expected or len(printed) != len(expected):
            raise SystemExit(f"Check the axiom list in {name}")
        result = subprocess.run(
            ["lean", "-DwarningAsError=true", "-R", str(HERE), "-o", str(folder / (name + ".olean")),
             str(src)], cwd=SECURITY, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        )
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        seen = set()
        for line in result.stdout.splitlines():
            match = re.fullmatch(
                rf"'Midfall\.RepairPlan\.{name}\.(\w+)' "
                r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line
            )
            if match is None:
                continue
            axioms = {s.strip() for s in (match[2] or "").split(",") if s.strip()}
            if not axioms <= ALLOWED:
                raise SystemExit(f"{name}.{match[1]} has additional axioms: {axioms - ALLOWED}")
            seen.add(match[1])
        if seen != expected:
            raise SystemExit(f"Missing or unexpected axiom results for {name}: {seen ^ expected}")
        total += len(seen)
    print(f"Checked {len(SAMPLES)} proposal files and {total} theorem axiom lists.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-build", action="store_true", help="use already built dependencies")
    args = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    if not args.no_build:
        build(FORMAL, "Midfall.Proofs.Main", "Midfall.Proofs.Text.Unique",
              "Midfall.Proofs.Coverage.Main", "ArkLib.Commitments.Functional.KZG.Basic",
              "Cslib.Probability.PMF", "Cslib.Probability.StatisticalDistance",
              "VCVio.OracleComp.Constructions.SampleableType.Measure")
        build(SECURITY, "MidfallSecurity.Assembly.Headline", "MidfallSecurity.Assembly.Contract",
              "MidfallSecurity.Assembly.T6", "MidfallSecurity.Code.KeyCheck")
    with tempfile.TemporaryDirectory(prefix="midfall-plan-") as tmp:
        check(Path(tmp))
