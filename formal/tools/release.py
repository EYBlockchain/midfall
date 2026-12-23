#!/usr/bin/env python3
"""May this pair of contracts, printed by the Rust generator, be deployed?

    tools/release.py KEY_DIR KEY.sol VERIFIER.sol --solc SOLC [--runs 200]

KEY_DIR       the verifying key and the generator's settings, as corpus/pin-outputs/helper writes them
KEY.sol       the key contract, VERIFIER.sol the verifier: the files that will be compiled
SOLC, --runs  the compiler and the optimizer setting of the deployment

The theorems of formal/ are about the text that the certified generator prints. What goes on chain is
the Rust generator's text (docs/PLAN.md, decision 101). This command answers, for one pair, the
questions that lie between the two, and one that no theorem can answer:

  proofs   Does the library build here, so that the theorems hold of this checkout's generator?
  text     Does the certified generator, run on the key, print the same two files, byte for byte?
  reading  Does the trusted reader find in the files what the theorems speak of?
  setup    Is the setup's secret point an approved one? With a setup whose secret is known, anyone can
           make a proof of anything, and the Rust verifier and the contract both accept it.
  memory   In the compiled verifier, does solc keep variables where the verifier's assembly writes?
           This is a test on random proofs (tools/spillcheck), not a proof.

The first four are asked by midfall-deployed-key (test/corpus/DeployedKey.lean).

What it does not say:
  * that the bytecode on the chain comes from these files with this compiler and these settings, and
    that the verifier was given the address of this key contract (`Linked` in the theorems);
  * that the key is the key of the intended circuit, or that the number of public inputs is right;
  * that the theorems are what they should be: tools/gates.py checks the axioms and the trusted files.

Exit code 0 only if every answer is yes; 1 if one is no; 2 if a question could not be asked.
"""
import argparse, concurrent.futures as cf, hashlib, json, os, pathlib, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PROGRAM = "midfall-deployed-key"


def run(cmd, **kw):
    """The exit code and the output of a program."""
    p = subprocess.run([str(c) for c in cmd], text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, **kw)
    return p.returncode, p.stdout


def build():
    """Build the proofs and the program. Lake does nothing for what is up to date, so a program older
    than its sources is never used."""
    env = dict(os.environ)
    v = (ROOT / "lean-toolchain").read_text().strip().rsplit(":v", 1)[-1]  # the version, not any
    for tc in (ROOT / ".toolchain").glob(f"lean-{v}-*"):
        env["PATH"] = f"{tc / 'bin'}:{env['PATH']}"
    return run(["lake", "build", "Midfall", PROGRAM], cwd=ROOT, env=env)


def flag_forms(key_dir):
    """The `--words` that spillcheck needs. An accumulator made of points and scalars has two public
    inputs that say `this point is the identity`: they must be 0 or 1, and random ones end the run too
    early. They are the 5th and the 11th word of the accumulator. If this were wrong, spillcheck would
    answer NOT CHECKED, which is not a yes."""
    acc = json.loads((key_dir / "generator_config.json").read_text()).get("accumulator")
    if not acc or acc["kind"] != "PointAndScalar":
        return []
    a, b = acc["offset"] + 4, acc["offset"] + 10
    return [w for v in (0, 1) for w in ("--words", f"{a}={v},{b}={v}")]


def memory(a):
    """The question about solc's memory: (exit code of spillcheck, the line of the report)."""
    code, out = run([sys.executable, "-I", ROOT / "tools/spillcheck/spillcheck.py", a.solc, a.verifier,
                     a.key, "--runs", a.runs, *flag_forms(a.key_dir)])
    lines = out.strip().splitlines() or ["no output"]
    # 0 and 1 are also exit codes of a crash or of an empty run: the verdict must be there
    if code == 0 and lines[-1].startswith(("VERDICT: no interference", "VERDICT: nothing reserved")):
        return 0, "ok: memory: " + lines[-1][len("VERDICT: "):]
    if code == 1 and lines[-1].startswith("VERDICT: INTERFERENCE"):
        return 1, "FAIL: memory: " + lines[-1][len("VERDICT: "):]
    return 2, "FAIL: memory: not checked: " + lines[-1][:300]


def check(a):
    """Every question but the first, for the pair `a`: (exit code, the lines of the report)."""
    with cf.ThreadPoolExecutor(2) as ex:
        text = ex.submit(run, [ROOT / ".lake/build/bin" / PROGRAM, a.key_dir, a.key, a.verifier])
        mem = ex.submit(memory, a)
        (tcode, tout), (mcode, mline) = text.result(), mem.result()
    lines = tout.strip().splitlines() + [mline]
    failed = dict.fromkeys(l.split(": ")[1] for l in lines if l.startswith("FAIL: "))
    if tcode == 0 and mcode == 0 and not failed:
        return 0, lines + ["MAY BE DEPLOYED, compiled with this compiler and these settings"]
    why = ", ".join(failed) or f"exit codes {tcode} and {mcode}"
    return (1 if tcode in (0, 1) and mcode in (0, 1) else 2), lines + ["DO NOT DEPLOY: " + why]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("key_dir", type=pathlib.Path, metavar="KEY_DIR")
    ap.add_argument("key", type=pathlib.Path, metavar="KEY.sol")
    ap.add_argument("verifier", type=pathlib.Path, metavar="VERIFIER.sol")
    ap.add_argument("--solc", type=pathlib.Path, required=True)
    ap.add_argument("--runs", type=int, default=200)
    a = ap.parse_args()
    a.key_dir, a.key, a.verifier, a.solc = (p.resolve() for p in (a.key_dir, a.key, a.verifier, a.solc))
    missing = [str(p) for p in (a.key_dir / "generator_config.json", a.key, a.verifier, a.solc)
               if not p.is_file()]
    if missing:
        print("DO NOT DEPLOY: not found: " + ", ".join(missing)); return 2

    # what was looked at: a record to keep with the deployment
    _, commit = run(["git", "-C", ROOT, "rev-parse", "HEAD"])
    _, dirty = run(["git", "-C", ROOT, "status", "--porcelain", "--", "."])
    _, ver = run([a.solc, "--version"])
    print(f"formal/ at {commit.strip()}{', WITH UNCOMMITTED CHANGES' if dirty.strip() else ''}")
    for p in (a.key, a.verifier):
        print(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}")
    print(f"settings: solc {ver.strip().splitlines()[-1].removeprefix('Version: ')}, via-IR, "
          f"EVM version cancun, optimizer runs {a.runs}")

    code, out = build()
    if code != 0:
        print("FAIL: proofs: the library does not build")
        print("\n".join([l for l in out.splitlines() if "error" in l][:20]))
        print("DO NOT DEPLOY: proofs"); return 2
    print("ok: proofs: the library and the certified generator build")
    code, lines = check(a)
    print("\n".join(lines))
    return code


if __name__ == "__main__":
    sys.exit(main())
