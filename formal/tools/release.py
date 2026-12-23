#!/usr/bin/env python3
"""May this pair of contracts, printed by the Rust generator, be deployed?

    tools/release.py KEY_DIR KEY.sol VERIFIER.sol --solc SOLC [--runs 200] [--allow-dirty]

KEY_DIR       the verifying key and the generator's settings, as corpus/pin-outputs/helper writes them
KEY.sol       the key contract, VERIFIER.sol the verifier: the files that will be compiled
SOLC, --runs  the compiler and the optimizer setting of the deployment
--allow-dirty answer although tracked files of formal/ have uncommitted changes; the answer says so

The theorems of formal/ are about the text that the certified generator prints. What goes on chain is
the Rust generator's text (docs/PLAN.md, decision 101). This command answers, for one pair, the
questions that lie between the two, and one that no theorem can answer:

  proofs   Do the theorems hold of this checkout's generator, and are they the approved ones? The
           library builds; none of its declarations rests on an axiom other than Lean's three, so
           there is no `sorry`; no word in it could keep a declaration from Lean's kernel; each
           statement has its theorem (Midfall/Proofs/Headline.lean); the trusted files and the
           definitions behind the statements have the recorded fingerprints. These are the checks of
           tools/gates.py, by the same functions. The other checks of gates.py are not run.
  text     Does the certified generator, run on the key, print the same two files, byte for byte?
  reading  Does the trusted reader find in the files what the theorems speak of?
  setup    Is the setup's secret point an approved one? With a setup whose secret is known, anyone can
           make a proof of anything, and the Rust verifier and the contract both accept it.
  memory   In the compiled verifier, does solc keep variables where the verifier's assembly writes?
           This is a test on random proofs (tools/spillcheck), not a proof. A statement that no run
           executed counts against the pair, unless its addresses lie outside solc's part of memory
           whatever its variables hold, or no call with this key can reach it (a run with the call
           unknown, tools/spillcheck/reach.py); the answer says how many were set aside for the
           second reason, and the report always says which statements never ran. The answer is for
           this key and this compiler. When it is not a plain yes, the report has all that
           spillcheck said.

Text, reading and setup are asked by midfall-deployed-key (test/corpus/DeployedKey.lean).

The record of a deployment is a commit. So the answer is also no when a tracked file of formal/ has
uncommitted changes, unless --allow-dirty is given. Files that git does not track are counted in the
report and do not matter: the library contains only what its tracked files import.

What it does not say:
  * that the bytecode on the chain comes from these files with this compiler and these settings, and
    that the verifier was given the address of this key contract (`Linked` in the theorems);
  * that the compiler is one to deploy with. Any solc is taken. The record gives the SHA-256 of the
    binary and says whether solc's own list of builds, if a `list.json` lies beside the binary, has
    that hash; which versions are acceptable is for whoever deploys to decide;
  * that the key is the key of the intended circuit, or that the number of public inputs is right;
  * that the recorded fingerprints were approved by the right person: whoever can change the trusted
    files can also record new fingerprints (tools/gates.py --accept-statements).

Exit code 0 only if every answer is yes; 1 if one is no; 2 if a question could not be asked. When the
answer about the proofs is no, the later questions are not asked.
"""
import argparse, concurrent.futures as cf, hashlib, json, pathlib, subprocess, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))  # works under `python3 -I`
import gates  # noqa: E402  (tools/gates.py)

ROOT = pathlib.Path(__file__).resolve().parent.parent
PROGRAM = "midfall-deployed-key"


def run(cmd, **kw):
    """The exit code and the output of a program."""
    p = subprocess.run([str(c) for c in cmd], text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, **kw)
    return p.returncode, p.stdout


def proofs():
    """The question about the proofs, with the functions of the gate: (whether the answer is yes, the
    lines of the report). Lake does nothing for what is up to date, so a program older than its sources
    is never used."""
    asked = [("no word that leaves a proof open or unchecked", gates.forbidden_words()),
             ("a theorem for each statement", gates.headline()),
             ("trusted files", gates.changed_files(gates.fingerprints()))]
    bad, _ = gates.build(["Midfall", PROGRAM])
    asked.append(("build and axioms", bad))
    if not bad:
        asked.append(("axioms of every declaration", gates.axiom_walk()[0]))
        p = gates.run_closure()
        asked.append(("trusted files, complete", gates.trusted_closure(p)[0]))
        if p.returncode == 0:
            asked.append(("trusted definitions", gates.definitions_changes(gates.definitions(p)[0])))
    lines = []
    for name, bad in asked:
        if bad:
            lines += [f"FAIL: proofs: {name}"] + ["    " + b for b in bad[:20]]
            if len(bad) > 20: lines.append(f"    and {len(bad) - 20} more")
    return not lines, lines or ["ok: proofs: the library and the certified generator build; the axioms and "
                                "the trusted files are the approved ones"]


def uncommitted(folder):
    """The changes to tracked files of `folder`, and the number of files that git does not track, as
    `git status` gives them. Without an answer from git nobody knows what was looked at: that is a
    change too."""
    code, out = run(["git", "-C", folder, "status", "--porcelain", "--", "."])
    if code != 0: return ["git does not say: " + out.strip()[:200]], 0
    lines = out.splitlines()
    return [l for l in lines if not l.startswith("??")], sum(l.startswith("??") for l in lines)


def judged(code, lines, dirty, allowed):
    """The answer `lines`, whose last line is the verdict, for a checkout with the uncommitted changes
    `dirty`."""
    if not dirty: return code, lines
    *lines, last = lines
    if allowed: return code, lines + [last + "; formal/ HAS UNCOMMITTED CHANGES (--allow-dirty)"]
    last = last + ", uncommitted changes" if last.startswith("DO NOT DEPLOY: ") else \
        "DO NOT DEPLOY: uncommitted changes"
    return max(code, 1), lines + [last]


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


def compiler(solc):
    """The record of the compiler: the SHA-256 of the binary, and whether the list of official builds
    beside it (`list.json` of binaries.soliditylang.org, as `.toolchain/solc` keeps it) has that
    hash. A record, not a verdict: the tool takes any solc."""
    digest = hashlib.sha256(solc.read_bytes()).hexdigest()
    listed = solc.parent / "list.json"
    if not listed.is_file(): said = "no list.json beside it to compare with"
    else:
        try:
            hit = [b for b in json.loads(listed.read_text())["builds"]
                   if b.get("sha256", "").removeprefix("0x") == digest]
            said = (f"an official build, {hit[0].get('longVersion', '?')}" if hit
                    else "NOT in the list.json beside it")
        except (ValueError, KeyError, TypeError, AttributeError):
            said = "the list.json beside it is not readable"
    return f"{digest}  {solc.name} (the compiler: {said})"


def memory(a):
    """The question about solc's memory: (exit code of spillcheck, the lines of the report)."""
    code, out = run([sys.executable, "-I", ROOT / "tools/spillcheck/spillcheck.py", a.solc, a.verifier,
                     a.key, "--runs", a.runs, *flag_forms(a.key_dir)])
    return memory_report(code, out)


def memory_report(code, out):
    """The report on an exit code and an output of spillcheck. What was not executed is said in every
    case; the whole output follows when the verdict is not the clean one."""
    lines = out.strip().splitlines() or ["no output"]
    last, never = lines[-1], [l for l in lines if l.startswith("statements never executed")]
    # 0 and 1 are also exit codes of a crash or of an empty run: the verdict must be there
    if code == 0 and last.startswith("VERDICT: nothing reserved"):
        return 0, ["ok: memory: " + last[len("VERDICT: "):]]  # then spillcheck runs nothing
    if code == 0 and last.startswith("VERDICT: no interference") and never:
        return 0, ["ok: memory: " + last[len("VERDICT: "):]] + ["note: memory: " + l for l in never]
    whole = ["    | " + l for l in lines]
    if code == 1 and last.startswith("VERDICT: INTERFERENCE"):
        return 1, ["FAIL: memory: " + last[len("VERDICT: "):]] + whole
    return 2, ["FAIL: memory: not checked: " + last[:300]] + whole


def check(a):
    """Every question but the first, for the pair `a`: (exit code, the lines of the report)."""
    with cf.ThreadPoolExecutor(2) as ex:
        text = ex.submit(run, [ROOT / ".lake/build/bin" / PROGRAM, a.key_dir, a.key, a.verifier])
        mem = ex.submit(memory, a)
        (tcode, tout), (mcode, mlines) = text.result(), mem.result()
    lines = tout.strip().splitlines() + mlines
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
    ap.add_argument("--allow-dirty", action="store_true",
                    help="answer although tracked files of formal/ have uncommitted changes")
    a = ap.parse_args()
    a.key_dir, a.key, a.verifier, a.solc = (p.resolve() for p in (a.key_dir, a.key, a.verifier, a.solc))
    missing = [str(p) for p in (a.key_dir / "generator_config.json", a.key, a.verifier, a.solc)
               if not p.is_file()]
    if missing:
        print("DO NOT DEPLOY: not found: " + ", ".join(missing)); return 2

    # what was looked at: a record to keep with the deployment
    _, commit = run(["git", "-C", ROOT, "rev-parse", "HEAD"])
    dirty, untracked = uncommitted(ROOT)
    _, ver = run([a.solc, "--version"])
    print(f"formal/ at {commit.strip()}{', WITH UNCOMMITTED CHANGES:' if dirty else ''}")
    for l in dirty[:20]: print("    " + l)
    if len(dirty) > 20: print(f"    and {len(dirty) - 20} more")
    if untracked: print(f"note: {untracked} files or folders of formal/ are not tracked by git")
    for p in (a.key, a.verifier):
        print(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}")
    print(compiler(a.solc))
    print(f"settings: solc {ver.strip().splitlines()[-1].removeprefix('Version: ')}, via-IR, "
          f"EVM version cancun, optimizer runs {a.runs}")

    good, lines = proofs()
    print("\n".join(lines))
    code, lines = check(a) if good else (2, ["DO NOT DEPLOY: proofs"])
    code, lines = judged(code, lines, dirty, a.allow_dirty)
    print("\n".join(lines))
    return code


if __name__ == "__main__":
    sys.exit(main())
