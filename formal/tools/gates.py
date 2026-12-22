#!/usr/bin/env python3
"""The checks a change to `formal/` must pass (PLAN phase 1, "Scaffold and gates").

    tools/gates.py [--key KEY.sol --verifier VERIFIER.sol] [--accept-statements]

1. Text of `Midfall/`: no `sorry`, `admit`, `native_decide`, `axiom`; lines of at most 100
   characters (ported files excepted); every file has a module docstring; no generator, IR or Reference file imports a proof;
   the Reference imports no Yul.
2. The trusted files (the statements and what they are made of) are the approved ones: their
   SHA-256 is in `tools/statements.sha256`. After an approved change, `--accept-statements` writes
   the new values. No file with a definition that a statement depends on is missing from the list
   (`tools/TrustedClosure.lean`; `Coverage` apart, see there).
3. The library and every test program build; every `#print axioms` report names only `propext`,
   `Classical.choice` and `Quot.sound`.
4. The test programs run, in parallel. Those that compare with the deployed Nightfall contracts
   need the two paths and are skipped, and reported as skipped, without them. With solc in
   `.toolchain/solc`: solc's reading of the texts, its use of memory (`tools/spillcheck`), and the
   check to run before a deployment (`tools/release.py`) on pairs that it must refuse or pass.

Exit code 0 only if nothing failed. Nothing is written except the fingerprints when asked.
"""
import argparse, concurrent.futures as cf, hashlib, os, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake/build/bin"
PRINTS = ROOT / "tools/statements.sha256"
# Ported or generated files, written before the line limit: the Rust port, the prime certificate.
PORTED = ("Midfall/Reference/", "Midfall/Spec/Assumptions/", "Midfall/Spec/Externals.lean")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = ["Midfall", "midfall-conformance", "midfall-text-test", "midfall-qvm-deployed",
           "midfall-nightfall", "midfall-corpus", "midfall-pcs-corpus",
           "midfall-steps-corpus", "midfall-accumulator-corpus", "midfall-shell-corpus",
           "midfall-schedule", "midfall-stage", "midfall-printed-text",
           "midfall-deployed-key", "midfall-accumulator-proofs", "midfall-points",
           "midfall-generate", "midfall-direct", "midfall-function-runs", "midfall-stages"]
# Files that Lean cannot check for us: what the theorems say. The Reference verifier and the model
# of Yul are trusted too; they are large, so their directories are fingerprinted as wholes.
# From `Ir` those that a definition in the statements uses; `tools/TrustedClosure.lean` checks that
# the list is complete.
TRUSTED = ["Midfall/Statements.lean", "Midfall/Spec", "Midfall/Reference", "Midfall/Ir/Sem.lean",
           "Midfall/Ir/World.lean", "Midfall/Ir/Layout.lean", "Midfall/Ir/Expr.lean",
           "Midfall/Ir/Code.lean", "vendor/yul-semantics"]


def lean(sub):
    return sorted(p for p in (ROOT / sub).rglob("*.lean") if ".lake" not in p.parts) if (ROOT / sub).is_dir() else [ROOT / sub]


def strip_comments(s):
    """The text without comments and strings, line breaks kept."""
    out, i, depth = [], 0, 0
    while i < len(s):
        two = s[i:i + 2]
        if two == "/-": depth += 1; i += 2; continue
        if depth and two == "-/": depth -= 1; i += 2; continue
        if depth: out.append("\n" if s[i] == "\n" else ""); i += 1; continue
        if two == "--":
            while i < len(s) and s[i] != "\n": i += 1
            continue
        if s[i] == '"':
            i += 1
            while i < len(s) and s[i] != '"':
                if s[i] == "\n": out.append("\n")
                i += 2 if s[i] == "\\" else 1
            i += 1; continue
        out.append(s[i]); i += 1
    return "".join(out)


def text_checks():
    bad = []
    for f in lean("Midfall"):
        name, raw = str(f.relative_to(ROOT)), f.read_text()
        for n, l in enumerate(strip_comments(raw).splitlines(), 1):
            m = re.search(r"\b(sorry|admit|native_decide|sorryAx)\b|^\s*axiom\b", l)
            if m: bad.append(f"{name}:{n}: {m.group(0).strip()}")
        for n, l in enumerate(raw.splitlines(), 1):
            if len(l) > 100 and "http" not in l and not name.startswith(PORTED): bad.append(f"{name}:{n}: {len(l)} characters")
        if "/-!" not in raw and not re.match(r"\s*--", raw): bad.append(f"{name}: no module docstring")
        imports = re.findall(r"^import (\S+)", raw, re.M)
        if re.match(r"Midfall/(Gen|Ir|Reference|Spec)/", name):
            bad += [f"{name}: imports {i}" for i in imports if i.startswith("Midfall.Proofs")]
        if name.startswith("Midfall/Reference/"):
            bad += [f"{name}: imports {i}" for i in imports
                    if re.match(r"Midfall\.(Ir|Gen|Yul)|YulSemantics", i)]
    return bad


def fingerprints():
    out = {}
    for t in TRUSTED:
        h = hashlib.sha256()
        for f in lean(t):
            h.update(str(f.relative_to(ROOT)).encode() + b"\0" + f.read_bytes() + b"\0")
        out[t] = h.hexdigest()
    return out


def build():
    env = dict(os.environ)
    tc = next((ROOT / ".toolchain").glob("lean-*/bin"), None)
    if tc: env["PATH"] = f"{tc}:{env['PATH']}"
    p = subprocess.run(["lake", "build", *TARGETS], cwd=ROOT, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    bad = [] if p.returncode == 0 else [l for l in p.stdout.splitlines() if l.startswith("error")]
    if p.returncode and not bad: bad = [p.stdout[-800:]]
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", p.stdout)
    for thm, ax in reports:
        extra = {a.strip() for a in ax.split(",")} - STANDARD
        if extra: bad.append(f"{thm} uses {sorted(extra)}")
    if not reports: bad.append("no axiom report in the build log")
    return bad, len(reports)


def axiom_walk():
    """Every declaration of the library, not only the list in Proofs/Checks.lean."""
    env = dict(os.environ)
    tc = next((ROOT / ".toolchain").glob("lean-*/bin"), None)
    if tc: env["PATH"] = f"{tc}:{env['PATH']}"
    p = subprocess.run(["lake", "env", "lean", "tools/AxiomWalk.lean"], cwd=ROOT, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    missing = [str(f.relative_to(ROOT)) for f in lean("Midfall")
               if f.name != "Midfall.lean" and not imported(f)]
    return [f"{m}: not imported by the library" for m in missing] + \
        ([] if p.returncode == 0 else [p.stdout[-800:]]), p.stdout.strip()


def trusted_closure():
    """Every module with a definition that a statement depends on has a fingerprint."""
    env = dict(os.environ)
    tc = next((ROOT / ".toolchain").glob("lean-*/bin"), None)
    if tc: env["PATH"] = f"{tc}:{env['PATH']}"
    p = subprocess.run(["lake", "env", "lean", "tools/TrustedClosure.lean"], cwd=ROOT, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    m = re.search(r"^.*statements: (.*)$", p.stdout, re.M)
    if p.returncode or not m: return [p.stdout[-800:]], 0
    mods = m.group(1).split()
    covered = {str(f.relative_to(ROOT)) for t in TRUSTED for f in lean(t)}
    return [f"{n}: gives a statement its meaning, but has no fingerprint" for n in mods
            if n.replace(".", "/") + ".lean" not in covered], len(mods)


def imported(f):
    """Reachable from Midfall.lean through imports."""
    global REACHED
    if REACHED is None:
        REACHED, todo = set(), ["Midfall"]
        while todo:
            m = todo.pop()
            p = ROOT / (m.replace(".", "/") + ".lean")
            if m in REACHED or not p.exists(): continue
            REACHED.add(m)
            todo += re.findall(r"^import (\S+)", p.read_text(), re.M)
    return ".".join(f.relative_to(ROOT).with_suffix("").parts) in REACHED


REACHED = None


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--key"); a.add_argument("--verifier")
    a.add_argument("--accept-statements", action="store_true")
    a = a.parse_args()
    fail = False

    def report(name, bad, note=""):
        nonlocal fail
        fail |= bool(bad)
        print(f"{name}: {'FAIL' if bad else 'ok'}{note}")
        for b in bad[:40]: print("  " + b)

    report("text", text_checks())
    now = fingerprints()
    if a.accept_statements:
        PRINTS.write_text("".join(f"{h}  {t}\n" for t, h in now.items()))
    old = dict(reversed(l.split("  ")) for l in PRINTS.read_text().splitlines()) if PRINTS.exists() else {}
    report("trusted files", [f"{t} changed: needs the user's approval" for t in now if old.get(t) != now[t]])
    bad, n = build()
    report("build and axioms", bad, f" ({n} theorems reported)")
    if not bad:
        lost_axioms, walk = axiom_walk()
        report("axioms of every declaration", lost_axioms, f" ({walk})")
        open_mods, n = trusted_closure()
        report("trusted files, complete", open_mods, f" ({n} modules behind the statements)")
    pin = ROOT / "corpus/pin-outputs"
    rel = lambda ps: [str(p.relative_to(ROOT)) for p in sorted(ps)]
    ver = rel(pin.glob("*/Halo2Verifier.sol"))
    # with an external quotient the identities are in the evaluator's contract
    ids = [p.replace("Verifier.sol", "QuotientEvaluator.sol") if "--external-quotient" in p else p
           for p in ver if "--trace" not in p]
    # the two outputs with a lost name (finding 2 of docs/quotient-compiler-inventory.md)
    lost = rel(pin.glob("defects/limb-product-*-shared/Halo2Verifier.sol"))
    kept = rel(pin.glob("defects/limb-product-*-control/Halo2Verifier.sol"))
    runs = {"conformance poseidon": ["midfall-conformance", "corpus/conformance/poseidon"],
            "conformance poseidon-testsrs": ["midfall-conformance", "corpus/conformance/poseidon-testsrs"],
            "corpus": ["midfall-corpus", "corpus/pin-outputs"],
            "corpus, plan": ["midfall-corpus", "--plan", "corpus/pin-outputs"],
            "corpus, last stage": ["midfall-corpus", "--stage", "corpus/pin-outputs"],
            "corpus, quotient program": ["midfall-corpus", "--quotient", "corpus/pin-outputs"],
            "corpus, interpreter": ["midfall-corpus", "--interpreter", "corpus/pin-outputs"],
            "corpus, certificate": ["midfall-corpus", "--certificate", "corpus/pin-outputs"],
            "corpus, quotient block": ["midfall-corpus", "--identities", "corpus/pin-outputs"],
            "corpus, refused and raised": ["midfall-corpus", "--build", "corpus/pin-outputs"],
            "corpus, supported": ["midfall-corpus", "--supported", "corpus/pin-outputs"],
            "corpus, quotient values": ["midfall-corpus", "--quotient-values", "corpus/pin-outputs"],
            "corpus, read schedule": ["midfall-schedule", "corpus/pin-outputs",
                                      "corpus/conformance/poseidon", "corpus/conformance/poseidon-testsrs"],
            "corpus, multi-open": ["midfall-pcs-corpus", *ver],
            "corpus, identities": ["midfall-steps-corpus", *ids, *kept, "--reject", *lost],
            "corpus, accumulator": ["midfall-accumulator-corpus", *ver],
            "corpus, points": ["midfall-points", *sorted(str(d) for d in [
                *pin.iterdir(), ROOT / ".toolchain/nightfall-key"] if (d / "vk.json").exists())],
            "corpus, shell": ["midfall-shell-corpus", "corpus/pin-outputs"],
            "printed text": ["midfall-printed-text", "corpus/pin-outputs",
                             *([a.key, a.verifier] if a.key and a.verifier else [])]}
    # the statements of the algebra's groups, evaluated on the recorded circuits (docs/STAGES.md §6)
    bundle = "corpus/conformance/poseidon-testsrs"
    runs |= {"stages, entry, accumulator, Lagrange, garbage": ["midfall-stages", "early", "corpus/pin-outputs"],
             "stages, transcript code": ["midfall-stages", "transcript-words", "corpus/pin-outputs", bundle],
             "stages, transcript": ["midfall-stages", "transcript", "corpus/pin-outputs", bundle],
             "stages, quotient and linearization": ["midfall-stages", "quotient", "corpus/pin-outputs", bundle],
             "stages, opening against the Reference": ["midfall-stages", "opening", "corpus/pin-outputs"],
             "stages, opening code": ["midfall-stages", "opening-code", "corpus/pin-outputs"],
             "stages, opening on a real proof": ["midfall-stages", "opening-trace",
                                                 "corpus/pin-outputs/poseidon", bundle]}
    # the direct quotient: program and contracts against Rust's branch, in parts that run side by side
    circuits = sorted(d.name for d in (ROOT / "corpus/direct-outputs").iterdir() if d.is_dir())
    for i in range(3):
        runs[f"direct quotient, part {i + 1} of 3"] = [
            "midfall-direct", "corpus/direct-outputs", "corpus/pin-outputs", *circuits[i::3]]
    # proofs with an accumulator: the port of Rust's verifier and the contract against Rust's verdicts
    # single functions of the port against Rust's own, on random inputs; then results of Rust with planted errors
    runs["functions, against Rust"] = ["midfall-function-runs", "corpus/function-runs/runs.txt"]
    runs["functions, planted errors"] = ["midfall-function-runs", "--wrong", "corpus/function-runs/wrong.txt"]
    runs["pairing, known answers"] = ["midfall-accumulator-proofs", "--pairing"]
    # and proofs without one; each call runs on both contracts, with the interpreter and with the direct quotient
    refused = ("fixed-tail", "ethereum-signature")
    for kind in ("accumulator", "plain"):
        for f in sorted((ROOT / f"corpus/{kind}-proofs").glob("*.json")):
            runs[f"{kind} proofs, {f.stem}"] = ["midfall-accumulator-proofs",
                *(["--refused"] if f.stem.endswith(refused) else []), f"corpus/pin-outputs/{f.stem}", str(f)]
    # Nightfall's proofs are not in the repository; corpus/nightfall-key/README.md says how to get them
    for name, d in (("8", "nightfall-key"), ("64", "nightfall-key-b64")):
        own = ROOT / ".toolchain" / d
        if (own / "calls.json").exists():
            runs[f"nightfall's proofs, block size {name}"] = [
                "midfall-accumulator-proofs", str(own), str(own / "calls.json")]
        else: print(f"Nightfall's proofs, block size {name}: SKIPPED (no .toolchain/{d}/calls.json)")
    if a.key and a.verifier:
        runs |= {"nightfall": ["midfall-nightfall", a.key, a.verifier],
                 "nightfall, last stage": ["midfall-stage", a.key, a.verifier],
                 "deployed text": ["midfall-text-test", a.verifier],
                 "deployed interpreter": ["midfall-qvm-deployed", a.key, a.verifier]}
        # the key itself is not in the repository; corpus/nightfall-key/README.md says how to make it
        own = ROOT / ".toolchain/nightfall-key"
        if (own / "vk.json").exists():
            runs["nightfall, the generator on its key"] = ["midfall-deployed-key", str(own), a.key, a.verifier]
        else: print("the generator on Nightfall's key: SKIPPED (no .toolchain/nightfall-key)")
    else:
        print("deployed Nightfall contracts: SKIPPED (no --key, --verifier)")
    if not bad:
        cmds = {k: [str(BIN / c[0]), *c[1:]] for k, c in runs.items()}
        solc = sorted((ROOT / ".toolchain/solc").glob("solc-*"))
        if solc:
            cmds["printed text, solc's reading"] = [
                sys.executable, "-I", "tools/solctokens.py", str(solc[-1]), str(BIN / "midfall-printed-text"),
                *runs["printed text"][1:]]
            cmds["solc's memory"] = [
                sys.executable, "-I", "tools/spillcheck/selftest.py", str(solc[-1]), "corpus/pin-outputs",
                *([a.key, a.verifier] if a.key and a.verifier else [])]
            cmds["release check, known answers"] = [
                sys.executable, "-I", "tools/release_selftest.py", str(solc[-1]),
                *([a.key, a.verifier] if a.key and a.verifier else [])]
        else: print("solc: not in .toolchain/solc, its reading of the texts, its use of memory and the release check are SKIPPED")
        with cf.ThreadPoolExecutor(4) as ex:
            # the recorded proofs take longest, so they start first; the report keeps the order above
            jobs = {k: ex.submit(subprocess.run, cmds[k], cwd=ROOT, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                    for k in sorted(cmds, key=lambda k: "proofs, " not in k)}
        for k in cmds:
            r = jobs[k].result()
            report(k, [] if r.returncode == 0 else
                   [f"exit {r.returncode}"] + [l for l in r.stdout.splitlines() if "FAIL" in l or "differ" in l][:20])
    print("FAILED" if fail else "ALL OK")
    return 1 if fail else 0


if __name__ == "__main__":
    sys.exit(main())
