#!/usr/bin/env python3
"""The checks a change to `formal/` must pass (PLAN phase 1, "Scaffold and gates").

    tools/gates.py [--key KEY.sol --verifier VERIFIER.sol] [--accept-statements] [--regenerate]

1. Text of `Midfall/`: no `sorry`, `admit`, `native_decide`, `axiom`; lines of at most 100
   characters (ported files excepted); every file has a module docstring; no generator, IR or Reference file imports a proof;
   the Reference imports no Yul; no region is named by a string (`RegionName.ex`) outside the
   examples. The names in the module headers exist (`tools/names.py`).
2. The trusted files (the statements and what they are made of) are the approved ones: their
   SHA-256 is in `tools/statements.sha256`. After an approved change, `--accept-statements` writes
   the new values. No file with a definition that a statement depends on is missing from the list
   (`tools/TrustedClosure.lean`; `Coverage` apart, see there). The definitions themselves: each
   constant that a statement depends on has the hash of its kernel type and value in
   `tools/trusted-definitions.txt`; the gate names those that changed, were added or were removed,
   so that a change of a trusted file is approved as a short list. `docs/TRUSTED-DEFINITIONS.md`,
   the list a reviewer reads, must be the one the tree gives. `--accept-statements` writes both.
3. The library and every test program build; every `#print axioms` report names only `propext`,
   `Classical.choice` and `Quot.sound`.
4. The test programs run, in parallel. Those that compare with the deployed Nightfall contracts
   need the two paths and are skipped, and reported as skipped, without them. With solc in
   `.toolchain/solc`: solc's reading of the texts, its use of memory (`tools/spillcheck`), and the
   check to run before a deployment (`tools/release.py`) on pairs that it must refuse or pass.

   No declaration joins those that no statement's proof, example or test program uses
   (`tools/Reach.lean`, against `tools/unused.txt`; `--write-unused` writes the list).
5. The extraction (`extraction/`, docs/EXTRACTION-PLAN.md stage 7), when the Aeneas library is in
   `.toolchain`, and reported as skipped without it: its Lean package builds, and the theorems of
   `extraction/lean/Checks.lean` name only the axioms they may (decision 131). With `--regenerate`
   it also applies the patches to a copy of the pin, runs Charon and Aeneas (about four minutes) and
   compares their output with the files in `extraction/lean`.

Exit code 0 only if nothing failed. Nothing is written except the fingerprints when asked.

    tools/gates.py --definitions          only part 2, after building `Midfall.Statements`
    tools/gates.py --write-definitions    the same, and write the two files of the definitions (not
                                          the file fingerprints): for a first list, or after the
                                          gate printed that nothing changed but the list's lines
"""
import argparse, concurrent.futures as cf, hashlib, os, pathlib, re, subprocess, sys, time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import names  # noqa: E402  (tools/names.py)

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake/build/bin"
PRINTS = ROOT / "tools/statements.sha256"
DEFS = ROOT / "tools/trusted-definitions.txt"
DEFS_DOC = ROOT / "docs/TRUSTED-DEFINITIONS.md"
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


def with_lean(env):
    """Put first on the PATH the Lean of `lean-toolchain`, if `.toolchain` has it (a folder
    `lean-<version>-<platform>`). A worktree may hold several versions, so the version is read, not
    guessed from the first folder found."""
    v = (ROOT / "lean-toolchain").read_text().strip().rsplit(":v", 1)[-1]
    tc = next((ROOT / ".toolchain").glob(f"lean-{v}-*/bin"), None)
    if tc: env["PATH"] = f"{tc}:{env['PATH']}"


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
            # The region names of the examples (`RegionName.ex`) stay in the examples: generator
            # and proof code name a region by its constructor, never by a string.
            if not name.startswith(("Midfall/Examples/", "Midfall/Ir/Layout.lean")) and \
                    re.search(r"\bRegionName\.ex\b|(?<![\w.'])\.ex\b", l):
                bad.append(f"{name}:{n}: a region named by a string (RegionName.ex)")
        for n, l in enumerate(raw.splitlines(), 1):
            if len(l) > 100 and "http" not in l and not name.startswith(PORTED): bad.append(f"{name}:{n}: {len(l)} characters")
        if "/-!" not in raw and not re.match(r"\s*--", raw): bad.append(f"{name}: no module docstring")
        imports = re.findall(r"^import (\S+)", raw, re.M)
        if re.match(r"Midfall/(Gen|Ir|Reference|Spec)/", name):
            bad += [f"{name}: imports {i}" for i in imports if i.startswith("Midfall.Proofs")]
        if name.startswith("Midfall/Reference/"):
            bad += [f"{name}: imports {i}" for i in imports
                    if re.match(r"Midfall\.(Ir|Gen|Yul)|YulSemantics", i)]
    global NAMES
    drift, known, names_n, paths_n = names.drift()
    NAMES = f" ({names_n} names of the headers, {paths_n} paths and module names checked; " \
            f"{len(known)} known drift)"
    return bad + drift


NAMES = ""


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
    with_lean(env)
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
    with_lean(env)
    p = subprocess.run(["lake", "env", "lean", "tools/AxiomWalk.lean"], cwd=ROOT, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    missing = [str(f.relative_to(ROOT)) for f in lean("Midfall")
               if f.name != "Midfall.lean" and not imported(f)]
    return [f"{m}: not imported by the library" for m in missing] + \
        ([] if p.returncode == 0 else [p.stdout[-800:]]), p.stdout.strip()


UNUSED = ROOT / "tools/unused.txt"


def reach(write=False):
    """`tools/Reach.lean`: the declarations that no statement's proof, no example, no test program,
    no theorem printed by `Midfall/Proofs/Checks.lean` and no syntax that proofs use (a tactic, a
    simp set, a simproc) reaches, and that no proof names in its text (part `none`). They must be
    those of `tools/unused.txt`, the list of what was unused when the gate was written: a
    declaration that joins them fails (remove it, or list it with a reason), and so does an entry
    that is used again or gone (remove the entry). The failures, and the sizes of the parts.

    *Named in a proof's text* (part `named`): some end of the declaration's name (`look_nil` of
    `Midfall.Ir.look_nil`) is a word of the code, comments left out, of a file of `Midfall/`
    outside the declaration itself. This is how a `simp` list, a tactic or `#guard` uses a lemma
    that its proof term does not keep: `simp` applies a lemma proved by `rfl` without naming it. An
    end of one component must have at least six letters or an underscore, so that `mk` or `refl`
    alone does not count. The part can be a little too large (a word of another namespace with
    the same end), so `none` can be a little too small."""
    import tempfile
    words = set()
    ident = re.compile(r"[^\W\d][\w'!?₀-₉]*(?:\.[^\W\d][\w'!?₀-₉]*)*")
    for f in [*(ROOT / "test").rglob("*.lean"), *(ROOT / "tools").glob("*.lean")]:
        if f.name != "Reach.lean" and ".lake" not in f.parts:
            for w in ident.findall(f.read_text(errors="ignore")):
                # `b.out.verifierLines` names `verifierLines` by dot notation: keep every end too
                parts = w.split(".")
                words |= {".".join(parts[i:]) for i in range(len(parts))}
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as t:
        t.write("\n".join(sorted(words)))
    printed = re.findall(r"^#print axioms (\S+)", (ROOT / "Midfall/Proofs/Checks.lean").read_text(), re.M)
    opens = re.findall(r"^open (.*)$", (ROOT / "Midfall/Proofs/Checks.lean").read_text(), re.M)
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as c:
        # a printed name is short after an `open`: try it under each opened namespace too
        spaces = [""] + [n + "." for o in opens for n in o.split()]
        c.write("\n".join(sorted({sp + n for n in printed for sp in spaces})))
    env = lean_env() | {"REACH_WORDS": t.name, "REACH_CHECKED": c.name}
    p = subprocess.run(["lake", "env", "lean", "tools/Reach.lean"], cwd=ROOT, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    os.unlink(t.name); os.unlink(c.name)
    rows = [l.split("\t") for l in p.stdout.splitlines()]
    last = next((r for r in rows if r[0] == "parts"), None)
    if p.returncode != 0 or last is None: return [p.stdout[-800:]], ""
    seen = text_words()
    def named(r):
        _, m, n, first, end = r
        own = m.replace(".", "/") + ".lean"
        parts = n.split(".")
        ends = [".".join(parts[i:]) for i in range(len(parts))]
        ends = [e for e in ends if "." in e or "_" in e or len(e) >= 6]
        return any(f != own or not int(first) <= line <= int(end)
                   for e in ends for f, line in seen.get(e, ()))
    unnamed = [r for r in rows if r[0] == "none" and not named(r)]
    none = {r[2]: (r[1], r[3]) for r in unnamed}
    sizes = dict(x.split(" ") for x in last[1:-1])
    sizes["named"] = str(int(sizes["none"]) - len(unnamed)); sizes["none"] = str(len(unnamed))
    if write:
        UNUSED.write_text(
            "# The declarations that no statement's proof, no example and no test program used when\n"
            "# the gate was written (tools/Reach.lean; PLAN §3, decision 121): module, name. The gate\n"
            "# fails when one is added to them, and when an entry is used again or removed.\n" +
            "".join(f"{m}\t{n}\n" for n, (m, _) in sorted(none.items(), key=lambda x: (x[1][0], x[0]))))
    listed = {l.split("\t")[1] for l in UNUSED.read_text().splitlines()
              if l and not l.startswith("#")} if UNUSED.exists() else set()
    def where(n):
        m, line = none[n]
        return f"{m.replace('.', '/')}.lean:{line}"
    bad = [f"{where(n)}: {n} is used by no proof, example or test: remove it" for n in sorted(none.keys() - listed)]
    bad += [f"{n}: in tools/unused.txt but used, or gone: remove the entry" for n in sorted(listed - none.keys())]
    order = ["proof", "example", "test", "check", "syntax", "named", "none"]
    return bad, " (" + ", ".join(f"{k} {sizes[k]}" for k in order) + ")"


def text_words():
    """The words of the code of `Midfall/**/*.lean`, comments left out, with every end of a dotted
    word: word -> list of (file, line)."""
    ident = re.compile(r"[^\W\d][\w'!?₀-₉]*(?:\.[^\W\d][\w'!?₀-₉]*)*")
    out = {}
    for f in (ROOT / "Midfall").rglob("*.lean"):
        rel = str(f.relative_to(ROOT))
        depth = 0
        for no, line in enumerate(f.read_text(errors="ignore").splitlines(), 1):
            code, i = "", 0
            while i < len(line):
                if depth > 0:
                    if line.startswith("-/", i): depth -= 1; i += 2
                    elif line.startswith("/-", i): depth += 1; i += 2
                    else: i += 1
                elif line.startswith("/-", i): depth += 1; i += 2
                elif line.startswith("--", i): break
                elif line[i] == '"':
                    j = i + 1
                    while j < len(line) and line[j] != '"': j += 2 if line[j] == "\\" else 1
                    code += " "; i = j + 1
                else: code += line[i]; i += 1
            for w in ident.findall(code):
                parts = w.split(".")
                for k in range(len(parts)):
                    out.setdefault(".".join(parts[k:]), []).append((rel, no))
    return out


def lean_env():
    """The environment with the toolchain of `.toolchain` first, if there is one."""
    env = dict(os.environ)
    with_lean(env)
    return env


def run_closure():
    """The output of `tools/TrustedClosure.lean`, which reads the built `Midfall.Statements`."""
    return subprocess.run(["lake", "env", "lean", "tools/TrustedClosure.lean"], cwd=ROOT,
                          env=lean_env(), text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)


def build_statements():
    """Build `Midfall.Statements` and what it imports, for `--definitions`; the errors."""
    p = subprocess.run(["lake", "build", "Midfall.Statements"], cwd=ROOT, env=lean_env(), text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode == 0: return []
    return [l for l in p.stdout.splitlines() if "error" in l] or [p.stdout[-800:]]


def trusted_closure(p=None):
    """Every module with a definition that a statement depends on has a fingerprint."""
    p = p or run_closure()
    m = re.search(r"^.*statements: (.*)$", p.stdout, re.M)
    if p.returncode or not m: return [p.stdout[-800:]], 0
    mods = m.group(1).split()
    covered = {str(f.relative_to(ROOT)) for t in TRUSTED for f in lean(t)}
    return [f"{n}: gives a statement its meaning, but has no fingerprint" for n in mods
            if n.replace(".", "/") + ".lean" not in covered], len(mods)


def source_of(module):
    """The file of a module of the library or of the vendored model of Yul."""
    path = module.replace(".", "/") + ".lean"
    return "vendor/yul-semantics/" + path if module.startswith("YulSemantics") else path


def definitions(p):
    """The constants of the project that the statements depend on, from the `C` lines of
    `tools/TrustedClosure.lean` (see there), as dictionaries; and the numbers of the other packages'
    constants they mention, from the `X` lines: {(part, package): number}."""
    defs, outside = [], {}
    for line in p.stdout.splitlines():
        f = line.split("\t")
        if f[0] == "C" and len(f) == 10:
            defs.append(dict(part=f[1], module=f[2], name=f[3], kind=f[4], hash=f[5],
                             first=int(f[6]), last=int(f[7]), own=f[8] == "true", owner=f[9],
                             file=source_of(f[2])))
        elif f[0] == "X" and len(f) == 4:
            outside[(f[1], f[2])] = int(f[3])
    return defs, outside


def definitions_text(defs):
    """The text of `tools/trusted-definitions.txt`: a hash, a module and a name on each line."""
    rows = sorted((d["module"], d["name"], d["hash"]) for d in defs if d["part"] == "main")
    return ("# Generated by tools/gates.py from tools/TrustedClosure.lean (--accept-statements,\n"
            "# --write-definitions). For each constant that the statements depend on, the hash of\n"
            "# its kernel type and value, its module and its name. The list of them for a reader:\n"
            "# docs/TRUSTED-DEFINITIONS.md.\n"
            + "".join(f"{h}  {m}  {n}\n" for m, n, h in rows))


def definitions_changes(defs):
    """The constants whose hash differs from `tools/trusted-definitions.txt`, and those added and
    removed, one line each, after a line with the numbers; nothing if there is no difference."""
    if not DEFS.exists():
        return [f"{DEFS.relative_to(ROOT)} is missing (tools/gates.py --write-definitions)"]
    old = {}
    for line in DEFS.read_text().splitlines():
        if line and not line.startswith("#"):
            h, m, n = line.split("  ", 2)
            old[(m, n)] = h
    now = {(d["module"], d["name"]): d for d in defs if d["part"] == "main"}

    def at(d):
        inside = "" if d["owner"] == d["name"] else f"in {d['owner']}, "
        return f"{d['kind']} {d['name']} ({inside}{d['file']}:{d['first']})"

    changed = [f"changed: {at(d)}" for k, d in sorted(now.items())
               if k in old and old[k] != d["hash"]]
    added = [f"added: {at(d)}" for k, d in sorted(now.items()) if k not in old]
    removed = [f"removed: {n} ({m})" for m, n in sorted(old) if (m, n) not in now]
    if not changed + added + removed: return []
    return [f"{len(changed)} changed, {len(added)} added, {len(removed)} removed: needs the user's "
            "approval"] + changed + added + removed


def listed(defs):
    """The declarations a reader reads: those with a range in the source that no other one of the
    list contains. Constructors, fields and recursors are read with their type, a helper after
    `where`, a derived instance or a constant that Lean made with the declaration around it. A
    constant that Lean made stands for the declaration it belongs to (its `owner`), when that
    declaration is not reached itself."""
    rows = sorted((d for d in defs if d["kind"] not in ("constructor", "field", "recursor")),
                  key=lambda d: (d["module"], d["first"], -d["last"], not d["own"], len(d["name"])))
    out = []
    for d in rows:
        if not any(k["module"] == d["module"] and k["first"] <= d["first"] <= d["last"] <= k["last"]
                   for k in out):
            out.append(d)
    return out


def lines_of(defs, code=False):
    """The number of source lines of `defs`, each line counted once; with `code`, only those with
    code on them (not blank, not only a comment)."""
    seen = {(d["file"], n) for d in defs for n in range(d["first"], d["last"] + 1)}
    if not code: return len(seen)
    text = {f: names.strip((ROOT / f).read_text()).splitlines() for f in {f for f, _ in seen}}
    return sum(1 for f, n in seen if n <= len(text[f]) and text[f][n - 1].strip())


DOC_HEAD = """# The trusted definitions

*Generated by `tools/gates.py` from `tools/TrustedClosure.lean`; do not edit. `python3
tools/gates.py --write-definitions` writes it again, and `--accept-statements` does too. The gate
fails when it is not the list that the tree gives.*

The ten statements of `Midfall/Statements.lean` say what they say through the definitions they use.
Lean checks the proofs; that the definitions mean what the documents say, only a reader can check.
This is what such a reader has to read: every definition of the library and of the vendored model
of Yul that the statements depend on. Lean computes the list from the statements. It follows types
and the values of definitions: structures with their fields, inductives with their constructors,
instances. A theorem that a definition mentions is in it with its statement, not its proof.

A row is a declaration with its docstring: its full name, its lines, where it starts. A declaration
inside another one (a constructor, a field, a helper after `where`, a derived instance, a `match`
that Lean made) has no row of its own. Lines count each source line once.

The trusted files are fingerprinted as wholes (`tools/statements.sha256`). Every constant behind the
rows, those that Lean made included, also has a hash of its kernel type and value in
`tools/trusted-definitions.txt`. When a trusted file changes, `tools/gates.py` names the constants
whose hash changed, and those added and removed, so that the change is approved as a short list.

## Totals

| | modules | declarations | constants | lines | of them code |
|---|---:|---:|---:|---:|---:|
{totals}

Constants are all that Lean has for the rows: constructors, fields, recursors and what it made. The
lines of code are those that are not blank and not only a comment. The trusted files have
{files} lines in all. The statements also mention {others} constants of other packages, which are
not listed ({packages}).

## `Coverage`

`Statements.Coverage` also depends on the generator's planner, through `Supported`, and
`tools/TrustedClosure.lean` walks it apart. What it reaches beyond the list below is in these
modules, which are not fingerprinted: an error in them can make the class of supported keys larger
or smaller than the documents say, but cannot make a wrong contract.

{coverage}

## The definitions, by module
"""


def definitions_doc(defs, outside):
    """The text of `docs/TRUSTED-DEFINITIONS.md`: `DOC_HEAD`, then a table for each module."""
    main = [d for d in defs if d["part"] == "main"]
    rows = listed(main)
    totals = []
    for label, pick in (("`Midfall`", lambda m: m.startswith("Midfall")),
                        ("`YulSemantics` (vendored)", lambda m: m.startswith("YulSemantics")),
                        ("all", lambda m: True)):
        ds, rs = [d for d in main if pick(d["module"])], [d for d in rows if pick(d["module"])]
        totals.append(f"| {label} | {len({d['module'] for d in ds})} | {len(rs)} | {len(ds)} | "
                      f"{lines_of(ds):,} | {lines_of(ds, code=True):,} |")
    others = sorted(((k, n) for (part, k), n in outside.items() if part == "main"),
                    key=lambda x: (-x[1], x[0]))
    coverage = sorted({d["module"] for d in defs if d["part"] == "coverage"}
                      - {d["module"] for d in main})
    files = sum(len(f.read_text().splitlines()) for t in TRUSTED for f in lean(t))
    out = [DOC_HEAD.format(totals="\n".join(totals), others=f"{sum(n for _, n in others):,}",
                           files=f"{files:,}",
                           packages=", ".join(f"{k} {n}" for k, n in others),
                           coverage="\n".join(f"* `{m}`" for m in coverage))]
    for m in sorted({d["module"] for d in rows}):
        rs = sorted((d for d in rows if d["module"] == m), key=lambda d: d["first"])
        f = rs[0]["file"]
        ds = [d for d in main if d["module"] == m]
        out += [f"### `{m}`", "",
                f"[`{f}`](../{f}): {len(rs)} declarations, {lines_of(ds):,} lines, "
                f"{lines_of(ds, code=True):,} of them code.", "",
                "| name | lines | where |", "|---|---:|---|"]
        out += [f"| `{d['owner']}` | {d['last'] - d['first'] + 1} | "
                f"[{f}:{d['first']}](../{f}#L{d['first']}) |" for d in rs]
        out.append("")
    return "\n".join(out)


def definitions_check(report, changed_files, write):
    """Part 2 after a build: the closure is complete, the definitions are the recorded ones, the
    list is current. `write`: first write the two files of the definitions."""
    start = time.time()
    p = run_closure()
    seconds = time.time() - start
    open_mods, n = trusted_closure(p)
    report("trusted files, complete", open_mods, f" ({n} modules behind the statements)")
    if p.returncode: return
    defs, outside = definitions(p)
    main = [d for d in defs if d["part"] == "main"]
    if write:
        DEFS.write_text(definitions_text(defs))
        DEFS_DOC.write_text(definitions_doc(defs, outside))
    changes = definitions_changes(defs)
    note = "" if changes or not changed_files else "; the trusted files changed, no definition did"
    report("trusted definitions", changes,
           f" ({len(main)} constants, {len(listed(main))} declarations, {lines_of(main):,} lines, "
           f"{seconds:.0f} s{note})")
    current = DEFS_DOC.exists() and DEFS_DOC.read_text() == definitions_doc(defs, outside)
    report("trusted definitions, the list", [] if current else [
        f"{DEFS_DOC.relative_to(ROOT)} is not the list of the tree: tools/gates.py "
        "--write-definitions writes it (after the definitions are approved)"])
EXTRACTION = ROOT / "extraction"
# The functions that Aeneas leaves as declarations with no body and that the theorems reaching the query
# lookup name without calling: the `Debug::fmt` of the dictionaries of `Result::unwrap` and of the column
# kinds (decisions 131 and 133). The tuple's `PartialEq::eq`, once among them, is now a model.
UNTRANSLATED = {"Str.Insts.CoreFmtDebug.fmt",
                "plonk.circuit.Advice.Insts.CoreFmtDebug.fmt", "plonk.circuit.Any.Insts.CoreFmtDebug.fmt",
                "plonk.circuit.Fixed.Insts.CoreFmtDebug.fmt", "plonk.circuit.Instance.Insts.CoreFmtDebug.fmt"}
MAY_NAME = {f"Midfall.Extraction.{t}": STANDARD | UNTRANSLATED for t in
            ("expressions_same", "get_any_query_index_same", "queryIndexAs", "expressions_same_of_queries")}


def extraction(regenerate):
    """Stage 7 of docs/EXTRACTION-PLAN.md. None when the Aeneas library that the package requires is
    not in `.toolchain` (its folder is read from the package's lakefile)."""
    pkg = EXTRACTION / "lean"
    m = re.search(r'^path = ".*\.toolchain/(aeneas-[^/"]+)/', (pkg / "lakefile.toml").read_text(), re.M)
    if not m or not (ROOT / ".toolchain" / m.group(1) / "backends/lean").is_dir(): return None
    env = dict(os.environ)
    with_lean(env)
    run = lambda *c, cwd=pkg: subprocess.run(list(c), cwd=cwd, env=env, text=True,
                                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    p = run("lake", "build")
    if p.returncode:
        return [l for l in p.stdout.splitlines() if l.startswith("error")] or [p.stdout[-800:]], ""
    p = run("lake", "env", "lean", "Checks.lean")
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", p.stdout)
    bad = [] if p.returncode == 0 else [p.stdout[-800:]]
    for thm, ax in reports:
        extra = {a.strip() for a in ax.split(",")} - MAY_NAME.get(thm, STANDARD)
        if extra: bad.append(f"{thm} uses {sorted(extra)}")
    if not reports: bad.append("no axiom report from extraction/lean/Checks.lean")
    note = f" ({len(reports)} theorems reported)"
    if regenerate and not bad:
        import tempfile
        with tempfile.TemporaryDirectory() as work:
            for c in (["zsh", str(EXTRACTION / "apply.sh"), work], ["zsh", str(EXTRACTION / "extract.sh"), work]):
                q = run(*c, cwd=EXTRACTION)
                if q.returncode: return bad + [f"{pathlib.Path(c[1]).name}: " + q.stdout[-800:]], note
            out = pathlib.Path(work) / "lean"
            pairs = [("Types.lean", "Extracted/Types.lean"), ("Funs.lean", "Extracted/Funs.lean"),
                     ("FunsExternal_Template.lean", "templates/FunsExternal_Template.lean"),
                     ("TypesExternal_Template.lean", "templates/TypesExternal_Template.lean")]
            for new, kept in pairs:
                f = next(out.rglob(new), None)
                if f is None or f.read_bytes() != (pkg / kept).read_bytes():
                    bad.append(f"{kept}: not what Charon and Aeneas give now (extraction/install.sh)")
        note += ", regenerated"
    return bad, note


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
    a.add_argument("--definitions", action="store_true",
                   help="only the trusted files and definitions, after building Midfall.Statements")
    a.add_argument("--write-definitions", action="store_true",
                   help="as --definitions, and first write tools/trusted-definitions.txt and "
                        "docs/TRUSTED-DEFINITIONS.md (not the file fingerprints)")
    a.add_argument("--write-unused", action="store_true",
                   help="write tools/unused.txt, the declarations that nothing uses, from the tree")
    a.add_argument("--regenerate", action="store_true")
    a = a.parse_args()
    fail = False

    def report(name, bad, note=""):
        nonlocal fail
        fail |= bool(bad)
        print(f"{name}: {'FAIL' if bad else 'ok'}{note}")
        for b in bad[:40]: print("  " + b)

    only = a.definitions or a.write_definitions
    if not only: report("text", text_checks(), NAMES)
    now = fingerprints()
    if a.accept_statements:
        PRINTS.write_text("".join(f"{h}  {t}\n" for t, h in now.items()))
    old = dict(reversed(l.split("  ")) for l in PRINTS.read_text().splitlines()) if PRINTS.exists() else {}
    changed_files = [t for t in now if old.get(t) != now[t]]
    report("trusted files", [f"{t} changed: needs the user's approval" for t in changed_files])
    if only:
        bad = build_statements()
        report("build of Midfall.Statements", bad)
        if not bad:
            definitions_check(report, changed_files, a.write_definitions or a.accept_statements)
        print("FAILED" if fail else "ALL OK")
        return 1 if fail else 0
    bad, n = build()
    report("build and axioms", bad, f" ({n} theorems reported)")
    if not bad:
        lost_axioms, walk = axiom_walk()
        report("axioms of every declaration", lost_axioms, f" ({walk})")
        unused, parts = reach(a.write_unused)
        report("declarations that something uses", unused, parts)
        definitions_check(report, changed_files, a.accept_statements)
        ext = extraction(a.regenerate)
        if ext is None: print("extraction: SKIPPED (no Aeneas library in .toolchain)")
        else: report("extraction", *ext)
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
            # the generated keys (PLAN §3, decision 127): their recorded facts, and the class
            # against the generator; their calls take hours and are run by hand
            "generated keys, facts": ["midfall-corpus", "corpus/generated/keys"],
            "generated keys, supported": ["midfall-corpus", "--supported", "corpus/generated/keys"],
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
