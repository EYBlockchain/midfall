#!/usr/bin/env python3
"""Statement freeze for the security skeleton.

Records, for every Lean file under formal/security/MidfallSecurity, the text of every top-level
item except the proof bodies of `theorem`, `lemma` and `example`: definitions, structures,
`variable` lines and theorem statements are frozen; proofs are free. Comments and whitespace are
ignored, so docstrings can be improved without tripping the check.

    python3 formal/security/tools/freeze.py record   # write the baseline
    python3 formal/security/tools/freeze.py check    # compare with the baseline; exit 1 on change

The check also fails (outside the exempt meta file Audit/Tool.lean) on a forbidden token anywhere in code (comments excluded): axiom,
native_decide, implemented_by, extern, unsafe, opaque, sorryAx, Lean.ofReduceBool, debug.skipKernelTC.

Added items are reported but allowed. Changed and removed items fail the check: a changed
statement needs the owner's approval (docs/security/statement-changes.md), after which the
baseline is recorded again.
"""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent  # formal/security
SRC = ROOT / "MidfallSecurity"
BASE = ROOT / "tools" / "freeze-baseline.json"

# Meta code that inspects declarations names these tokens without using them.
FORBIDDEN_EXEMPT = {"MidfallSecurity/Audit/Tool.lean"}

FORBIDDEN = ["axiom", "native_decide", "implemented_by", "extern", "unsafe", "opaque",
             "sorryAx", "Lean.ofReduceBool", "debug.skipKernelTC"]

MODS = r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
DECL = re.compile(r"^" + MODS + r"(theorem|lemma|example|def|abbrev|structure|inductive|class|"
                  r"instance|axiom|opaque)\b")
BOUNDARY = re.compile(r"^(" + MODS + r"(theorem|lemma|example|def|abbrev|structure|inductive|"
                      r"class|instance|axiom|opaque)\b|namespace\b|end\b|section\b|variable\b|"
                      r"open\b|include\b|omit\b|set_option\b|attribute\b|#|universe\b|import\b|"
                      r"local\b|scoped\b|notation\b|infix|macro\b|syntax\b|deriving\b|mutual\b)")


def strip_comments(text: str) -> str:
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


LET_BIND = re.compile(r"\b(let|have|show|from)\s+[^\s:=]+(\s*:[^:=]*)?\s*$")


def statement_end(chunk: str) -> int:
    """Index of the `:=` that ends a theorem's statement: the first one at bracket depth 0 that
    is not the binding of a `let` (or `have`) inside the statement. -1 if there is none."""
    depth, i, n = 0, 0, len(chunk)
    while i < n:
        c = chunk[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif chunk.startswith(":=", i) and depth == 0:
            if not LET_BIND.search(chunk[:i]):
                return i
        i += 1
    return -1


def items(path: pathlib.Path):
    code = strip_comments(path.read_text())
    lines = code.split("\n")
    starts = [k for k, l in enumerate(lines) if BOUNDARY.match(l)]
    starts.append(len(lines))
    result, counts = {}, {}
    for a, b in zip(starts, starts[1:]):
        chunk = "\n".join(lines[a:b])
        m = DECL.match(lines[a])
        if m and m.group(1) in ("theorem", "lemma", "example"):
            cut = statement_end(chunk)
            chunk = chunk if cut < 0 else chunk[:cut]
        norm = " ".join(chunk.split())
        if not norm or norm.startswith(("import", "open", "set_option", "#")):
            continue
        key = norm.split(" :")[0].split(" (")[0].split(" {")[0].split(" [")[0][:120]
        counts[key] = counts.get(key, 0) + 1
        if counts[key] > 1:
            key = f"{key} #{counts[key]}"
        result[key] = norm
    return code, result


def snapshot():
    snap, bad = {}, []
    for f in sorted(SRC.rglob("*.lean")):
        rel = str(f.relative_to(ROOT))
        code, its = items(f)
        snap[rel] = its
        for tok in ([] if rel in FORBIDDEN_EXEMPT else FORBIDDEN):
            for k, l in enumerate(code.split("\n"), 1):
                if re.search(r"(?<![\w.])" + re.escape(tok) + r"(?![\w])", l):
                    bad.append(f"{rel}:{k}: forbidden `{tok}`")
    return snap, bad


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else "check"
    snap, bad = snapshot()
    if cmd == "record":
        BASE.write_text(json.dumps(snap, indent=1, ensure_ascii=False, sort_keys=True))
        print(f"recorded {sum(len(v) for v in snap.values())} items in {len(snap)} files")
        for b in bad:
            print(b)
        return 1 if bad else 0
    base = json.loads(BASE.read_text())
    changed, removed, added = [], [], []
    for f in sorted(set(base) | set(snap)):
        old, new = base.get(f, {}), snap.get(f, {})
        for k in old:
            if k not in new:
                removed.append(f"{f}: {k}")
            elif old[k] != new[k]:
                a, b = old[k], new[k]
                i = next((j for j in range(min(len(a), len(b))) if a[j] != b[j]), min(len(a), len(b)))
                lo = max(0, i - 80)
                changed.append(f"{f}: {k}\n    was: …{a[lo:i + 120]}\n    now: …{b[lo:i + 120]}")
        added += [f"{f}: {k}" for k in new if k not in old]
    for title, xs in (("CHANGED", changed), ("REMOVED", removed), ("ADDED (allowed)", added),
                      ("FORBIDDEN", bad)):
        if xs:
            print(f"== {title} ({len(xs)})")
            print("\n".join(xs))
    ok = not (changed or removed or bad)
    print("freeze: OK" if ok else "freeze: FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
