#!/usr/bin/env python3
"""Names in the module headers that the library does not declare.

    python3 tools/names.py

The review (`docs/design/22-assessment.tex`, "Documentation had drifted") found nine module headers
that named ten lemmas or modules that do not exist, and "nothing prevents the next drift". This is
the check that prevents it; `tools/gates.py` runs it with the other text checks, without a build.

1. Every module header (a `/-! ... -/` comment) lists what its file defines and proves under
   `## Main definitions` and `## Main statements`, one bullet each: `* `name`, `other`: what they
   are`. The check reads the names at the start of every such bullet: the backticked names before
   the first word that is not a separator (`,`, `and`, `or`, `/`, a remark in parentheses). The
   first word of a name with arguments (`flLoop n`) is the name; `.g2` after `KeyLens.header` is
   `KeyLens.g2`, `_evals` after `slotOffset_comms` is `slotOffset_evals`. Words that cannot be
   names (`#guard`, numbers, keywords) are not checked. A name is found if the file itself declares
   it, as its full name or as the last components of it (`Plan.of` for `Midfall.Gen.Plan.of`), or
   if it is a module of the library. A name declared in another file is found only when the bullet
   names that file (`* `gen_algebra` (`Proofs/Algebra/Main.lean`): ...`): a header that lists a
   declaration which has moved away is drift too.
2. Every backticked path of a Lean file in a docstring (`Midfall/Proofs/Main.lean`,
   `Proofs/Main.lean`, with or without a line number) must be the end of the path of a Lean file of
   this folder, of a package of the build, or of the prototypes removed after commit a268dc8e
   (`tools/prototype-files.txt`). A backticked module name of the library
   (`Midfall.Proofs.Main`) must be a module, a directory of modules, a namespace or a declaration.

The declarations are read from the source, without Lean: `def`, `theorem`, `lemma`, `abbrev`,
`instance`, `structure`, `class`, `inductive`, `opaque`, `axiom`, `alias`, simprocs and simp
attributes, with the namespaces around them; the namespaces; the fields and constructors of
structures and classes; the constructors of inductives; the helpers after `where` and `let rec`;
the tactics and notations that `syntax`, `macro`, `elab` and `notation` declare. Reading too much
only makes the check a little looser; reading too little would make it fail on a correct header,
so a failure is a name to look at.

A failure is a line `file:line: name not found`. `KNOWN` lists drift found when the check was
written, in files that were being changed elsewhere: it is reported, not failed, and an entry that
is no longer drift fails, so that it is removed. `ELSEWHERE` lists names of things outside this
repository that are named on purpose (history).
"""
import os, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
# Where declarations are read from: the library, the vendored model of Yul, the test programs and
# these tools. Only the headers of the library are checked.
SOURCES = ("Midfall", "vendor/yul-semantics", "test", "tools")
CHECKED = "Midfall"
SECTIONS = ("Main definitions", "Main statements")

LETTER = r"[^\W\d]"  # a Unicode letter or `_`
PART = rf"(?:{LETTER}[\w'!?₀-₉ₐ-ₜᵢ-ᵪ]*|«[^»]+»)"
IDENT = rf"{PART}(?:\.{PART})*"
KEYWORDS = {"fun", "let", "if", "then", "else", "match", "with", "by", "show", "have", "do", "at",
            "in", "from", "for", "return", "where", "true", "false", "def", "theorem", "simp",
            "rfl", "decide", "omega", "sorry", "Type", "Prop", "Sort", "none", "some"}

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|public|meta|scoped|local)\s+)*"
    r"(?:@\[[^\]]*\]\s*)*"
    r"(def|theorem|lemma|abbrev|instance|structure|class\s+inductive|class|inductive|opaque|axiom"
    r"|alias|irreducible_def|simproc_decl|simproc|dsimproc_decl|dsimproc|register_simp_attr"
    r"|register_label_attr)\b(.*)")
SYNTAX = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:scoped|local)\s+)*"
    r"(?:syntax|macro|elab|notation|infixl|infixr|infix|prefix|postfix)\b(.*)$", re.M)


TOKEN = re.compile(r"/-|--|\"|'(?:\\.|[^\\'\n])'")
NEST = re.compile(r"/-|-/")
STRING_END = re.compile(r'(?:\\.|[^"\\])*"', re.S)


def strip(s):
    """The text without comments and strings, line breaks kept (as `gates.strip_comments`, which
    reads one character at a time; this one is faster and also passes over a character `'"'`)."""
    out, i = [], 0
    while True:
        m = TOKEN.search(s, i)
        if not m:
            out.append(s[i:])
            return "".join(out)
        out.append(s[i:m.start()])
        t = m.group(0)
        if t == "/-":
            j, depth = m.end(), 1
            while depth:
                k = NEST.search(s, j)
                if not k: j = len(s); break
                depth += 1 if k.group(0) == "/-" else -1
                j = k.end()
            out.append("\n" * s.count("\n", m.start(), j))
        elif t == "--":
            j = s.find("\n", m.end())
            j = len(s) if j < 0 else j
        elif t == '"':
            k = STRING_END.match(s, m.end())
            j = k.end() if k else len(s)
            out.append('""' + "\n" * s.count("\n", m.end(), j))
        else:
            out.append("' '")
            j = m.end()
        i = j


def unquote(n):
    """A name without the guillemets that quote its parts."""
    return n.replace("«", "").replace("»", "")


def block_after(lines, i):
    """The lines that belong to the command on line `i`: those after it up to the next line that
    starts at column 0."""
    j = i + 1
    while j < len(lines) and (not lines[j].strip() or lines[j][0].isspace()):
        j += 1
    return lines[i + 1:j]


def leaders(block):
    """The first word of each line of `block` at its least indentation."""
    body = [l for l in block if l.strip()]
    if not body: return []
    ind = min(len(l) - len(l.lstrip()) for l in body)
    return [l.strip() for l in body if len(l) - len(l.lstrip()) == ind]


def declarations(path):
    """The full names that the Lean file `path` declares (see the module's docstring)."""
    raw = path.read_text()
    lines = strip(raw).splitlines()
    names, scopes = set(), []  # scopes: ("ns", [parts]) | ("sec", name) | ("mutual", "")

    def ns():
        return [p for kind, x in scopes if kind == "ns" for p in x]

    def add(n, base=None):
        n = unquote(n)
        if n.startswith("_root_."): names.add(n[7:]); return n[7:]
        full = ".".join((base if base is not None else ns()) + [n])
        names.add(full)
        return full

    for i, line in enumerate(lines):
        if not line[:1].isspace():
            m = re.match(r"(?:(?:noncomputable|public|private)\s+)*namespace\s+(\S+)", line)
            if m:
                scopes.append(("ns", unquote(m.group(1)).split(".")))
                names.add(".".join(ns()))
                continue
            m = re.match(r"(?:(?:noncomputable|public|private)\s+)*section\b\s*(\S*)", line)
            if m: scopes.append(("sec", m.group(1))); continue
            if re.match(r"mutual\b", line): scopes.append(("mutual", "")); continue
            m = re.match(r"end\b\s*(\S*)", line)
            if m:
                target = m.group(1)
                while scopes:
                    kind, x = scopes.pop()
                    if not target or (kind == "ns" and ".".join(x) == target) or x == target: break
                continue
        m = DECL.match(line)
        if not m: continue
        kw, rest = m.group(1), m.group(2)
        if kw == "instance":
            rest = re.sub(r"^\s*\(priority\s*:=[^)]*\)", "", rest)
        n = re.match(rf"\s*({IDENT})", rest)
        if not n: continue
        full = add(n.group(1))
        block = block_after(lines, i)
        if kw in ("structure", "class"):
            add("mk", full.split("."))
            text = "\n".join([rest] + block)
            k = text.find(" where")
            fields = leaders(text[k + 6:].splitlines()[1:]) if k >= 0 else []
            for f in fields:
                c = re.match(rf"({PART})\s*::", f)
                if c: add(c.group(1), full.split(".")); continue
                if f.startswith(("deriving", "|", "(", "{", "[")): continue
                head = re.match(rf"((?:{PART}\s+)*{PART})\s*(?::|\(|\{{|\[|⦃|$)", f)
                if head:
                    for p in head.group(1).split(): add(p, full.split("."))
        elif kw == "inductive" or kw.startswith("class"):
            for c in re.findall(rf"(?:^|\s)\|\s*({PART})", "\n".join([rest] + block)):
                add(c, full.split("."))
        else:
            text = "\n".join([rest] + block)
            for c in re.findall(rf"\blet\s+rec\s+({PART})", text): add(c, full.split("."))
            k = re.search(r"(?:^|\s)where\s*$", text, re.M)
            if k and kw != "instance":
                for f in leaders(text[k.end():].splitlines()[1:]):
                    h = re.match(rf"(?:@\[[^\]]*\]\s*)*({PART})", f)
                    if h and h.group(1) not in ("termination_by", "decreasing_by", "deriving"):
                        add(h.group(1), full.split("."))
    for m in SYNTAX.finditer(raw):
        for word in re.findall(r'"\s*([^"\s]+)\s*"', m.group(1))[:1]: names.add(word)
        for word in re.findall(rf"\(name\s*:=\s*({IDENT})\)", m.group(1)): add(word)
    return names


def walk(top):
    """The files under `top`, without the build directories of Lake."""
    for d, subs, fs in os.walk(top):
        subs[:] = sorted(x for x in subs if x not in (".lake", ".git", ".toolchain"))
        for f in sorted(fs): yield pathlib.Path(d) / f


def tails(n):
    """The last components of a name, the whole name included."""
    parts = n.split(".")
    return {".".join(parts[i:]) for i in range(len(parts))}


def library():
    """For each file of `SOURCES`, the last components of the names it declares; the files that
    declare each such end of a name; and the module names of the library, with their directories,
    and every declared namespace and full name."""
    own, where, full = {}, {}, set()
    for top in SOURCES:
        for f in walk(ROOT / top):
            if f.suffix != ".lean": continue
            rel, decls = str(f.relative_to(ROOT)), declarations(f)
            full |= decls
            own[rel] = set().union(*map(tails, decls)) if decls else set()
            for t in own[rel]: where.setdefault(t, set()).add(rel)
    modules = set()
    for f in walk(ROOT / CHECKED):
        parts = f.relative_to(ROOT).with_suffix("").parts
        modules |= {".".join(parts[:i]) for i in range(1, len(parts) + 1)}
    return own, where, modules, modules | full


def named_in(rel, text):
    """Whether the text of a bullet names the file `rel`: by a backticked path that ends its path,
    or by its module name."""
    module = rel[:-len(".lean")].replace("/", ".")
    for w in re.findall(r"`([^`]+)`", text):
        w = w.split(":")[0]
        if w == module or (w.endswith(".lean") and ("/" + rel).endswith("/" + w.lstrip("./"))):
            return True
    return False


def prototype_files():
    """Every end of every path in `tools/prototype-files.txt`: the files of the prototype folders,
    which were removed from the tree after commit a268dc8e and are still named as history."""
    global _PROTO
    if _PROTO is None:
        lines = (ROOT / "tools/prototype-files.txt").read_text().splitlines()
        parts = [l.split("/") for l in lines if l and not l.startswith("#")]
        _PROTO = {"/".join(q[i:]) for q in parts for i in range(len(q))}
    return _PROTO


_PROTO = None


def find_file(p, files):
    """Whether the path `p` of a docstring names a file: of this folder (`p` is the end of its
    path; `files` has every end of every path), of the removed prototypes, or of a package of the build (`Init/...`,
    `Mathlib/...`, a path inside a package). None when it is not here and the packages are not
    there to be asked."""
    if p in files: return True
    if p in prototype_files(): return True
    # the Lean of `lean-toolchain`: `.toolchain` may hold several versions (PLAN §3, decision 138)
    v = (ROOT / "lean-toolchain").read_text().strip().rsplit(":v", 1)[-1]
    lean = next((ROOT / ".toolchain").glob(f"lean-{v}-*/src/lean"), None)
    pkgs = ROOT / ".lake/packages"
    if lean and (lean / p).exists(): return True
    if not pkgs.is_dir(): return None
    return any(pkgs.glob(f"*/{p}")) or any(pkgs.glob(f"*/*/{p}"))


def expand(token, previous):
    """A short form after another name: `.g2` after `KeyLens.header` is `KeyLens.g2`, `_evals`
    after `slotOffset_comms` is `slotOffset_evals`."""
    if token.startswith(".") and previous and "." in previous:
        return previous.rsplit(".", 1)[0] + token
    if token.startswith("_") and previous and "_" in previous:
        return previous.rsplit("_", 1)[0] + token
    return token


def comments(raw, starts=("/-!", "/--")):
    """The doc comments of `raw` that open with one of `starts`: (offset, text)."""
    out, i = [], 0
    opening = re.compile("|".join(re.escape(x) for x in starts))
    while True:
        m = opening.search(raw, i)
        if not m: return out
        j, depth = m.start() + 2, 1
        while depth:
            k = NEST.search(raw, j)
            if not k: j = len(raw); break
            depth += 1 if k.group(0) == "/-" else -1
            j = k.end()
        out.append((m.start(), raw[m.start():j]))
        i = j


def bullets(doc):
    """The bullets under `## Main definitions` and `## Main statements` of a module header: (the
    text with its continuation lines joined, [(offset in that text, line in the header)])."""
    lines, section, out = doc.splitlines(), None, []
    for k, l in enumerate(lines):
        if l.startswith("## "): section = l[3:].strip(); continue
        if l.startswith("# "): section = None; continue
        m = re.match(r"(\s*)[*-] (.*)", l)
        if section in SECTIONS and m:
            text, starts, ind = m.group(2), [(0, k)], len(m.group(1))
            for j in range(k + 1, len(lines)):
                c = lines[j]
                if not c.strip() or len(c) - len(c.lstrip()) <= ind or c.startswith("#"): break
                starts.append((len(text) + 1, j))
                text += " " + c.strip()
            out.append((text, starts))
    return out


SEPARATOR = re.compile(r"\s*(?:,\s*(?:(?:and|or)\s+)?|(?:and|or)\s+|/\s*)(?=\*{0,2}`)")


def leading_names(text):
    """The backticked words at the start of a bullet, with their offsets."""
    out, pos = [], 0
    while True:
        m = re.compile(r"\*{0,2}`([^`]+)`\*{0,2}").match(text, pos)
        if not m: return out
        out.append((m.group(1), m.start()))
        pos = m.end()
        m = re.compile(r"\s*\((?:[^()]|\([^()]*\))*\)").match(text, pos)
        if m: pos = m.end()
        m = SEPARATOR.match(text, pos)
        if not m: return out
        pos = m.end()


def drift():
    """The failures (`file:line: name not found`), the entries of `KNOWN` that were met, and the
    numbers of names, and of paths and module names, that were checked."""
    own, where, modules, declared = library()
    # every Lean file of this folder, by every end of its path
    files = set()
    for f in walk(ROOT):
        if f.suffix == ".lean":
            parts = f.relative_to(ROOT).parts
            files |= {"/".join(parts[i:]) for i in range(len(parts))}
    bad, met, names, paths = [], set(), 0, 0

    def fail(rel, line, word, message):
        if (rel, word) in ELSEWHERE: return
        if (rel, word) in KNOWN: met.add((rel, word)); return
        bad.append(f"{rel}:{line}: {word} {message}")

    for f in walk(ROOT / CHECKED):
        if f.suffix != ".lean": continue
        rel, raw = str(f.relative_to(ROOT)), f.read_text()
        for off, doc in comments(raw):
            first = raw.count("\n", 0, off) + 1
            for text, starts in (bullets(doc) if doc.startswith("/-!") else []):
                previous = None
                for word, at in leading_names(text):
                    line = first + max(j for o, j in starts if o <= at)
                    token = expand(word.split()[0].lstrip("@"), previous)
                    if not re.fullmatch(IDENT, token) or token in KEYWORDS: continue
                    names += 1
                    previous = token
                    t = unquote(token)
                    if t in own[rel] or t in modules: continue
                    elsewhere = sorted(where.get(t, ()))
                    if any(named_in(g, text) for g in elsewhere): continue
                    fail(rel, line, token, "not found" + (
                        f" in this file (declared in {', '.join(elsewhere[:3])}; name the file in"
                        " the bullet if that is meant)" if elsewhere else ""))
            for m in re.finditer(r"`([\w./-]+\.lean)(?::[\d,-]+)?`", doc):
                paths += 1
                p = m.group(1).lstrip("./")
                if find_file(p, files) is False:
                    fail(rel, first + doc.count("\n", 0, m.start()), p, "not found")
            for m in re.finditer(r"`(Midfall(?:\.[A-Z][\w']*)+)`", doc):
                paths += 1
                if m.group(1) not in declared:
                    fail(rel, first + doc.count("\n", 0, m.start()), m.group(1), "not found")
    bad += [f"{r}: {w} is in tools/names.py's KNOWN, but no longer drift: remove the entry"
            for r, w in sorted(KNOWN - met)]
    return bad, sorted(met), names, paths


# Drift found when the check was written, in files that other changes were editing at the time:
# (file, name). Remove an entry when its header is corrected.
KNOWN: set = set()  # empty: the drift found when the check was written is fixed

# Names of things that are not in this repository on purpose: files of the earlier project and
# modules that no longer exist, named as history. (file, name).
ELSEWHERE = {
    ("Midfall/Spec/Shell.lean", "formal/Midfall/Yul/ShellModel.lean"),
    ("Midfall/Spec/Shell.lean", "ShellModel.lean"),
    ("Midfall/Proofs/Yul/Word.lean", "Midfall/Yul/Word.lean"),
    ("Midfall/Proofs/Coverage/Blocks/Transcript.lean", "Midfall.Examples.ParamAdv"),
}


if __name__ == "__main__":
    bad, met, n, p = drift()
    print("\n".join(bad))
    print("\n".join(f"{r}: {w} (known, see KNOWN)" for r, w in met))
    print(f"{n} names, {p} paths and module names checked; {len(bad)} failures, {len(met)} known")
    sys.exit(1 if bad else 0)
