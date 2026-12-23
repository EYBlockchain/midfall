"""solctokens.py <solc> <midfall-printed-text> <pin-outputs> [<key .sol> <verifier .sol>]

Does solc read the printed contracts as `Midfall/Spec/Text.lean` does? The claim that file asks a
reviewer to believe: when the reader accepts a text, solc sees in it the same tokens, or refuses it.
This is a test of the claim, with solc's own syntax tree (`--ast-compact-json`).

1. `midfall-printed-text --tokens` writes every text the reader accepts, with the tokens it read:
   the recorded outputs, the deployed pair, and changed copies of the pair.
2. solc parses each text. The assembly blocks of its tree are written as tokens; a name that solc
   resolves to a constant (`externalReferences`) becomes the constant's value. Every block is
   compared, the probe in the verifier's constructor too.
3. The two lists must be equal. A text that solc refuses is counted.

4. Controls: with one token of the first text changed, and with one token of the first probe
   changed, the comparison must find it.

Exit code 0: all equal. 1: a difference. Files go to a temporary folder and are removed.
"""
import concurrent.futures as cf, json, pathlib, subprocess, sys, tempfile


def constants(node, out):
    """The constants of a contract: declaration id to value, from solc's tree."""
    if isinstance(node, dict):
        if node.get("nodeType") == "VariableDeclaration" and node.get("constant"):
            v = node.get("value") or {}
            if v.get("nodeType") == "Literal" and v.get("kind") == "number":
                out[node["id"]] = int(v["value"], 0)
        for x in node.values(): constants(x, out)
    elif isinstance(node, list):
        for x in node: constants(x, out)
    return out


def assemblies(node, out):
    """The inline assembly blocks, in the order of the text."""
    if isinstance(node, dict):
        if node.get("nodeType") == "InlineAssembly": out.append(node)
        for x in node.values(): assemblies(x, out)
    elif isinstance(node, list):
        for x in node: assemblies(x, out)
    return out


def tokens(asm, consts):
    """An assembly block's statements as tokens, in the form of `tokensOf`."""
    refs = {r["src"]: r for r in asm.get("externalReferences", [])}

    def sep(ls):
        r = []
        for i, l in enumerate(ls): r += (["p ,"] if i else []) + l
        return r

    def expr(e):
        t = e["nodeType"]
        if t == "YulLiteral":
            if e["kind"] == "number": return [f"n {int(e['value'], 0)}"]
            if e["kind"] == "bool": return [f"n {int(e['value'] == 'true')}"]
            return [f"? literal of kind {e['kind']}"]
        if t == "YulIdentifier":
            r = refs.get(e["src"])
            if r is None: return ["i " + e["name"]]
            if r["declaration"] in consts: return [f"n {consts[r['declaration']]}"]
            return ["i " + e["name"]]
        if t == "YulFunctionCall":
            return ["i " + e["functionName"]["name"], "p ("] + sep([expr(a) for a in e["arguments"]]) + ["p )"]
        return ["? " + t]

    name = lambda x: ["i " + x["name"]]
    block = lambda b: ["p {"] + [t for s in b["statements"] for t in stmt(s)] + ["p }"]

    def stmt(s):
        t = s["nodeType"]
        if t == "YulBlock": return block(s)
        if t == "YulExpressionStatement": return expr(s["expression"])
        if t == "YulAssignment": return sep([name(v) for v in s["variableNames"]]) + ["p :"] + expr(s["value"])
        if t == "YulVariableDeclaration":
            r = ["i let"] + sep([name(v) for v in s["variables"]])
            return r + ["p :"] + expr(s["value"]) if s.get("value") else r
        if t == "YulIf": return ["i if"] + expr(s["condition"]) + block(s["body"])
        if t == "YulForLoop":
            return ["i for"] + block(s["pre"]) + expr(s["condition"]) + block(s["post"]) + block(s["body"])
        if t == "YulSwitch":
            r = ["i switch"] + expr(s["expression"])
            for c in s["cases"]:
                r += (["i default"] if c["value"] == "default" else ["i case"] + expr(c["value"])) + block(c["body"])
            return r
        if t == "YulFunctionDefinition":
            outs = s.get("returnVariables") or []
            return (["i function", "i " + s["name"], "p ("] + sep([name(v) for v in s.get("parameters") or []])
                    + ["p )"] + (["p >"] + sep([name(v) for v in outs]) if outs else []) + block(s["body"]))
        return {"YulLeave": ["i leave"], "YulBreak": ["i break"], "YulContinue": ["i continue"]}.get(t, ["? " + t])

    return [t for s in asm["AST"]["statements"] for t in stmt(s)]


def compare(solc, sol):
    """The verdict on one text: "equal", "refused" or the first difference."""
    r = subprocess.run([solc, "--ast-compact-json", str(sol)], capture_output=True, text=True)
    at = r.stdout.find("\n{")
    if r.returncode or at < 0: return "refused", r.stderr.strip().splitlines()[:1]
    tree = json.loads(r.stdout[at:])
    consts = constants(tree, {})
    asm = [tokens(a, consts) for a in assemblies(tree, [])]
    want = [b.split("\n") if b else [] for b in sol.with_suffix(".tok").read_text().split("\n--\n")]
    # a verifier has three blocks, the first is the constructor's probe; a key contract has one
    got = asm
    if len(got) not in (1, 3): return "DIFFERS", f"solc has {len(got)} blocks, expected 1 or 3"
    if got == want: return "equal", sum(map(len, got))
    for g, w in zip(got, want):
        i = next((i for i in range(max(len(g), len(w))) if g[i:i + 1] != w[i:i + 1]), None)
        if i is not None: return "DIFFERS", f"token {i}: solc {g[i:i + 6]}, reader {w[i:i + 6]}"
    return "DIFFERS", f"solc has {len(got)} blocks, the reader {len(want)}"


def changed(tok, first):
    """Raise by one the first or the last number of a token file, in place; its old text."""
    old = tok.read_text()
    ls = old.split("\n")
    at = [i for i, l in enumerate(ls) if l.startswith("n ")]
    i = at[0] if first else at[-1]
    tok.write_text("\n".join(ls[:i] + ["n " + str(int(ls[i][2:]) + 1)] + ls[i + 1:]))
    return old


def main():
    if len(sys.argv) not in (4, 6): print(__doc__); return 2
    solc, exe, *rest = sys.argv[1:]
    with tempfile.TemporaryDirectory() as d:
        r = subprocess.run([exe, "--tokens", d, *rest], capture_output=True, text=True)
        print(r.stdout.strip() or r.stderr.strip())
        sols = sorted(pathlib.Path(d).glob("*.sol"), key=lambda p: int(p.stem))
        with cf.ThreadPoolExecutor(3) as ex: res = list(ex.map(lambda p: (p.stem, *compare(solc, p)), sols))
        blocks = {p.stem: p.with_suffix(".tok").read_text().split("\n--\n") for p in sols}
        controls = {}
        if sols: controls["a number changed"] = (sols[0], False)
        # the first number of a verifier's token file is in the probe
        probed = next((p for p in sols if len(blocks[p.stem]) == 3), None)
        if probed: controls["a number of the probe changed"] = (probed, True)
        for name, (sol, first) in controls.items():
            old = changed(sol.with_suffix(".tok"), first)
            controls[name] = compare(solc, sol)[0] == "DIFFERS"
            sol.with_suffix(".tok").write_text(old)
    n = {v: sum(x[1] == v for x in res) for v in ("equal", "refused", "DIFFERS")}
    toks = sum(x[2] for x in res if x[1] == "equal")
    probes = [b[0].count("\n") + 1 for s, b in blocks.items() if len(b) == 3 and (s, "equal") in {x[:2] for x in res}]
    for name, v, why in res:
        if v != "equal": print(f"  text {name}: {v}: {why}")
    print(f"{n['equal']} texts equal ({toks} tokens), {n['refused']} refused by solc, {n['DIFFERS']} differ")
    print(f"of them {len(probes)} verifiers, with the probe of the constructor ({sum(probes)} of the tokens)")
    for name, found in controls.items(): print(f"control, {name}: " + ("found" if found else "NOT FOUND: FAIL"))
    ok = r.returncode == 0 and n["DIFFERS"] == 0 and probes and len(controls) == 2 and all(controls.values())
    print("OK" if ok else "FAIL")
    return 0 if ok else 1


sys.exit(main())
