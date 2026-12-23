#!/usr/bin/env python3
"""The statements that no run executed: which of them may use solc's part of memory?

A run says nothing about a statement it did not execute. This file decides, from the text alone,
whether such a statement can touch a window of memory, and errs on one side only: a statement is
left out when every address it uses lies outside the window for all values of its variables.

How an address is bounded: `Bounds.span` gives an interval for an expression, by interval
arithmetic on 256-bit numbers. A name has an interval only if the object defines it once, by `let`,
and never assigns it; a parameter, a result of a function, a value read from memory or calldata can
be anything. So `add(0x5740, and(x, 0xffff))` is known to start at 0x5740 or later, and
`mload(q_pc)`, where `q_pc` is assigned in a loop, counts as `address not known`.

Whether such a statement can run at all with the key examined is the question of reach.py.

A call of a function of the object counts with all the accesses of its body, as another argument
may lead to another address there. An access of length 0, like that of `revert(0, 0)`, is none.
"""
TOP = (0, (1 << 256) - 1)

# builtin -> (kind, index of the address, index of the length or the length)
ACCESS = {"mload": [("reads", 0, None, 32)], "mstore": [("writes", 0, None, 32)],
          "mstore8": [("writes", 0, None, 1)],
          "mcopy": [("writes", 0, 2, 0), ("reads", 1, 2, 0)],
          "calldatacopy": [("writes", 0, 2, 0)], "codecopy": [("writes", 0, 2, 0)],
          "returndatacopy": [("writes", 0, 2, 0)], "extcodecopy": [("writes", 1, 3, 0)],
          "keccak256": [("reads", 0, 1, 0)], "return": [("reads", 0, 1, 0)],
          "revert": [("reads", 0, 1, 0)],
          "create": [("reads", 1, 2, 0)], "create2": [("reads", 1, 2, 0)],
          "call": [("reads", 3, 4, 0), ("writes", 5, 6, 0)],
          "callcode": [("reads", 3, 4, 0), ("writes", 5, 6, 0)],
          "staticcall": [("reads", 2, 3, 0), ("writes", 4, 5, 0)],
          "delegatecall": [("reads", 2, 3, 0), ("writes", 4, 5, 0)],
          **{f"log{i}": [("reads", 0, 1, 0)] for i in range(5)}}


def own(s):
    """The expressions a statement evaluates itself, without those of the blocks inside it."""
    k = s[0]
    if k in ("expr", "if", "switch"): return [s[1]]
    if k in ("let", "assign", "for"): return [s[2]] if s[2] else []
    return []


def inner(s):
    """The blocks inside a statement, each with the words that lead to it."""
    k = s[0]
    if k == "block": return [("", s)]
    if k == "if": return [("the `if`", s[2])]
    if k == "fun": return [(f"the function {s[1]}", s[4])]
    if k == "for": return [("the `for`", s[1]), ("the `for`", s[4]), ("the `for`", s[3])]
    if k == "switch":
        return [("`default`" if lit is None else f"`case {lit:#x}`", b) for lit, b in s[2]]
    return []


def walk(block, path=()):
    """Every statement of a block at any depth, with the statements around it, outermost first, as
    `(words, statement)`."""
    for s in block[1]:
        yield s, path
        for words, b in inner(s):
            yield from walk(b, path + (((words, s),) if words else ()))


def show(e):
    """An expression as text, for the report."""
    if e[0] == "call": return f"{e[1]}({', '.join(map(show, e[2]))})"
    return e[2] if e[0] == "lit" else e[1]


class Bounds:
    """Intervals for the expressions of one object, and the accesses of its statements to the
    window `[lo, hi)`."""

    def __init__(self, ast, lo, hi):
        self.lo, self.hi, self.funs, self.memo, self.busy = lo, hi, {}, {}, set()
        once, many = {}, set()
        for s, _ in walk(ast):
            if s[0] == "fun":
                self.funs[s[1]] = s
                many.update(s[2]); many.update(s[3])
            elif s[0] == "assign": many.update(s[1])
            elif s[0] == "let":
                many.update(n for n in s[1] if n in once or len(s[1]) > 1)
                for n in s[1]: once[n] = s[2]
        self.once = {n: e for n, e in once.items() if n not in many}

    def name(self, n):
        if n not in self.once or n in self.busy: return TOP
        if n not in self.memo:
            self.busy.add(n)
            self.memo[n] = (0, 0) if self.once[n] is None else self.span(self.once[n])
            self.busy.discard(n)
        return self.memo[n]

    def span(self, e):
        """An interval that holds the value of `e` on every run."""
        if e[0] == "lit": return TOP if e[2].startswith(('"', "hex")) else (e[1], e[1])
        if e[0] == "id": return self.name(e[1])
        f = e[1]
        if f in self.funs or f in ("datasize", "dataoffset", "loadimmutable"): return TOP
        if f in ("eq", "lt", "gt", "slt", "sgt", "iszero"): return (0, 1)
        if f == "byte": return (0, 255)
        a = [self.span(x) for x in e[2]]
        fits = lambda lo, hi: (lo, hi) if hi <= TOP[1] else TOP
        if f == "memoryguard": return a[0]
        if f == "add": return fits(a[0][0] + a[1][0], a[0][1] + a[1][1])
        if f == "mul": return fits(a[0][0] * a[1][0], a[0][1] * a[1][1])
        if f == "sub" and a[0][0] >= a[1][1]: return (a[0][0] - a[1][1], a[0][1] - a[1][0])
        if f == "and": return (0, min(a[0][1], a[1][1]))
        if f == "or": return (max(a[0][0], a[1][0]), (1 << max(a[0][1], a[1][1]).bit_length()) - 1)
        if f == "not": return (TOP[1] - a[0][1], TOP[1] - a[0][0])
        if f == "shl" and a[0][1] < 256: return fits(a[1][0] << a[0][0], a[1][1] << a[0][1])
        if f == "shr" and a[0][0] == a[0][1]:
            return (a[1][0] >> a[0][0], a[1][1] >> a[0][0]) if a[0][0] < 256 else (0, 0)
        if f in ("mod", "addmod", "mulmod"): return (0, max(a[-1][1] - 1, 0))
        return TOP

    def accesses(self, e, seen=()):
        """The accesses of an expression that may touch the window: (text, what is known)."""
        if e[0] != "call": return []
        out = [x for y in e[2] for x in self.accesses(y, seen)]
        if e[1] in self.funs:
            if e[1] not in seen:
                body = [a for s, _ in walk(self.funs[e[1]][4]) for x in own(s)
                        for a in self.accesses(x, (*seen, e[1]))]
                if body: out.append((show(e), f"calls {e[1]}, which has {len(body)} such accesses"))
            return out
        for kind, at, by, fixed in ACCESS.get(e[1], ()):
            a, n = self.span(e[2][at]), (fixed, fixed) if by is None else self.span(e[2][by])
            if n[1] == 0 or a[0] >= self.hi or a[1] + n[1] <= self.lo: continue
            known = a[0] == a[1] and n[0] == n[1]
            out.append((show(e), f"{kind} the window" if known else f"{kind} at an address not known"))
        return out

    def risky(self, ast, done):
        """The statements not in `done` that may touch the window: `(statement, accesses, place, path)`,
        where `place` names the branch that no run took and `path` is what is around the statement."""
        out = []
        for s, path in walk(ast):
            if s[0] in ("fun", "block", "break", "continue", "leave") or id(s) in done: continue
            acc = [a for e in own(s) for a in self.accesses(e)]
            if acc:
                # the last statement around it that was executed: its branch was never taken
                at = next(((w, p) for w, p in reversed(path) if id(p) in done or p[0] == "fun"), None)
                out.append((s, acc, f"inside {at[0]}" + (f" of line {at[1][-1]}" if at[1][0] != "fun"
                            else ", never called") if at else "after the last statement executed", path))
        return out
