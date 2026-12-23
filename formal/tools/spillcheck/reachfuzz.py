#!/usr/bin/env python3
"""Random programs for reach.py: what the interpreter of yulrun.py executes must be reached.

usage: reachfuzz.py [PROGRAMS] [SEED]

Each program has a few variables, two functions, loops, jumps, stores at fixed, bounded and open
addresses, calldata, hashes and the key's code. It runs on 12 random calldata; a statement that is
executed and that reach.py takes for unreachable is an error of one of the two files. The addresses
overlap and the numbers are small on purpose, so that decisions often depend on what was stored.

This tests that the answer "cannot run" is right. That it is given often enough to be of use is seen
on the verifiers. selftest.py runs 500 programs.
"""
import os, random, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # works under `python3 -I`
import reach, unrun, yulrun  # noqa: E402

VARS = ["a", "b", "c", "d"]
CALLS_PER_PROGRAM = 12
MOST_STEPS = 20_000  # a run that goes on longer is cut, as by the end of the gas


class Programs:
    """Random program texts. `fn`: may call the functions; `loop`, `fun`: inside one."""

    def __init__(self, seed):
        self.r = random.Random(seed)

    def expr(self, d, fn):
        r, x = self.r, self.r.random()
        if d == 0 or x < .3: return r.choice(VARS + [str(r.randrange(4)), "0x20", "calldataload(0)"])
        if x < .42: return f"calldataload({r.randrange(3) * 32})"
        if x < .55: return f"mload({self.address(fn)})"
        if x < .62 and fn: return f"f{r.randrange(2)}({self.expr(d - 1, fn)}, {self.expr(d - 1, fn)})"
        o = r.choice(["add", "sub", "mul", "and", "or", "eq", "lt", "gt", "shr", "shl", "byte", "mod", "iszero", "hash"])
        if o == "iszero": return f"iszero({self.expr(d - 1, fn)})"
        if o == "hash": return f"and(keccak256({r.randrange(3) * 16}, 32), 1)"
        return f"{o}({self.expr(d - 1, fn)}, {self.expr(d - 1, fn)})"

    def address(self, fn):
        x = self.r.random()
        if x < .6: return str(self.r.randrange(5) * 16)
        return f"and({self.expr(1, fn)}, 0x7f)" if x < .9 else f"and({self.r.choice(VARS)}, 0xff)"

    def stmt(self, d, fn, loop, fun):
        r, x = self.r, self.r.random()
        if x < .35: return f"{r.choice(VARS)} := {self.expr(2, fn)}"
        if x < .5: return r.choice([
            f"mstore({self.address(fn)}, {self.expr(1, fn)})",
            f"mcopy({self.address(fn)}, {self.address(fn)}, {r.choice(['16', '32', 'and(a, 31)'])})",
            f"calldatacopy({self.address(fn)}, 0, {r.choice(['8', '32'])})",
            'extcodecopy(loadimmutable("1"), 0x20, 1, 32)'])
        if x < .55 and loop: return r.choice(["break", "continue"])
        if x < .58 and fun: return "leave"
        if x < .6: return "revert(0, 0)"
        if d == 0: return f"pop({self.expr(1, fn)})"
        inner = lambda in_loop=loop: "{ " + self.block(d - 1, fn, in_loop, fun) + " }"
        if x < .78: return f"if {self.expr(2, fn)} {inner()}"
        if x < .88: return (f"switch {self.expr(2, fn)} case 0 {inner()} case 1 {inner()}"
                            + (f" default {inner()}" if r.random() < .5 else ""))
        v = f"i{r.randrange(10 ** 9)}"
        end = r.choice([str(r.randrange(1, 5)), f"and({self.expr(1, fn)}, 3)"])
        # sometimes a statement more in the first block, which may be a decision on the call
        # (not `leave`, `break` or `continue` there: the tool gives up on those, as it should)
        first = "" if r.random() < .7 else " " + self.stmt(min(d - 1, 1), fn, False, False)
        return f"for {{ let {v} := 0{first} }} lt({v}, {end}) {{ {v} := add({v}, 1) }} {inner(True)}"

    def block(self, d, fn, loop, fun):
        return " ".join(self.stmt(d, fn, loop, fun) for _ in range(self.r.randrange(1, 4)))

    def program(self):
        funs = " ".join(f"function f{i}(a, b) -> c {{ let d := {i} {self.block(2, False, False, True)} }}" for i in range(2))
        return ("{ let a := 1 let b := 2 let c := 0 let d := 3 "
                + " ".join(self.stmt(3, True, False, False) for _ in range(6)) + f" {funs} }}")

    def calldata(self):
        word = lambda: self.r.choice([0, 0, 1, 2, 3, 16, 32, self.r.randrange(1 << 256)])
        return b"".join(word().to_bytes(32, "big") for _ in range(3))


class Cut(yulrun.Machine):
    """The interpreter, stopped after `MOST_STEPS` statements."""
    left = MOST_STEPS

    def run(self, s, env):
        self.left -= 1
        if self.left < 0: raise yulrun.Halt("cut", b"", 0)
        super().run(s, env)


def fuzz(programs, seed):
    """`(ok, line)`: whether every executed statement was reached, and what was run."""
    p, away = Programs(seed), 0
    for _ in range(programs):
        text = p.program()
        ast, key = yulrun.P(yulrun.tokenize(text)).block(), bytes(p.r.randrange(3) for _ in range(40))
        r = reach.Reach(ast, key).run()
        away += sum(s[0] not in ("fun", "block", "break", "continue", "leave") and id(s) not in r.reached
                    for s, _ in unrun.walk(ast))
        for _ in range(CALLS_PER_PROGRAM):
            m = Cut(p.calldata(), 0xc0ffee, key, 0x80, False, set())
            try: m.run_block(ast, [])
            except yulrun.Halt: pass
            if m.done - r.reached:
                return False, f"FAIL: reach.py misses a statement of {text} on calldata {m.cd.hex()}"
    return True, (f"ok: {programs} random programs, {programs * CALLS_PER_PROGRAM} runs: every executed "
                  f"statement is reached; {away} statements are not")


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    ok, line = fuzz(*(int(x) for x in (sys.argv[1:] + ["3000", "0"][len(sys.argv) - 1:])[:2]))
    print(line)
    sys.exit(0 if ok else 1)
