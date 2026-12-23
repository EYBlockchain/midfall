#!/usr/bin/env python3
"""Which statements can run at all, when the verifier is linked to this key?

The runs of spillcheck.py say what happens on some calls. This file says what can happen on any call:
it runs the runtime code once more, with everything that depends on the call *unknown*. A statement
that this run does not reach cannot run in any call of this verifier with this key contract.

**The values.** A value is a number, which it then has at this point in every call, or unknown (None).
Unknown are: calldata and its size, the caller, the value sent, gas, block and transaction values,
storage, the success flag of every call, the bytes it returns and their number. Known are constants,
the size and the hash of the key contract and the bytes copied from it. Its address is neither: `KEY`
stands for "the address of the key contract, whatever it is", which only `extcodecopy`, `extcodesize`
and `extcodehash` understand, so the result does not depend on where the key was deployed. An
operation on known numbers gives a number, any other gives unknown. Each byte of memory is known or
unknown in the same way.

**The decisions.** An `if`, `switch` or loop condition with a known value goes one way. With an unknown
value both ways are followed, each from its own copy of the variables and the memory, and the results
are joined: what differs between them becomes unknown. This is where a value that only *implicitly*
depends on the call, by being assigned on one side of such a decision, loses its number. A side that
always stops the call (`revert`, `return`, ...) contributes nothing to what follows. A loop whose end
is not known is repeated until its join no longer changes.

**The addresses.** A store at an unknown address makes unknown every byte that it can reach. How far
that is, `unrun.Bounds` reads from the text; without a bound it is the whole memory.

**Why it is enough** (the argument, not a machine-checked proof). By induction along any call: as long
as the call has not stopped, the statement it is at has been reached here with a state in which every
known variable and byte has the value that it has in the call. Each rule above keeps this: a known
decision goes the way of the call, an unknown one goes both ways, and a join only forgets. Running out
of gas only stops the call earlier.

What this rests on: the key contract at the linked address has the code that was examined (the
constructor and each call check its hash); this reading of Yul is right. The first is the hypothesis
`Linked` of the theorems. As a test of the second, spillcheck.py checks that every statement that its
runs executed was reached here.

If the code uses something that this file does not know, `Undecided` is raised, and spillcheck.py then
takes every statement for reachable.
"""
import unrun
import yulrun

KEY = type("Key", (), {"__repr__": lambda self: "KEY"})()  # the address of the key contract
ADDRESS = (1 << 160) - 1
PURE = {"add", "sub", "mul", "mod", "div", "exp", "xor", "sgt", "slt", "addmod", "mulmod", "and", "or",
        "not", "shl", "shr", "byte", "eq", "lt", "gt", "iszero"}  # computed by yulrun.Machine
# No effect on memory, and a result that is not computed here: it depends on the call, or need not be known.
UNKNOWN = {"calldataload", "calldatasize", "callvalue", "caller", "origin", "gas", "gasprice", "address",
           "balance", "selfbalance", "returndatasize", "sload", "tload", "msize", "blockhash", "coinbase",
           "timestamp", "number", "prevrandao", "gaslimit", "chainid", "basefee", "blobhash", "blobbasefee",
           "sdiv", "smod", "sar", "signextend", "codesize", "datasize", "dataoffset"}
SILENT = {"pop", "sstore", "tstore", "log0", "log1", "log2", "log3", "log4"}
STOPS = {"revert", "return", "stop", "invalid", "selfdestruct"}
# calls: the index of the output's address; its length is the next argument
CALLS = {"call": 5, "callcode": 5, "staticcall": 4, "delegatecall": 4}
COPIES = {"calldatacopy": 0, "returndatacopy": 0, "codecopy": 0}
MOST_MEMORY = 1 << 24  # an address above it costs more gas than a block has; here: Undecided
MOST_STEPS = 5_000_000


class Undecided(Exception):
    """This file cannot tell which statements are reached."""


class Stopped(Exception):
    """The expression always stops the call."""


class State:
    """The variables (a list of scopes, innermost last) and the memory at one point. `known[i]` is 1 if
    byte `i` is known; an unknown byte is stored as 0, so that equal states compare equal. `rest`: the
    same for all bytes past the end of `mem`, which are 0 in a fresh memory."""

    def __init__(self, env, mem, known, rest=1):
        self.env, self.mem, self.known, self.rest = env, mem, known, rest

    def copy(self):
        return State([dict(s) for s in self.env], bytearray(self.mem), bytearray(self.known), self.rest)

    def __eq__(self, o):
        return (self.env, self.mem, self.known, self.rest) == (o.env, o.mem, o.known, o.rest)

    def grow(self, end):
        if end > MOST_MEMORY: raise Undecided(f"a memory access up to {end:#x}")
        n = end - len(self.mem)
        if n > 0:
            self.mem.extend(bytes(n))
            self.known.extend(bytes([self.rest]) * n)

    def read(self, a, n):
        """The `n` bytes at `a`, or None if one of them is unknown."""
        self.grow(a + n)
        return None if 0 in self.known[a:a + n] else bytes(self.mem[a:a + n])

    def write(self, a, data, known=None):
        """Known bytes, or bytes with their marks."""
        n = len(data)
        self.grow(a + n)
        self.mem[a:a + n] = data
        self.known[a:a + n] = b"\1" * n if known is None else known

    def forget(self, lo, hi):
        """The bytes from `lo` to `hi` become unknown; past `MOST_MEMORY`, all from `lo`."""
        if hi > MOST_MEMORY:
            self.grow(min(lo, len(self.mem)))
            hi, self.rest = len(self.mem), 0
        self.grow(hi)
        if hi > lo:
            self.mem[lo:hi] = bytes(hi - lo)
            self.known[lo:hi] = bytes(hi - lo)

    def join(self, o):
        """Forget what differs from `o`, a state at the same point; the result is this state."""
        if len(self.env) != len(o.env): raise Undecided("two ways meet at different depths")
        for s, t in zip(self.env, o.env):
            if s.keys() != t.keys(): raise Undecided("two ways meet with different variables")
            for n in s:
                if s[n] is not t[n] and s[n] != t[n]: s[n] = None
        end = max(len(self.mem), len(o.mem))
        self.grow(end); o.grow(end)
        self.rest &= o.rest
        if (self.mem, self.known) != (o.mem, o.known):
            for c in range(0, end, 256):
                d = slice(c, c + 256)
                if self.mem[d] == o.mem[d] and self.known[d] == o.known[d]: continue
                for i in range(c, min(c + 256, end)):
                    if not o.known[i] or self.mem[i] != o.mem[i]: self.known[i] = self.mem[i] = 0
        return self


def add(out, kind, st):
    """Record that a statement can end in the way `kind` in the state `st`."""
    if st is not None: out[kind] = out[kind].join(st) if kind in out else st


def calls(e):
    """Every call in an expression."""
    if e[0] == "call":
        yield e
        for x in e[2]: yield from calls(x)


class Reach:
    """The run. After it: `reached`, the statements reached (`id`); `open`, the decisions with an unknown
    value (line -> what was asked); `lost`, the stores at unknown addresses (line -> bytes forgotten).

    A statement returns the ways in which it can end, each with the state there: `next`, `break`,
    `continue`, `leave`. No way at all: it always stops the call."""

    def __init__(self, ast, key_code):
        self.ast, self.key_code = ast, key_code
        self.reached, self.open, self.lost = set(), {}, {}
        self.pure = object.__new__(yulrun.Machine)  # for the arithmetic alone
        self.bounds = unrun.Bounds(ast, 0, 1 << 256)
        self.steps = self.deep = 0
        self.funs = {}
        immutables = {e[2][0][2] for s, _ in unrun.walk(ast) for x in unrun.own(s) for e in calls(x)
                      if e[1] == "loadimmutable"}
        if len(immutables) > 1: raise Undecided("more than one immutable: which one is the key's address?")
        for s, _ in unrun.walk(ast):
            if s[0] == "fun":
                if s[1] in self.funs: raise Undecided(f"two functions {s[1]}")
                self.funs[s[1]] = s

    def run(self):
        self.block(self.ast, State([], bytearray(), bytearray()))
        return self

    # ---- expressions: they change the state in place
    def ev(self, e, st):
        if e[0] == "lit": return None if e[2].startswith(('"', "hex")) else e[1]
        if e[0] == "id":
            for sc in reversed(st.env):
                if e[1] in sc: return sc[e[1]]
            raise Undecided(f"line {e[2]}: no variable {e[1]}")
        r = self.call(e, st)
        if len(r) != 1: raise Undecided(f"line {e[3]}: {e[1]} gives {len(r)} values")
        return r[0]

    def call(self, e, st):
        _, f, argx, line = e
        if f in self.funs: return self.function(f, [self.ev(x, st) for x in reversed(argx)][::-1], st)
        if f == "loadimmutable": return [KEY]  # the contract's only immutable (`__init__`)
        if f in ("datasize", "dataoffset"): return [None]
        a = [self.ev(x, st) for x in reversed(argx)][::-1]
        if f == "memoryguard": return a
        if f == "and" and KEY in a and ADDRESS in a: return [KEY]  # an address has 160 bits
        num = all(isinstance(v, int) for v in a)
        if f in PURE: return getattr(self.pure, "b_" + f)(a, argx, line) if num else [None]
        if f in STOPS: raise Stopped()
        if f in SILENT: return []
        if f in ("extcodesize", "extcodehash"):
            if a[0] is not KEY: return [None]
            return [len(self.key_code) if f == "extcodesize"
                    else int.from_bytes(yulrun.keccak256(self.key_code), "big")]
        if f in UNKNOWN: return [None]
        if f == "mload":
            data = st.read(a[0], 32) if num else None
            return [None if data is None else int.from_bytes(data, "big")]
        if f == "keccak256":
            data = st.read(*a) if num else None
            return [None if data is None else int.from_bytes(yulrun.keccak256(data), "big")]
        if f in ("mstore", "mstore8"):
            n = 32 if f == "mstore" else 1
            if num: st.write(a[0], (a[1] % (1 << 8 * n)).to_bytes(n, "big"))
            else: self.forget(st, a[0], argx[0], n, None, line)
            return []
        if f == "mcopy":
            if num:
                st.grow(a[1] + a[2])
                src = slice(a[1], a[1] + a[2])
                st.write(a[0], bytes(st.mem[src]), bytes(st.known[src]))
            else: self.forget(st, a[0], argx[0], a[2], argx[2], line)
            return []
        if f == "extcodecopy":
            if a[0] is KEY and all(isinstance(v, int) for v in a[1:]):
                if a[3] > MOST_MEMORY: raise Undecided(f"line {line}: a copy of {a[3]:#x} bytes")
                st.write(a[1], self.key_code[a[2]:a[2] + a[3]].ljust(a[3], b"\0"))
            else: self.forget(st, a[1], argx[1], a[3], argx[3], line)
            return []
        if f in COPIES:
            self.forget(st, a[0], argx[0], a[2], argx[2], line)
            return []
        if f in CALLS:
            i = CALLS[f]
            self.forget(st, a[i], argx[i], a[i + 1], argx[i + 1], line)
            return [None]
        raise Undecided(f"line {line}: {f} is not known to this tool")

    def forget(self, st, a, ax, n, nx, line):
        """A write of unknown bytes, or at an unknown address: `a` and `n` are the values of the address
        and the length, `ax` and `nx` their texts, for the bounds."""
        span = lambda v, x: (v, v) if isinstance(v, int) else self.bounds.span(x)
        (lo, hi), (_, most) = span(a, ax), span(n, nx)
        if most == 0: return
        if not isinstance(a, int) or not isinstance(n, int):
            self.lost[int(line)] = (lo, hi + most)
        st.forget(lo, hi + most)

    def function(self, f, args, st):
        """A function sees its parameters and the memory. Its results are joined over all its ends."""
        _, _, params, rets, body = self.funs[f]
        self.deep += 1
        if self.deep > 60: raise Undecided(f"{f} is recursive, or nested too deep")
        inside = State([{**dict(zip(params, args)), **dict.fromkeys(rets, 0)}], st.mem, st.known, st.rest)
        ends = self.block(body, inside)
        self.deep -= 1
        out = {}
        add(out, "end", ends.get("next")); add(out, "end", ends.get("leave"))
        if not out: raise Stopped()
        end = out["end"]
        st.mem, st.known, st.rest = end.mem, end.known, end.rest
        return [end.env[0][r] for r in rets]

    # ---- statements
    def block(self, blk, st):
        d, out = len(st.env), {}
        st.env.append({})
        for s in blk[1]:
            ends = self.stmt(s, st)
            for kind, x in ends.items():
                if kind != "next":
                    del x.env[d:]
                    add(out, kind, x)
            st = ends.get("next")
            if st is None: return out
        del st.env[d:]
        add(out, "next", st)
        return out

    def stmt(self, s, st):
        k = s[0]
        if k == "fun": return {"next": st}
        if k == "block": return self.block(s, st)
        if k in ("break", "continue", "leave"): return {k: st}
        self.reached.add(id(s))
        self.steps += 1
        if self.steps > MOST_STEPS: raise Undecided(f"no end after {MOST_STEPS} statements, line {s[-1]}")
        try:
            if k == "expr":
                if s[1][0] == "call": self.call(s[1], st)
                return {"next": st}
            if k in ("let", "assign"):
                e = s[2]
                vals = ([0] * len(s[1]) if e is None else self.call(e, st) if e[0] == "call"
                        else [self.ev(e, st)])
                if len(vals) != len(s[1]): raise Undecided(f"line {s[-1]}: {len(vals)} values")
                for n, v in zip(s[1], vals):
                    sc = st.env[-1] if k == "let" else next((c for c in reversed(st.env) if n in c), None)
                    if sc is None: raise Undecided(f"line {s[-1]}: no variable {n}")
                    sc[n] = v
                return {"next": st}
            if k == "for": return self.loop(s, st)
            v = self.ev(s[1], st)
        except Stopped:
            return {}
        ways = [(1, s[2])] if k == "if" else s[2]
        default = any(lit is None for lit, _ in ways)
        if isinstance(v, int):
            if k == "if": taken = [s[2]] if v else []
            else: taken = [b for lit, b in ways if lit is None or lit == v][:1]
            return self.block(taken[0], st) if taken else {"next": st}
        self.open[int(s[-1])] = unrun.show(s[1])
        out = {}
        for _, b in ways:
            for kind, x in self.block(b, st.copy()).items(): add(out, kind, x)
        if not default: add(out, "next", st)
        return out

    def loop(self, s, st):
        """A loop. As long as each round ends in one known way it is followed round by round. From the
        first round that may also be the last one, `st` stands for all later rounds together: it is
        joined with the state after the next round until that changes nothing."""
        _, init, cond, post, body, line = s
        d, out, joined = len(st.env), {}, False
        st.env.append({})

        def leave(kind, x):
            del x.env[d:]
            add(out, kind, x)

        for x in init[1]:  # the variables of the first block are those of the whole loop
            ends = self.stmt(x, st)
            if ends.keys() - {"next"}: raise Undecided(f"line {line}: a jump out of the start of a loop")
            if not ends: return out
            # After a decision that depends on the call the state is a new one, the join of both ways:
            # going on with the old one would drop what the decision's side did.
            st = ends["next"]
        while True:
            before = st.copy() if joined else None
            v = self.ev_or_stop(cond, st)
            if v is Stopped: return out
            if v == 0 and isinstance(v, int):
                leave("next", st); return out
            if not isinstance(v, int):
                self.open[int(line)] = unrun.show(cond)
                leave("next", st.copy())
                if not joined: joined, before = True, st.copy()
            ends, again = self.block(body, st), {}
            for kind in ("next", "continue"): add(again, "next", ends.get(kind))
            for kind, x in (("next", ends.get("break")), ("leave", ends.get("leave"))):
                if x is not None: leave(kind, x)
            if not again: return out
            ends_early = "break" in ends or "leave" in ends
            ends = self.block(post, again["next"])
            if ends.keys() - {"next"}: raise Undecided(f"line {line}: a jump out of the end of a loop")
            if not ends: return out
            after = ends["next"]
            if before is None:
                st, joined = after, joined or ends_early
                continue
            st = before.copy().join(after)
            if st == before: return out

    def why(self, path):
        """Why a statement can be reached, for the report. `path`: what is around it (`unrun.walk`)."""
        at = next((p[-1] for _, p in reversed(path) if p[0] in ("if", "switch", "for") and p[-1] in self.open), None)
        out = f"the decision at line {at}, on {self.open[at][:80]}, depends on the call" if at else "no decision prevents it"
        if self.lost:
            line, (lo, hi) = max(self.lost.items(), key=lambda x: x[1][1] - x[1][0])
            to = f"{hi:#x}" if hi <= MOST_MEMORY else "the end"
            out += f"; the store at line {line} may overwrite the memory from {lo:#x} to {to}"
        return out

    def ev_or_stop(self, e, st):
        try: return self.ev(e, st)
        except Stopped: return Stopped
