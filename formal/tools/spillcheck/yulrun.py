#!/usr/bin/env python3
"""Run solc's optimized Yul for the verifier and look for memory shared between
solc's spilled stack variables and the verifier's own data.

Two "parties" use memory:

* SPILL: solc's StackToMemoryMover. It turns a moved variable `x` into
  `mstore(SLOT, e)` at each definition and `mload(SLOT)` at each use, where SLOT is a
  literal in the reserved window [0x80, RESERVED).
* VERIFIER: every other memory access, i.e. what the source assembly wrote.

Each memory byte remembers which party wrote it last. A read by one party of a byte
last written by the other is an *interference*: one of them reads a value it did not
write. No interference on a run means the compiled code behaved, on that run, as the
source's Yul would with the spilled variables kept on the stack.

Classification of a literal access as SPILL is by solc's printing: the mover prints
slots as compact hex with an even number of digits (0x80, 0x0100, 0x08c0). Every
literal access in the window is listed with its spelling so the split can be audited;
`--verifier-lines` forces lines to the verifier's side.

Precompiles: MODEXP is exact. G1ADD and G1MSM return a deterministic 128-byte stub;
the pairing check returns 1. The verifier's memory addresses do not depend on those
values. `--force` continues past guard reverts whose condition is true (each is
logged), so the whole accept path is traced even without a valid proof.
"""
import argparse
import re
import sys

M256 = (1 << 256) - 1
R_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513

# ---------------------------------------------------------------- Keccak-256
_RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
       0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
       0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
       0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
       0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
       0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
_ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61],
        [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]
_M64 = (1 << 64) - 1


def _keccak_f(a):
    for rc in _RC:
        c = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
        d = [c[(x - 1) % 5] ^ (((c[(x + 1) % 5] << 1) | (c[(x + 1) % 5] >> 63)) & _M64)
             for x in range(5)]
        a = [[a[x][y] ^ d[x] for y in range(5)] for x in range(5)]
        b = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                r = _ROT[x][y]
                v = a[x][y]
                b[y][(2 * x + 3 * y) % 5] = ((v << r) | (v >> (64 - r))) & _M64 if r else v
        a = [[b[x][y] ^ ((~b[(x + 1) % 5][y]) & b[(x + 2) % 5][y]) for y in range(5)]
             for x in range(5)]
        a[0][0] ^= rc
    return a


def keccak256(data: bytes) -> bytes:
    rate = 136
    p = bytearray(data)
    p.append(0x01)
    while len(p) % rate:
        p.append(0)
    p[-1] |= 0x80
    a = [[0] * 5 for _ in range(5)]
    for off in range(0, len(p), rate):
        for i in range(rate // 8):
            a[i % 5][i // 5] ^= int.from_bytes(p[off + 8 * i: off + 8 * i + 8], "little")
        a = _keccak_f(a)
    out = b"".join(a[i % 5][i // 5].to_bytes(8, "little") for i in range(4))
    return out


# ---------------------------------------------------------------- Yul parser
TOK = re.compile(r"""
    (?P<ws>\s+)
  | (?P<str>(?:hex)?"(?:[^"\\]|\\.)*")
  | (?P<num>0x[0-9a-fA-F]+|\d+)
  | (?P<id>[A-Za-z_$][\w$.]*)
  | (?P<op>:=|->|[{}(),:])
""", re.X)


def strip_comments(s):
    def blank(m):
        return re.sub(r"[^\n]", " ", m.group(0))
    s = re.sub(r"/\*.*?\*/", blank, s, flags=re.S)
    s = re.sub(r"//[^\n]*", blank, s)
    return s


SRC = re.compile(r"/\*.*?\*/|//[^\n]*", re.S)


class Line(int):
    """A line number that also carries `src`, the source range `(start, end)` in force there: solc
    prints `@src file:start:end` when the range changes, and it holds until the next one. None for
    code that has no source (`-1:-1:-1`)."""
    src = None

    @classmethod
    def at(cls, line, src):
        r = cls(line)
        r.src = src
        return r


def sources(text):
    """The `@src` marks of solc's IR, as `(position, range)`, in order."""
    out = []
    for c in SRC.finditer(text):
        for m in re.finditer(r"@src (-?\d+):(-?\d+):(-?\d+)", c.group(0)):
            a, b = int(m.group(2)), int(m.group(3))
            out.append((c.end(), (a, b) if a >= 0 else None))
    return out


def tokenize(s, marks=(), offset=0):
    """The tokens of `s`, which has no comments left. `marks` are the `@src` marks of the text that
    `s` starts at position `offset` of: each token's line then carries its source range."""
    toks, pos, line, mi, src = [], 0, 1, 0, None
    while pos < len(s):
        m = TOK.match(s, pos)
        if not m:
            raise SyntaxError(f"bad char {s[pos]!r} at line {line}")
        kind = m.lastgroup
        text = m.group(0)
        while mi < len(marks) and marks[mi][0] <= pos + offset:
            src = marks[mi][1]
            mi += 1
        if kind != "ws":
            toks.append((kind, text, Line.at(line, src)))
        line += text.count("\n")
        pos = m.end()
    toks.append(("eof", "", Line(line)))
    return toks


class P:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        return self.t[self.i + k]

    def eat(self, text=None):
        tok = self.t[self.i]
        if text is not None and tok[1] != text:
            raise SyntaxError(f"expected {text!r}, got {tok[1]!r} at line {tok[2]}")
        self.i += 1
        return tok

    def block(self):
        self.eat("{")
        out = []
        while self.peek()[1] != "}":
            out.append(self.stmt())
        self.eat("}")
        return ("block", out)

    def names(self):
        ns = [self.eat()[1]]
        while self.peek()[1] == ",":
            self.eat(",")
            ns.append(self.eat()[1])
        return ns

    def stmt(self):
        kind, text, line = self.peek()
        if text == "{":
            return self.block()
        if text == "function":
            self.eat()
            name = self.eat()[1]
            self.eat("(")
            params = [] if self.peek()[1] == ")" else self.names()
            self.eat(")")
            rets = []
            if self.peek()[1] == "->":
                self.eat()
                rets = self.names()
            return ("fun", name, params, rets, self.block())
        if text == "let":
            self.eat()
            ns = self.names()
            e = None
            if self.peek()[1] == ":=":
                self.eat()
                e = self.expr()
            return ("let", ns, e, line)
        if text == "if":
            self.eat()
            c = self.expr()
            return ("if", c, self.block(), line)
        if text == "switch":
            self.eat()
            e = self.expr()
            cases = []
            while self.peek()[1] in ("case", "default"):
                if self.eat()[1] == "case":
                    lit = self.expr()
                    cases.append((lit[1], self.block()))
                else:
                    cases.append((None, self.block()))
            return ("switch", e, cases, line)
        if text == "for":
            self.eat()
            init = self.block()
            c = self.expr()
            post = self.block()
            body = self.block()
            return ("for", init, c, post, body, line)
        if text in ("break", "continue", "leave"):
            self.eat()
            return (text,)
        if kind == "id":
            # assignment or expression statement
            j = self.i + 1
            if self.t[j][1] in (":=", ","):
                ns = self.names()
                self.eat(":=")
                return ("assign", ns, self.expr(), line)
            return ("expr", self.expr(), line)
        raise SyntaxError(f"unexpected {text!r} at line {line}")

    def expr(self):
        kind, text, line = self.eat()
        if kind == "num":
            return ("lit", int(text, 0), text, line)
        if kind == "str":
            return ("lit", 0, text, line)
        if kind == "id":
            if text == "true":
                return ("lit", 1, text, line)
            if text == "false":
                return ("lit", 0, text, line)
            if self.peek()[1] == "(":
                self.eat("(")
                args = []
                while self.peek()[1] != ")":
                    args.append(self.expr())
                    if self.peek()[1] == ",":
                        self.eat(",")
                self.eat(")")
                return ("call", text, args, line)
            return ("id", text, line)
        raise SyntaxError(f"unexpected {text!r} at line {line}")


def parse_object(path, name):
    """The code of the first object whose name matches the regular expression `name`."""
    text = open(path).read()
    src = strip_comments(text)
    m = re.search(r'object\s+"' + name + r'"\s*\{\s*code\s*', src)
    if not m:
        raise SystemExit(f"no object {name}")
    base = src[:m.end()].count("\n")
    toks = tokenize(src[m.end():], sources(text), m.end())
    return P([(k, t, Line.at(ln + base, ln.src)) for k, t, ln in toks]).block()


def parse_deployed(path):
    """The runtime code."""
    return parse_object(path, r'[^"]*_deployed')


def parse_creation(path):
    """The creation code: the constructor."""
    return parse_object(path, r'\w+')


# ---------------------------------------------------------------- machine
class Halt(Exception):
    def __init__(self, kind, data, line):
        self.kind, self.data, self.line = kind, data, line


class Break(Exception):
    pass


class Continue(Exception):
    pass


class Leave(Exception):
    pass


VER, SPILL = 1, 2
PNAME = {VER: "verifier", SPILL: "solc"}
SPILL_FORM = re.compile(r"^0x(?:[0-9a-f]{2})+$")


class Machine:
    def __init__(self, calldata, vk_addr, vk_code, reserved, force, verifier_lines):
        self.cd = calldata
        self.vk_addr, self.vk_code = vk_addr, vk_code
        self.lo, self.hi = 0x80, reserved
        self.mem = bytearray(0x10000)
        self.taint = bytearray(0x10000)
        self.wline = {}            # byte address in window -> line of last write
        self.step = 0
        self.rds = 0
        self.force = force
        self.forced = {}
        self.verifier_lines = verifier_lines
        self.events = []           # interference events
        self.slot = {}             # slot -> list of (step, line, kind, op)
        self.literal_forms = {}    # (addr, op, text, party) -> lines
        self.dyn = {}              # (line, op, kind) -> [count, lo, hi, first, last]
        self.calls = []            # precompile calls
        self.keccaks = []
        self.funs = {}
        self.obs = []              # what the outside can see: hash and call inputs, result
        self.wtrace = []           # every access overlapping the window, in order
        self.no_spill = False
        self.fail_at = None  # the index of the precompile call that fails
        self.seen = set()          # lines of executed statements
        self.done = set()          # the executed statements (`id`: several can share a line)

    # ---- memory with ownership
    def _grow(self, a, n):
        if n and a + n > len(self.mem):
            m = max(a + n, 2 * len(self.mem))
            self.mem.extend(bytes(m - len(self.mem)))
            self.taint.extend(bytes(m - len(self.taint)))

    def _note(self, party, kind, a, n, line, op):
        """Record an access overlapping the reserved window, per slot."""
        if n == 0 or a >= self.hi or a + n <= self.lo:
            return
        self.step += 1
        self.wtrace.append((line, op, a, n, kind))
        s0 = max(a, self.lo) // 32 * 32
        s1 = min(a + n, self.hi)
        for s in range(s0, s1, 32):
            self.slot.setdefault(s, []).append((self.step, line, kind, op))

    def read(self, party, a, n, line, op):
        self._grow(a, n)
        if n:
            other = SPILL if party == VER else VER
            seg = self.taint[a:a + n]
            if seg.count(other):
                bad = [a + i for i, t in enumerate(seg) if t == other]
                self.events.append((self.step, line, op, PNAME[party], bad[0], bad[-1],
                                    sorted({self.wline.get(b, 0) for b in bad})))
            self._note(party, "SR" if party == SPILL else "VR", a, n, line, op)
        return bytes(self.mem[a:a + n])

    def write(self, party, a, data, line, op):
        n = len(data)
        self._grow(a, n)
        if n:
            self.mem[a:a + n] = data
            self.taint[a:a + n] = bytes([party]) * n
            if a < self.hi and a + n > self.lo:
                for b in range(max(a, self.lo), min(a + n, self.hi)):
                    self.wline[b] = line
            self._note(party, "SW" if party == SPILL else "VW", a, n, line, op)

    # ---- evaluation
    def party_of(self, op, args, line):
        a = args[0]
        if a[0] == "lit" and self.lo <= a[1] < self.hi and a[1] % 32 == 0:
            spill = (bool(SPILL_FORM.match(a[2])) and op in ("mload", "mstore")
                     and line not in self.verifier_lines and not self.no_spill)
            p = SPILL if spill else VER
            self.literal_forms.setdefault((a[1], op, a[2], p), set()).add(line)
            return p
        return VER

    def owner(self, line):
        """The party of an access that no moved variable makes: in the runtime code, the verifier."""
        return VER

    def ev(self, e, env):
        k = e[0]
        if k == "lit":
            return e[1]
        if k == "id":
            for sc in reversed(env):
                if e[1] in sc:
                    return sc[e[1]]
            raise NameError(f"{e[1]} at line {e[2]}")
        r = self.call(e, env)
        if len(r) != 1:
            raise ValueError(f"call {e[1]} at line {e[3]} returns {len(r)} values")
        return r[0]

    def call(self, e, env):
        _, name, argx, line = e
        if name in self.funs:
            args = [self.ev(a, env) for a in reversed(argx)][::-1]
            _, _, params, rets, body = self.funs[name]
            sc = dict(zip(params, args))
            for r in rets:
                sc[r] = 0
            try:
                self.run_block(body, [sc])
            except Leave:
                pass
            return [sc[r] for r in rets]
        if name == "loadimmutable":
            return [self.vk_addr]
        if name == "memoryguard":
            return [self.ev(argx[0], env)]
        a = [self.ev(x, env) for x in reversed(argx)][::-1]
        f = getattr(self, "b_" + name, None)
        if f is None:
            raise NotImplementedError(f"builtin {name} at line {line}")
        return f(a, argx, line)

    # arithmetic
    def b_add(self, a, x, l): return [(a[0] + a[1]) & M256]
    def b_sub(self, a, x, l): return [(a[0] - a[1]) & M256]
    def b_mul(self, a, x, l): return [(a[0] * a[1]) & M256]
    def b_mod(self, a, x, l): return [a[0] % a[1] if a[1] else 0]
    def b_div(self, a, x, l): return [a[0] // a[1] if a[1] else 0]
    def b_exp(self, a, x, l): return [pow(a[0], a[1], 1 << 256)]
    def b_xor(self, a, x, l): return [a[0] ^ a[1]]
    def b_sgt(self, a, x, l): return [int(self._s(a[0]) > self._s(a[1]))]
    def b_addmod(self, a, x, l): return [(a[0] + a[1]) % a[2] if a[2] else 0]
    def b_mulmod(self, a, x, l): return [(a[0] * a[1]) % a[2] if a[2] else 0]
    def b_and(self, a, x, l): return [a[0] & a[1]]
    def b_or(self, a, x, l): return [a[0] | a[1]]
    def b_not(self, a, x, l): return [a[0] ^ M256]
    def b_shl(self, a, x, l): return [(a[1] << a[0]) & M256 if a[0] < 256 else 0]
    def b_shr(self, a, x, l): return [a[1] >> a[0] if a[0] < 256 else 0]
    def b_byte(self, a, x, l): return [(a[1] >> (8 * (31 - a[0]))) & 0xff if a[0] < 32 else 0]
    def b_eq(self, a, x, l): return [int(a[0] == a[1])]
    def b_lt(self, a, x, l): return [int(a[0] < a[1])]
    def b_gt(self, a, x, l): return [int(a[0] > a[1])]
    def b_iszero(self, a, x, l): return [int(a[0] == 0)]

    @staticmethod
    def _s(v): return v - (1 << 256) if v >> 255 else v
    def b_slt(self, a, x, l): return [int(self._s(a[0]) < self._s(a[1]))]
    def b_pop(self, a, x, l): return []
    def b_gas(self, a, x, l): return [10 ** 9]
    def b_callvalue(self, a, x, l): return [0]
    def b_calldatasize(self, a, x, l): return [len(self.cd)]
    def b_returndatasize(self, a, x, l): return [self.rds]

    def b_calldataload(self, a, x, l):
        seg = self.cd[a[0]:a[0] + 32] if a[0] < len(self.cd) else b""
        return [int.from_bytes(seg.ljust(32, b"\0"), "big")]

    # memory
    def b_mload(self, a, x, l):
        p = self.party_of("mload", x, l)
        return [int.from_bytes(self.read(p, a[0], 32, l, "mload"), "big")]

    def b_mstore(self, a, x, l):
        p = self.party_of("mstore", x, l)
        self.write(p, a[0], a[1].to_bytes(32, "big"), l, "mstore")
        return []

    def b_mcopy(self, a, x, l):
        self.party_of("mcopy", x, l)
        data = self.read(self.owner(l), a[1], a[2], l, "mcopy.src")
        self.write(self.owner(l), a[0], data, l, "mcopy.dst")
        return []

    def b_calldatacopy(self, a, x, l):
        self.party_of("calldatacopy", x, l)
        seg = self.cd[a[1]:a[1] + a[2]] if a[1] < len(self.cd) else b""
        self.write(self.owner(l), a[0], seg.ljust(a[2], b"\0"), l, "calldatacopy")
        return []

    def b_keccak256(self, a, x, l):
        self.party_of("keccak256", x, l)
        data = self.read(self.owner(l), a[0], a[1], l, "keccak256")
        self.keccaks.append((l, a[0], a[1]))
        self.obs.append(("keccak", data.hex()))
        return [int.from_bytes(keccak256(data), "big")]

    def b_extcodesize(self, a, x, l):
        return [len(self.vk_code) if a[0] == self.vk_addr else 0]

    def b_extcodehash(self, a, x, l):
        return [int.from_bytes(keccak256(self.vk_code), "big") if a[0] == self.vk_addr else 0]

    def b_extcodecopy(self, a, x, l):
        code = self.vk_code if a[0] == self.vk_addr else b""
        self.write(self.owner(l), a[1], code[a[2]:a[2] + a[3]].ljust(a[3], b"\0"), l, "extcodecopy")
        return []

    def b_return(self, a, x, l):
        self.party_of("return", x, l)
        raise Halt("return", self.read(self.owner(l), a[0], a[1], l, "return"), l)

    def b_revert(self, a, x, l):
        raise Halt("revert", self.read(self.owner(l), a[0], a[1], l, "revert"), l)

    def curve(self, addr, inp):
        """A stub for G1ADD and G1MSM: 128 bytes that depend on the input."""
        h = keccak256(bytes([addr]) + inp)
        g = keccak256(h)
        out = bytes(16) + h + g[:16] + bytes(16) + g[16:] + h[:16] + bytes(16)
        return out[:128]

    def b_staticcall(self, a, x, l):
        _, addr, ip, isz, op, osz = a
        inp = self.read(self.owner(l), ip, isz, l, "staticcall.in")
        if len(self.calls) == self.fail_at:  # this call fails: no output, no return data
            self.calls.append((l, addr, ip, isz, op, osz))
            self.obs.append(("failed call", addr, inp.hex(), osz))
            self.rds = 0
            return [0]
        if addr == 5:
            bs, es, ms = (int.from_bytes(inp[i:i + 32], "big") for i in (0, 32, 64))
            body = inp[96:].ljust(bs + es + ms, b"\0")
            b = int.from_bytes(body[:bs], "big")
            e = int.from_bytes(body[bs:bs + es], "big")
            m = int.from_bytes(body[bs + es:bs + es + ms], "big")
            out = (pow(b, e, m) if m else 0).to_bytes(ms, "big")
        elif addr in (0x0b, 0x0c):
            out = self.curve(addr, inp)
        elif addr == 0x0f:
            out = (1).to_bytes(32, "big")
        else:
            raise NotImplementedError(f"precompile {addr:#x} at line {l}")
        self.calls.append((l, addr, ip, isz, op, osz))
        self.obs.append(("call", addr, inp.hex(), osz))
        self.rds = len(out)
        self.write(self.owner(l), op, out[:osz].ljust(min(osz, len(out)), b"\0"), l, "staticcall.out")
        return [1]

    # ---- statements
    def run_block(self, blk, env):
        stmts = blk[1]
        saved = None
        for s in stmts:
            if s[0] == "fun":
                if saved is None:
                    saved = {}
                saved[s[1]] = self.funs.get(s[1])
                self.funs[s[1]] = s
        env.append({})
        try:
            for s in stmts:
                self.run(s, env)
        finally:
            env.pop()

    def assign(self, names, vals, env, declare):
        if declare:
            for n, v in zip(names, vals):
                env[-1][n] = v
            return
        for n, v in zip(names, vals):
            for sc in reversed(env):
                if n in sc:
                    sc[n] = v
                    break
            else:
                raise NameError(n)

    def run(self, s, env):
        k = s[0]
        if k in ("expr", "let", "assign", "if", "switch", "for"):
            self.seen.add(s[-1])
            self.done.add(id(s))
        if k == "expr":
            e = s[1]
            if e[0] == "call":
                self.call(e, env)
        elif k == "let":
            if s[2] is None:
                vals = [0] * len(s[1])
            elif s[2][0] == "call":
                vals = self.call(s[2], env)
            else:
                vals = [self.ev(s[2], env)]
            self.assign(s[1], vals, env, True)
        elif k == "assign":
            vals = self.call(s[2], env) if s[2][0] == "call" else [self.ev(s[2], env)]
            self.assign(s[1], vals, env, False)
        elif k == "if":
            if self.ev(s[1], env):
                body = s[2][1]
                guard = (len(body) == 1 and body[0][0] == "expr"
                         and body[0][1][0] == "call" and body[0][1][1] == "revert")
                if guard and self.force:
                    self.forced[s[3]] = self.forced.get(s[3], 0) + 1
                else:
                    self.run_block(s[2], env)
        elif k == "block":
            self.run_block(s, env)
        elif k == "switch":
            v = self.ev(s[1], env)
            for lit, body in s[2]:
                if lit is None or lit == v:
                    self.run_block(body, env)
                    break
        elif k == "for":
            env.append({})
            try:
                for st in s[1][1]:
                    self.run(st, env)
                while self.ev(s[2], env):
                    try:
                        self.run_block(s[4], env)
                    except Break:
                        break
                    except Continue:
                        pass
                    self.run_block(s[3], env)
            finally:
                env.pop()
        elif k == "break":
            raise Break()
        elif k == "continue":
            raise Continue()
        elif k == "leave":
            raise Leave()
        elif k == "fun":
            pass
        else:
            raise ValueError(k)


class Creation(Machine):
    """The machine for the creation code. No solc variable is told from the verifier's memory by its
    spelling here: solc's own code (the argument, the immutable, the free pointer, the runtime code
    it returns) uses memory as well as the constructor's assembly. The party of an access is the
    source range that solc prints with it: inside an `assembly` block it is the verifier's.

    `image`: the creation bytecode; the constructor's arguments follow it in `args`. `runtime`: solc's
    runtime bytecode, a part of the image. `slots`: the offsets of the immutables in it.
    `source`: the bytes of the Solidity file."""

    def __init__(self, image, args, runtime, slots, source, vk_addr, vk_code):
        super().__init__(b"", vk_addr, vk_code, 1 << 64, False, set())
        self.lo = 0
        self.code, self.size = image + args, len(image)
        self.runtime, self.at, self.slots, self.source = runtime, image.index(runtime), slots, source
        self.owners = {}

    def _note(self, *_):
        pass  # the whole memory is the window: `events` says what matters

    def owner(self, line):
        src = getattr(line, "src", None)
        if src is None:
            raise ValueError(f"line {line}: a memory access without a source range")
        if src not in self.owners:
            self.owners[src] = VER if self.source[slice(*src)].startswith(b"assembly") else SPILL
        return self.owners[src]

    def party_of(self, op, args, line):
        return self.owner(line)

    def call(self, e, env):
        _, name, argx, line = e
        if name in ("datasize", "dataoffset"):
            inner = "_deployed" in argx[0][2]
            return [(len(self.runtime) if inner else self.size) if name == "datasize"
                    else (self.at if inner else 0)]
        if name == "setimmutable":  # its second argument is a name
            value, base = self.ev(argx[2], env), self.ev(argx[0], env)
            for off in self.slots:
                self.write(self.owner(line), base + off, value.to_bytes(32, "big"), line, name)
            return []
        return super().call(e, env)

    def b_codesize(self, a, x, l): return [len(self.code)]

    def b_codecopy(self, a, x, l):
        self.write(self.owner(l), a[0], self.code[a[1]:a[1] + a[2]].ljust(a[2], b"\0"), l, "codecopy")
        return []

    def curve(self, addr, inp):
        """The probe asks for sums of the point at infinity, whose encoding is zero bytes."""
        if any(inp):
            raise NotImplementedError("the constructor calls a curve precompile on another point")
        return bytes(128)


# ---------------------------------------------------------------- inputs
def vk_runtime(path):
    src = open(path).read()
    words = {}
    for m in re.finditer(r"mstore\(add\(payload,\s*(0x[0-9a-fA-F]+)\),\s*(0x[0-9a-fA-F]{64})\)", src):
        words[int(m.group(1), 16)] = bytes.fromhex(m.group(2)[2:])
    n = int(re.search(r"return\(runtime,\s*(0x[0-9a-fA-F]+)\)", src).group(1), 16)
    out = bytearray(n)
    out[0] = 0xfe
    for off, w in words.items():
        out[1 + off:1 + off + 32] = w
    return bytes(out), len(words)


def rng(seed):
    state = [seed]

    def nxt(nbytes):
        out = b""
        while len(out) < nbytes:
            state[0] = keccak256(b"yulrun" + state[0])
            out += state[0]
        return out[:nbytes]
    return nxt


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("yul")
    ap.add_argument("vk_sol")
    ap.add_argument("--reserved", type=lambda s: int(s, 0), required=True)
    ap.add_argument("--proof-len", type=lambda s: int(s, 0), required=True)
    ap.add_argument("--instances", type=int, required=True)
    ap.add_argument("--seed", default="0")
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--verifier-lines", default="")
    ap.add_argument("--proof-hex", default=None, help="file with the proof bytes in hex")
    ap.add_argument("--scalar-words", default="",
                    help="comma list of proof byte offsets that hold scalars (rest: points)")
    ap.add_argument("--inst-values", default="", help="comma list idx=value overrides")
    ap.add_argument("--dump-slots", action="store_true")
    ap.add_argument("--trace-file", default=None)
    ap.add_argument("--no-spill", action="store_true",
                    help="treat every access as the verifier's (IR without moved variables)")
    ap.add_argument("--obs-file", default=None)
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--coverage", action="store_true")
    args = ap.parse_args()

    sys.setrecursionlimit(100000)
    ast = parse_deployed(args.yul)
    vk_code, nwords = vk_runtime(args.vk_sol)
    print(f"vk runtime: {len(vk_code)} bytes, {nwords} words, "
          f"keccak {keccak256(vk_code).hex()}")

    r = rng(args.seed.encode())
    if args.proof_hex:
        proof = bytes.fromhex(open(args.proof_hex).read().strip())
    else:
        # Every 32-byte word is a scalar below r with its top 16 bytes zero, so the
        # same bytes are acceptable both where the verifier reads a scalar and where
        # it reads half of a padded field element.
        # 15 random bytes: below r, below the high half of the base-field modulus, and
        # below the limb bounds of the packed accumulator words.
        proof = b"".join((bytes(17) + r(15)) for _ in range(args.proof_len // 32))
    inst = [int.from_bytes(r(15), "big") for _ in range(args.instances)]
    for kv in filter(None, args.inst_values.split(",")):
        i, v = kv.split("=")
        inst[int(i)] = int(v, 0)
    sel = bytes.fromhex("1e8e1e13")
    head = (0x40).to_bytes(32, "big") + (0x40 + 32 + len(proof)).to_bytes(32, "big")
    cd = (sel + head + len(proof).to_bytes(32, "big") + proof
          + len(inst).to_bytes(32, "big") + b"".join(v.to_bytes(32, "big") for v in inst))
    print(f"calldata: {len(cd)} bytes; proof {len(proof)}; instances {len(inst)}")

    vl = {int(x) for x in filter(None, args.verifier_lines.split(","))}
    m = Machine(cd, 0x00c0ffee00000000000000000000000000001234, vk_code,
                args.reserved, args.force, vl)
    m.no_spill = args.no_spill
    try:
        m.run_block(ast, [])
        print("RESULT: fell off the end")
        m.obs.append(("halt", "end", ""))
    except Halt as h:
        print(f"RESULT: {h.kind} at line {h.line}, data {h.data.hex()}")
        m.obs.append(("halt", h.kind, h.data.hex()))
    if args.obs_file:
        import json
        json.dump({"obs": m.obs, "wtrace": m.wtrace}, open(args.obs_file, "w"))
    if args.coverage:
        allst = set()

        def walk(b):
            for st in b[1]:
                k = st[0]
                if k in ("expr", "let", "assign", "if", "switch", "for"):
                    allst.add(st[-1])
                if k == "fun":
                    walk(st[4])
                elif k == "if":
                    walk(st[2])
                elif k == "block":
                    walk(st)
                elif k == "switch":
                    for _, body in st[2]:
                        walk(body)
                elif k == "for":
                    walk(st[1]); walk(st[3]); walk(st[4])
        walk(ast)
        miss = sorted(allst - m.seen)
        print(f"statement lines: {len(allst)}, executed: {len(allst & m.seen)}, "
              f"not executed: {miss}")
    if args.quiet:
        print(f"precompile calls: {len(m.calls)}  keccaks: {len(m.keccaks)}  "
              f"interference events: {len(m.events)}")
        return
    print(f"forced guard reverts: {sorted(m.forced.items())}")
    print(f"precompile calls: {len(m.calls)}  keccaks: {len(m.keccaks)}")
    print("keccak ranges:", [(l, hex(a), hex(a + n)) for l, a, n in m.keccaks])

    print("\n== literal accesses in the window, by spelling (audit of the split)")
    amb = {}
    for (a, op, text, p), lines in sorted(m.literal_forms.items()):
        amb.setdefault((op, text[:2] == "0x" and bool(SPILL_FORM.match(text)), PNAME[p]),
                       []).append((a, text, sorted(lines)))
    for key, v in sorted(amb.items()):
        print(f"  {key}: {len(v)} addresses" +
              ("" if key[0] in ("mload", "mstore") and key[1] else
               "  " + "; ".join(f"{t}@{ls}" for _, t, ls in v[:40])))

    print(f"\n== interference events: {len(m.events)}")
    agg = {}
    for step, line, op, who, b0, b1, wl in m.events:
        k = (line, op, who, b0 // 32 * 32, tuple(wl))
        agg[k] = agg.get(k, 0) + 1
    for (line, op, who, slot, wl), n in sorted(agg.items()):
        print(f"  line {line}: {who} {op} reads {slot:#06x} last written by the other "
              f"party at line(s) {list(wl)}  x{n}")

    print("\n== per slot: solc's variable (SW store, SR load) against verifier writes (VW)")
    rows = []
    for s in sorted(m.slot):
        ev = m.slot[s]
        sw = [e for e in ev if e[2] == "SW"]
        sr = [e for e in ev if e[2] == "SR"]
        vw = [e for e in ev if e[2] == "VW"]
        vr = [e for e in ev if e[2] == "VR"]
        if not sw and not sr:
            rows.append((s, None))
            continue
        first = min(e[0] for e in sw + sr)
        last = max(e[0] for e in sw + sr)
        inside_w = [e for e in vw if first < e[0] < last]
        inside_r = [e for e in vr if first < e[0] < last]
        rows.append((s, (sorted({e[1] for e in sw}), len(sr),
                         min(e[1] for e in sw + sr), max(e[1] for e in sr) if sr else 0,
                         sorted({(e[1], e[3]) for e in inside_w}),
                         sorted({(e[1], e[3]) for e in inside_r}),
                         sorted({(e[1], e[3]) for e in vw if e[0] < first})[-3:],
                         sorted({(e[1], e[3]) for e in vw if e[0] > last})[:3])))
    live_clash = 0
    for s, r_ in rows:
        if r_ is None:
            print(f"  {s:#06x}: no spill access on this run")
            continue
        sw, nsr, l0, l1, iw, ir, before, after = r_
        flag = ""
        if iw or ir:
            live_clash += 1
            flag = f"  <-- verifier touches it inside the range: writes {iw} reads {ir}"
        if args.dump_slots or flag:
            print(f"  {s:#06x}: stores at {sw}, {nsr} loads, lines {l0}..{l1}; "
                  f"verifier writes before {before}, after {after}{flag}")
    print(f"slots with a spill access: {sum(1 for _, r_ in rows if r_)}; "
          f"with a verifier access inside the variable's range: {live_clash}")

    if args.trace_file:
        with open(args.trace_file, "w") as f:
            for s in sorted(m.slot):
                for e in m.slot[s]:
                    f.write(f"{s:#06x} {e[0]} {e[1]} {e[2]} {e[3]}\n")


if __name__ == "__main__":
    main()
