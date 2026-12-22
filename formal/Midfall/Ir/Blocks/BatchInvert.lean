import Midfall.Ir.Helpers

/-!
# Midfall.Ir.Blocks.BatchInvert: the helper `batch_invert`

## Purpose
The helper that inverts a run of consecutive words in place with one modular exponentiation
(Montgomery's trick), written once as a decorated definition (`PFn`): what is printed and what is
checked come from the same value. The contract calls it once, from the Lagrange block. Layer 2
(`Ir`) of SPEC §5.3.

## What it does
For the inputs `d₀ … d_{n-1}` (words `rd[i] … rd[i+n-1]`), `n ≥ 2`:

1. prefix products `s_t = d₀ · … · d_{t+1}` go to the scratch, `t < n - 2`; the last product
   `d₀ · … · d_{n-1}` stays in the variable `gp`;
2. a frame for the `modexp` precompile is laid over the scratch from word `n - 2` on, and the
   total product is inverted: `gp^(r-2) mod r`;
3. a backward walk recovers each inverse from the running product `all_inv` and the prefixes, and
   writes it over its input. The first two inputs are done after the loop.

The result is a flag: `success` and "the product is not 0" and "the precompile answered 32 bytes".
Nothing reverts here. After a failed call the backward walk still runs, on garbage
(`docs/contract-improvements.md`, after the table of idioms); the caller tests the flag.

| Slot | Use | Meaning |
| --- | --- | --- |
| `rd[i … i+n-1]` (from `mptr_start`) | read, then written | the inputs, then their inverses |
| `rs[j … j+n-3]` (from `scratch_mptr`) | written, then read | the prefix products `s_t` |
| `rs[j+n-2 … j+n+3]` | written; word `j+n-2` also by the call | the frame, then the inverse of
  the product |

## Annotations on code that does not run
The function has two early exits (no input, one input) whose conditions are known when the number
of inputs is. The check follows the known branch only, so the annotations of the other one are
never looked at; they are still written, as they would be for that number of inputs. With one
input (`n = 1`) the check follows the fast path and does not look at the rest.

## Main definitions
* `BatchAt`: one call site: how many inputs, where they are, where the scratch is, which numbers
  its precompile calls have.
* `BatchAt.fwd`: the number of prefix products; it is also the count of both loops.
* `modexpFramePC`: the six stores of a `modexp` frame and the flag call.
* `batchInvertPF`: the helper. `batchInvertI`: its instance at a call site.

## Main statements
* `batchInvertPF_sig`: the helper-table entry (parameters, results, printed body) is the same for
  every call site. So one entry serves all calls, whatever their annotations.

## Proof strategy
`rfl`: dropping annotations computes.

## Assumptions
None. Correct use needs `n` distinct words that do not overlap the scratch; the check of the caller
verifies both, since a slot overwritten under another name is no longer meaningful.

## References
Template `proofs/solidity-verifier/templates/partials/verifier/AssemblyHelpers.yul:111-209`; the
frame's offsets `src/lowering/layout/mod.rs:110-127`; the scratch's size
`src/lowering/layout/memory.rs:1041-1061`. Deployed contract lines 427–525. The annotations extend
`Midfall.Examples.ExcB`, which fixes `n = 3`. SPEC §9 ("Text").
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- **One call of `batch_invert`**: what its annotations depend on. -/
structure BatchAt where
  /-- The number of inputs, `(mptr_end - mptr_start) / 32`. -/
  n : Nat
  /-- The region of the inputs. -/
  rd : RegionName
  /-- The index in `rd` of the first input, the word at `mptr_start`. -/
  i : Nat
  /-- The region of the scratch. -/
  rs : RegionName
  /-- The index in `rs` of the first scratch word, the word at `scratch_mptr`. -/
  j : Nat
  /-- The number of the first of the helper's two precompile calls (`s` for the one-input path,
      `s + 1` for the other): the instance uses two numbers. -/
  s : Nat

/-- The number of prefix products stored, and the number of rounds of each of the two loops:
    `n - 2`. -/
def BatchAt.fwd (b : BatchAt) : Nat := b.n - 2

/-- `ret := 0` then `leave`, under a condition, on several lines. -/
def failLeavePC (c : PExpr) : PCode := .ifNZ c [.assign "ret" (pd 0), .leave] false

/-- **A `modexp` frame and its call**: the frame `[32, 32, 32, x, r - 2, r]` at the pointer variable
    `p`, words `rs[j … j+5]`, then the flag call at site `s` with the answer over the frame's first
    word; `t` are the lines before it. Offsets and widths: `modexp_frame` and `MODEXP_FRAME_BYTES`
    (`layout/mod.rs:68-69`, `:110-127`). Printed twice (deployed lines 467–474 and 499–506). -/
def modexpFramePC (t : List Trivia) (p x : String) (rs : RegionName) (j s : Nat) : List PCode :=
  [.pre t (.store (padd (pv p) (ph 0x00)) rs j (ph 0x20)),
   .store (padd (pv p) (ph 0x20)) rs (j + 1) (ph 0x20),
   .store (padd (pv p) (ph 0x40)) rs (j + 2) (ph 0x20),
   .store (padd (pv p) (ph 0x60)) rs (j + 3) (pv x),
   .store (padd (pv p) (ph 0x80)) rs (j + 4) (.op2 .sub (pv "r") (pd 2)),
   .store (padd (pv p) (ph 0xa0)) rs (j + 5) (pv "r"),
   .callFlag s "ret" { addr := 0x05, inE := pv p, inR := rs, inI := j, inW := 6,
                       outE := pv p, outR := rs, outI := j, outW := 1 }]

/-- The path for one input (template lines 145–164): a frame at the start of the scratch, the call,
    and the answer stored over the input when the call succeeded. -/
def batchOnePC (b : BatchAt) : List PCode :=
  [.letE "x" (.load (pv "mptr_start") b.rd b.i),
   failLeavePC (.op1 .iszero (pv "x")),
   .pre [.blank] (.letE "single_scratch" (pv "scratch_mptr"))] ++
  modexpFramePC [] "single_scratch" "x" b.rs b.j b.s ++
  [.ifNZ (pv "ret")
     [.store (pv "mptr_start") b.rd b.i (.load (pv "single_scratch") b.rs b.j)] true,
   .leave]

/-- Round `t` of the forward pass: multiply input `t + 1` into `gp` and store the product as prefix
    `t`. -/
def batchFwdPC (b : BatchAt) (t : Nat) : List PCode :=
  [.assign "gp" (pmulmod (pv "gp") (.load (pv "mptr") b.rd (b.i + 1 + t)) (pv "r")),
   .store (pv "gp_mptr") b.rs (b.j + t) (pv "gp"),
   .assign "mptr" (padd (pv "mptr") (ph 0x20)),
   .assign "gp_mptr" (padd (pv "gp_mptr") (ph 0x20))]

/-- Round `t` of the backward pass: input `n - 1 - t`, with prefix `n - 3 - t`. -/
def batchBwdPC (b : BatchAt) (t : Nat) : List PCode :=
  let e := b.i + (b.n - 1) - t
  [.letE "inv" (pmulmod (pv "all_inv") (.load (pv "gp_mptr") b.rs (b.j + (b.fwd - 1) - t))
     (pv "r")),
   .assign "all_inv" (pmulmod (pv "all_inv") (.load (pv "mptr") b.rd e) (pv "r")),
   .store (pv "mptr") b.rd e (pv "inv"),
   .assign "mptr" (.op2 .sub (pv "mptr") (ph 0x20)),
   .assign "gp_mptr" (.op2 .sub (pv "gp_mptr") (ph 0x20))]

/-- **`batch_invert`**, annotated for the call site `b`, with the comments before it: those on the
    curve helpers, which the template prints first, and its own (deployed lines 427–525). -/
def batchInvertPF (b : BatchAt) : PFn where
  pre := [c' "---------- EC primitives (EIP-2537 wrappers) ----------", c' "",
          c' "These mirror the BN254 helpers but operate on 4-word G1",
          c' "points. They use planned memory windows above Solidity's",
          c' "reserved prefix; the streaming transcript buffer is no longer",
          c' "needed once all challenges are squeezed.", .blank,
          c' "Invert a contiguous run of Fr words in-place using Montgomery's",
          c' "batch inversion trick:", c' "  1. write prefix products to scratch;",
          c' "  2. invert the total product once with modexp;",
          c' "  3. walk backward to recover each individual inverse.", c' "",
          c' "The function returns a boolean instead of reverting so callers",
          c' "can combine it with other `success` plumbing until a section",
          c' "boundary decides whether to fail closed."]
  name := "batch_invert"
  params := ["success", "mptr_start", "mptr_end", "scratch_mptr", "r"]
  rets := ["ret"]
  body :=
    [.assign "ret" (pv "success"),
     .ifNZ (.op1 .iszero (pv "ret")) [.leave] true,
     .pre [c' "Memory ranges must be forward and word-aligned by",
           c' "construction; a reversed range is always a codegen error."]
       (failLeavePC (.op2 .lt (pv "mptr_end") (pv "mptr_start"))),
     .pre [.blank] (.letE "count_bytes" (.op2 .sub (pv "mptr_end") (pv "mptr_start"))),
     .pre [c' "Empty batch is valid and leaves memory untouched."]
       (.ifNZ (.op1 .iszero (pv "count_bytes")) [.leave] true),
     .pre [.blank, c' "Fast path for a single denominator: avoid prefix scratch and",
           c' "just run one modexp inverse in place."]
       (.ifNZ (.op2 .eq (pv "count_bytes") (ph 0x20)) (batchOnePC b) false),
     .pre [.blank, c' "Forward pass: scratch stores prefix products up to, but not",
           c' "including, the final element. `gp` becomes the total product."]
       (.letE "gp_mptr" (pv "scratch_mptr")),
     .letE "gp" (.load (pv "mptr_start") b.rd b.i),
     .letE "mptr" (padd (pv "mptr_start") (ph 0x20)),
     .forN b.fwd [] (.op2 .lt (pv "mptr") (.op2 .sub (pv "mptr_end") (ph 0x20)))
       (fun _ => []) (batchFwdPC b) .line,
     .assign "gp" (pmulmod (pv "gp") (.load (pv "mptr") b.rd (b.i + 1 + b.fwd)) (pv "r")),
     .pre [c' "A zero total product means at least one denominator was",
           c' "zero, so no batch inverse exists."]
       (failLeavePC (.op1 .iszero (pv "gp")))] ++
    modexpFramePC [.blank, c' "Invert the total product once."] "gp_mptr" "gp" b.rs
      (b.j + b.fwd) (b.s + 1) ++
    [.letE "all_inv" (.load (pv "gp_mptr") b.rs (b.j + b.fwd)),
     .pre [.blank, c' "Backward pass: derive each inverse from the inverted total",
           c' "product and the saved prefix products."]
       (.letE "first_mptr" (pv "mptr_start")),
     .letE "second_mptr" (padd (pv "first_mptr") (ph 0x20)),
     .assign "gp_mptr" (.op2 .sub (pv "gp_mptr") (ph 0x20)),
     .forN b.fwd [] (.op2 .lt (pv "second_mptr") (pv "mptr")) (fun _ => []) (batchBwdPC b) .line,
     .letE "inv_first" (pmulmod (pv "all_inv") (.load (pv "second_mptr") b.rd (b.i + 1))
       (pv "r")),
     .letE "inv_second" (pmulmod (pv "all_inv") (.load (pv "first_mptr") b.rd b.i) (pv "r")),
     .store (pv "first_mptr") b.rd b.i (pv "inv_first"),
     .store (pv "second_mptr") b.rd (b.i + 1) (pv "inv_second")]

/-- **The instance of `batch_invert` at the call site `b`**: its body, decorations dropped. This is
    what the call carries (`ACode.call`). It uses the call numbers `b.s` and `b.s + 1`. -/
def batchInvertI (b : BatchAt) : List ACode := toACodeL (batchInvertPF b).body

/-- **The helper-table entry does not depend on the call site.** For any two call sites the name,
    the parameters, the results and the printed body are the same: annotations are not printed. So
    a table with the entry of one site serves every call of the contract. It says nothing on
    whether the check accepts an instance. Used by the callers' check, which looks the helper up in
    one table (`Midfall.Ir.ACode.check`, `call`). -/
theorem batchInvertPF_sig (b b' : BatchAt) : (batchInvertPF b).sig = (batchInvertPF b').sig := rfl

end Midfall.Ir
