import Midfall.Ir.Helpers

/-!
# Midfall.Ir.Blocks.Transcript.Reads: proof reads and challenge squeezes

## Purpose
The builders of the transcript family that read the proof and squeeze challenges, each written
once as a decorated code value (`PCode`) that is both printed and proved about (SPEC §9, "Text";
PLAN §3 decision 42), next to the erasures the proofs are about and the `rfl` lemmas that link
the two. One G1 read loop serves the advice, multiplicity, permutation, lookup-helper, trashcan
and quotient sections; one single G1 read serves the lookup accumulators, `f_com` and `pi`; one
scalar loop serves the evaluations and the `q_evals`. The acceptance triples of the G1 loop and
of the squeeze are in `Midfall.Proofs.Coverage.Blocks.Transcript`, their meanings in
`Midfall.Proofs.Algebra.Meaning.Transcript` (both stated at the advice loop's names and at a
named challenge constant). Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `g1ReadPC pre note dst wk r t a`: one G1 read: absorb the point at `proof_cptr`, copy it to
  `dst` (slots `r[a …]`), advance the walk `wk` if any, advance `proof_cptr`.
* `g1LoopPC pre wk r note n t0 a0`: `n` G1 reads in a loop, the walk `wk` over `r`; erased
  `g1LoopP wk r n t0 a0`, one iteration `g1BodyP`.
* `advLoopPC phase n t0 a0`: the advice loop of user phase `phase` (an instance of `g1LoopPC`).
* `frLoopPC chk spill n t0 e0`: `n` scalar reads, range-checked, absorbed, spilled when `spill`.
* `sqCallPC a tm w ic`: the call site `buf_len := squeeze_to(buf_len, a)`.
* `x3MaskPC cA ic`: the 128-bit mask of `x3`, with its comment.

For `phase = 1`, `n = 2`, at indentation 12, `advLoopPC` prints

```
// ---- User phase 1 ----
// Advice commitments for this phase are absorbed before the phase's
// challenge squeezes. The number of commitments and challenges is
// generated from the protocol plan.
for { let end := add(proof_cptr, 0x0100) }
    lt(proof_cptr, end)
    {} {
    buf_len := common_uncompressed_g1(buf_len, proof_cptr)
    // Store the commitment at its phase-ordered advice slot.
    calldatacopy(advice_walk, proof_cptr, 0x80)
    advice_walk := add(advice_walk, 0x80)
    proof_cptr := add(proof_cptr, 0x80)
}
```

(the template `TranscriptProofParser.yul:105-122`); the other loops print the same without the
inner comment, with their own walk. `g1ReadPC [] [] (pn "PI_MPTR" a) none …` prints

```
buf_len := common_uncompressed_g1(buf_len, proof_cptr)
calldatacopy(PI_MPTR, proof_cptr, 0x80)
proof_cptr := add(proof_cptr, 0x80)
```

`frLoopPC chk false 5 …` prints (with `chk` a comment line `c`)

```
for { let end := add(proof_cptr, 0xa0) }
    lt(proof_cptr, end)
    {} {
    let eval := calldataload(proof_cptr)
    // c
    if iszero(lt(eval, r)) { revert(0, 0) }
    buf_len := common_word(buf_len, eval)
    proof_cptr := add(proof_cptr, 0x20)
}
```

and with `spill` it adds `mstore(eval_buf, eval)` and `eval_buf := add(eval_buf, 0x20)` (with
their comments) before the absorb. `sqCallPC (pn "X4_MPTR" a) …` prints
`buf_len := squeeze_to(buf_len, X4_MPTR)`; `x3MaskPC` prints its nine comment lines and
`mstore(X3_MPTR, and(mload(X3_MPTR), 0xffffffffffffffffffffffffffffffff))`.

Slots of iteration `j` of a G1 loop (transcript words from `t0`, walk words from `a0`):

| Slot | Use | Meaning |
| --- | --- | --- |
| `tr[t0+4j … t0+4j+3]` | written by `common_uncompressed_g1` | the `j`-th point's 128 bytes |
| `r[a0+4j … a0+4j+3]` | written by `calldatacopy` | the same 128 bytes, for later use |

Loop invariant: before iteration `j`, `proof_cptr` and the walk have advanced by `128 j` bytes,
`buf_len` points at transcript word `t0 + 4j`, and the first `j` points have been absorbed and
copied. A scalar loop's iteration `j` writes `tr[t0+j]` and, when spilling, `evals[e0+j]`.

Slots of the squeeze call site: `tr[0 … w-1]` read by `keccak256`, `tr[0]` written (the
reseed), `ch[ic]` written (the challenge); `buf_len` becomes `TRANSCRIPT_MPTR + 32`.

## Main statements
* `g1LoopPC_toACode`, `advLoopPC_toACode`, `sqCallPC_toACode`: each builder, decorations
  dropped, is its erasure (`rfl`).

## Proof strategy
`rfl`.

## Assumptions
None.

## References
SPEC §9 ("Text"), §6 (block inventory, rows 10 and 11); template
`proofs/solidity-verifier/templates/partials/verifier/TranscriptProofParser.yul` (lines 105–122
the advice loop, 147–158, 177–188, 207–228, 247–258, 279–290 the other G1 loops and the
accumulator read, 312–331 and 377–389 the scalar loops, 344–350 and 400–406 the single reads,
355–366 the `x3` mask); deployed contract lines 992–1004, 1016–1023, 1170–1172, 1197–1205, 1210.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-! ### G1 reads -/

/-- **One G1 read**: absorb the point at `proof_cptr` into the transcript (words `t …`), copy it
    to `dst` (slots `r[a …]`), advance the walk `wk` by 128 bytes if there is one, advance
    `proof_cptr` by 128 bytes. `pre` is printed before the first line, `note` before the
    `calldatacopy`. Rust: `template_constants.g1_bytes` (`render/models.rs:33`) is the 128. -/
def g1ReadPC (pre note : List Trivia) (dst : PExpr) (wk : Option String) (r : RegionName)
    (t a : Nat) : List PCode :=
  [.pre pre (.call false ["buf_len"] "common_uncompressed_g1" [pv "buf_len", pv "proof_cptr"]
      (g1I t)),
   .pre note (.copyCd dst r a (pv "proof_cptr") 4 .hexEven)] ++
  (match wk with
   | some w => [.assign w (padd (pv w) (ph 0x80))]
   | none => []) ++
  [.assign "proof_cptr" (padd (pv "proof_cptr") (ph 0x80))]

/-- **A G1 read loop**: `n` points, the walk `wk` over region `r`, with `pre` before the loop and
    `note` before each `calldatacopy`; `t0` and `a0` are the first transcript and walk words.
    Rust: the section's `byte_len` (`abi/proof.rs:22`), printed with the `hex` filter. -/
def g1LoopPC (pre : List Trivia) (wk : String) (r : RegionName) (note : List Trivia)
    (n t0 a0 : Nat) : PCode :=
  .pre pre
    (.forN n [.letE "end" (padd (pv "proof_cptr") (ph (128 * n)))]
      (.op2 .lt (pv "proof_cptr") (pv "end")) (fun _ => [])
      (fun j => g1ReadPC [] note (pv wk) (some wk) r (t0 + 4 * j) (a0 + 4 * j)) .broken)

/-- Iteration `j` of a G1 read loop, erased: point `j` goes to transcript words `t0 + 4j …` and
    to the walk's words `r[a0 + 4j …]`. -/
def g1BodyP (wk : String) (r : RegionName) (t0 a0 j : Nat) : List ACode :=
  [.call false ["buf_len"] "common_uncompressed_g1" [av "buf_len",
      av "proof_cptr"] (g1I (t0 + 4 * j)),
   .copyCd (av wk) r (a0 + 4 * j) (av "proof_cptr") 4,
   .assign wk (aadd (av wk) (al 0x80)),
   .assign "proof_cptr" (aadd (av "proof_cptr") (al 0x80))]

/-- A G1 read loop, erased (`n` points; no post block). -/
def g1LoopP (wk : String) (r : RegionName) (n t0 a0 : Nat) : ACode :=
  .forN n [.letE "end" (aadd (av "proof_cptr") (al (128 * n)))]
    (.op2 .lt (av "proof_cptr") (av "end")) (fun _ => []) (g1BodyP wk r t0 a0)

/-- **The printed G1 loop is `g1LoopP`**, for every comment, walk, region, count and start. -/
theorem g1LoopPC_toACode (pre : List Trivia) (wk : String) (r : RegionName) (note : List Trivia)
    (n t0 a0 : Nat) : (g1LoopPC pre wk r note n t0 a0).toACode = g1LoopP wk r n t0 a0 := rfl

/-- The comment before the advice loop of user phase `phase` (1-based, the template's
    `loop.index`). -/
def phaseHdr (phase : Nat) : List Trivia :=
  [c' s!"---- User phase {phase} ----",
   c' "Advice commitments for this phase are absorbed before the phase's",
   c' "challenge squeezes. The number of commitments and challenges is",
   c' "generated from the protocol plan."]

/-- The advice loop of user phase `phase` (Rust: the phase's index and its commitment count `n`,
    `UserPhase::advice_bytes = 128 n`, `render/models.rs:360`), with its comments; `t0` and `a0`
    are the first transcript and advice words. The G1 loop with the walk `advice_walk` over the
    region `r`: `data` in the whole contract (`Midfall.Ir.Blocks.Regions`), `adv` in the slice. -/
def advLoopPC (phase n t0 a0 : Nat) (r : RegionName := "adv") : PCode :=
  g1LoopPC (phaseHdr phase) "advice_walk" r
    [c' "Store the commitment at its phase-ordered advice slot."] n t0 a0

/-- **The printed advice loop is the G1 loop at `advice_walk` and `adv`**, for every phase
    index, count and start words. -/
theorem advLoopPC_toACode (phase n t0 a0 : Nat) :
    (advLoopPC phase n t0 a0).toACode = g1LoopP "advice_walk" "adv" n t0 a0 := rfl

/-! ### Scalar reads -/

/-- Iteration body of a scalar loop: read the word at `proof_cptr`, revert unless it is below
    `r` (comment `chk` before the test), spill it to `ev[e]` when `spill`, absorb it at
    transcript word `t`, advance `proof_cptr` by 32 bytes. -/
def frBodyPC (chk : List Trivia) (spill : Bool) (t e : Nat) (ev : RegionName := "evals") :
    List PCode :=
  [.letE "eval" (.cd (pv "proof_cptr")),
   .pre chk (.ifNZ (.op1 .iszero (.op2 .lt (pv "eval") (pv "r"))) [.revert0] true)] ++
  (if spill then
    [.pre [c' "Spill for quotient numerator and PCS codegen."]
       (.store (pv "eval_buf") ev e (pv "eval")),
     .assign "eval_buf" (padd (pv "eval_buf") (ph 0x20))]
   else []) ++
  [.pre (if spill then [c' "Absorb the exact BE field word used by the native",
                        c' "Keccak transcript."] else [])
     (.call false ["buf_len"] "common_word" [pv "buf_len", pv "eval"] (cwI t)),
   .assign "proof_cptr" (padd (pv "proof_cptr") (ph 0x20))]

/-- **A scalar loop**: `n` proof scalars (Rust: the section's `byte_len = 32 n`,
    `abi/proof.rs:22`; `template_constants.word_bytes`, `render/models.rs:31`, is the 32), each
    range-checked, absorbed at transcript words `t0 …`, and spilled to `ev[e0 …]` (through
    `eval_buf`) when `spill`. The evaluation loop spills, the `q_eval` loop does not. -/
def frLoopPC (chk : List Trivia) (spill : Bool) (n t0 e0 : Nat) (ev : RegionName := "evals") :
    PCode :=
  .forN n [.letE "end" (padd (pv "proof_cptr") (ph (32 * n)))]
    (.op2 .lt (pv "proof_cptr") (pv "end")) (fun _ => [])
    (fun j => frBodyPC chk spill (t0 + j) (e0 + j) ev) .broken

/-! ### Challenges -/

/-- The squeeze call site `buf_len := squeeze_to(buf_len, a)`: absorb the transcript words
    `tr[0 … w-1]` (from `TRANSCRIPT_MPTR = tm`), store the challenge at `rc[ic]`, whose address
    is `a`: a named constant (`THETA_MPTR`) or, for a user-phase challenge,
    `add(CHALLENGE_MPTR, 32 k)`. Rust: the challenge's constant name or offset. -/
def sqCallPC (a : PExpr) (tm w ic : Nat) (rc : RegionName := "ch") : PCode :=
  .call false ["buf_len"] "squeeze_to" [pv "buf_len", a] (squeezeI tm w rc ic)

/-- **The printed squeeze call site, decorations dropped.** -/
theorem sqCallPC_toACode (a : PExpr) (tm w ic : Nat) :
    (sqCallPC a tm w ic).toACode =
      .call false ["buf_len"] "squeeze_to" [av "buf_len", a.toAExpr] (squeezeI tm w "ch" ic) :=
  rfl

/-- The 128-bit mask of `x3` right after its squeeze, with the template's comment: `x3` is
    `rc[ic]`, at the constant `X3_MPTR` of value `cA`. Printed only when the Rust switch
    `truncated_challenges` (`render/models.rs:517`) is on. -/
def x3MaskPC (cA ic : Nat) (rc : RegionName := "ch") : PCode :=
  .pre [c' "truncated-challenges mirrors midnight-proofs",
        c' "proofs/src/poly/kzg/mod.rs:",
        c' "  - x3 is the f_com evaluation point and is truncated",
        c' "    immediately after squeeze.",
        c' "  - x1 and x4 remain full squeezed Fr words, but later PCS",
        c' "    batching stores truncate(x1^i) and truncate(x4^i) while",
        c' "    keeping the internal power accumulators full precision.",
        c' "This direct x3 mask is therefore one part of the PCS truncation",
        c' "rule, not the only truncated value used by the verifier."]
    (.store (pn "X3_MPTR" cA) rc ic
      (.op2 .and (.load (pn "X3_MPTR" cA) rc ic) (ph mask128)))

end Midfall.Ir
