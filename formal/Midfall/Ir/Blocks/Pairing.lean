import Midfall.Ir.Blocks.Regions
import Midfall.Ir.Blocks.VkLoad

/-!
# Midfall.Ir.Blocks.Pairing: the final pairing and the accumulator's batching

## Purpose
The end of the verification: the helper `ec_pairing`, the block that folds the public accumulator
into the verifier's own pairing equation, and the call of the helper. Each is written once as a
decorated value, printed and checked. Layer 2 (`Ir`) of SPEC §5.3.

## What it computes
Write `A`, `B` for the points at `PAIRING_RHS_MPTR` and `PAIRING_LHS_MPTR` (the opening's right and
left sides), `A'`, `B'` for the accumulator's (`ACC_RHS_MPTR`, `ACC_LHS_MPTR`), `r` for the scalar
field's order.

* `alpha := keccak256(tag ‖ A ‖ B ‖ A' ‖ B') mod r`, and 1 if that is 0; the hash reads 17 words.
* `A := A + alpha · A'` and `B := B + alpha · B'`, each by a multi-scalar multiplication of one pair
  (precompile `0x0c`) and an addition (`0x0b`). A call is made only if no earlier one failed.
* If `success` is 0, revert.
* `ec_pairing`: revert unless `e(A, [1]₂) · e(B, -[s]₂) = 1` (precompile `0x0f`, two pairs).

| Slot | Use | Meaning |
| --- | --- | --- |
| `data[PAIRING_RHS_MPTR …]`, `data[PAIRING_LHS_MPTR …]`, 4 words each | read, written | `A`, `B` |
| `data[ACC_RHS_MPTR …]`, `data[ACC_LHS_MPTR …]`, 4 words each | read | `A'`, `B'` |
| `bat[b … b+16]` (from `batch_ptr`) | written, hashed | the tag, then `A`, `B`, `A'`, `B'` |
| `bat[b … b+7]` | written, read, written by the calls | the inputs of the four calls; each product
  is written over its input |
| `pair[f … f+23]` (from `scratch`) | written, read | `A`, `[1]₂`, `B`, `-[s]₂` |
| `pair[f]` | written by the pairing call, read | 1 if the equation holds |
| `vk[16 … 31]` | read | `[1]₂`, `-[s]₂`, 8 words each |

`b = lowIx TRANSCRIPT_MPTR batch_ptr` (4 in the deployed contract), `f = lowIx TRANSCRIPT_MPTR
scratch` (20).

## Main definitions
* `G1Slot`: a named slot of four words that holds a point; `accLhsSlot`, `accRhsSlot`,
  `pairingLhsSlot`, `pairingRhsSlot`.
* `PairingPlan`: the addresses these pieces are generated from.
* `ecPairingPF`: the helper. `ecPairingI`: its instance at a call site.
* `foldAccPC`: `P := P + alpha · P'` for one side. `accBatchPC`: the batching block.
* `finalPairingPC`: the batching (with an accumulator), the test of `success`, the final call.
* `returnGap`: the lines between the final pairing and the return.

## Main statements
* `ecPairingPF_sig`: the helper-table entry of `ec_pairing` is the same for every call site.

## Proof strategy
`rfl`: dropping annotations computes.

## Assumptions
None. The points are not checked here: the opening's points and the accumulator's went through
precompile calls that check them.

Not covered: the two gas checkpoints (`self.gas_checkpoints`, a diagnostic option).

## References
Template `proofs/solidity-verifier/templates/partials/verifier/FinalPairing.yul` (whole file) and
`AssemblyHelpers.yul:211-232`; constants `src/lowering/layout/mod.rs:88-107`, `:141-161`; slots
`ThetaSlot`, `VkHeaderSlot` (same file, `:215-249`, `:486-544`). Deployed contract lines 526–548 and
3412–3488. `Midfall.Examples.ExcA` proves the same code, with the return, correct in both failure
worlds. The tag is 29 bytes with three zero bytes in front (`docs/contract-improvements.md`, F6);
the frames are at fixed low addresses (H1 and H2 of `docs/generator-inventory.md`).
-/
set_option autoImplicit false

namespace Midfall.Ir

/-! ### Points in named slots -/

/-- **A named slot of four words of `data` that holds a G1 point** (`x_hi, x_lo, y_hi, y_lo`). -/
structure G1Slot where
  /-- The Solidity constant that names it. -/
  name : String
  /-- The constant's value, the address of the first word. -/
  addr : Nat
  /-- The index in `data` of the first word. -/
  ix : Nat

/-- The slot `w` words after `THETA_MPTR` (`ThetaSlot`, `layout/mod.rs:489-544`); `d` is
    `CHALLENGE_MPTR`, `t` is `THETA_MPTR`. -/
def thetaG1 (d t : Nat) (name : String) (w : Nat) : G1Slot :=
  ⟨name, t + 32 * w, dataIx d (t + 32 * w)⟩

/-- `ACC_LHS_MPTR` (`ThetaSlot::AccLhs`). -/
def accLhsSlot (d t : Nat) : G1Slot := thetaG1 d t "ACC_LHS_MPTR" 18
/-- `ACC_RHS_MPTR` (`ThetaSlot::AccRhs`). -/
def accRhsSlot (d t : Nat) : G1Slot := thetaG1 d t "ACC_RHS_MPTR" 22
/-- `PAIRING_LHS_MPTR` (`ThetaSlot::PairingLhs`). -/
def pairingLhsSlot (d t : Nat) : G1Slot := thetaG1 d t "PAIRING_LHS_MPTR" 44
/-- `PAIRING_RHS_MPTR` (`ThetaSlot::PairingRhs`). -/
def pairingRhsSlot (d t : Nat) : G1Slot := thetaG1 d t "PAIRING_RHS_MPTR" 48

/-- The slot's address, as printed. -/
def G1Slot.e (g : G1Slot) : PExpr := pn g.name g.addr

/-- `mcopy(dst, slot, 0x80)`: the point to the words `r[i … i+3]`. `k` and `f` are the extra spaces
    before the second argument and before the length, for the copies printed in columns. -/
def G1Slot.copyTo (g : G1Slot) (dst : PExpr) (r : RegionName) (i : Nat) (k f : Nat := 0) : PCode :=
  .copyM dst r i (if k = 0 then g.e else .pad k g.e) "data" g.ix 4
    (if f = 0 then .hexEven else .pad f .hexEven)

/-! ### The plan -/

/-- **What the final pairing is generated from**: addresses only. -/
structure PairingPlan where
  /-- Rust `memory.transcript_mptr` (`layout/memory.rs:427`): `TRANSCRIPT_MPTR`, the address of word
      0 of the regions `bat` and `pair`. -/
  lowMptr : Nat
  /-- Rust `memory.final_pairing_scratch_mptr` (`layout/memory.rs:502`): `ec_pairing`'s frame. -/
  framePtr : Nat
  /-- Rust `memory.accumulator_pairing_batch_mptr` (`layout/memory.rs:500`): the batching's
      frame. -/
  batchPtr : Nat
  /-- Rust `memory.vk_mptr` (`layout/memory.rs:435`): `VK_MPTR`. -/
  vkMptr : Nat
  /-- Rust `challenge_mptr` (`render/models.rs:446`): `CHALLENGE_MPTR`, the address of `data[0]`. -/
  challengeMptr : Nat
  /-- Rust `theta_mptr` (`render/models.rs:447`): `THETA_MPTR`. -/
  thetaMptr : Nat
  deriving Repr

/-! ### `ec_pairing` -/

/-- **`ec_pairing`**, annotated for the points at `data[il …]` (`lhs_mptr`) and `data[ir …]`
    (`rhs_mptr`), with the comment before it (deployed lines 526–548). Its precompile call is site
    `s`: it uses one number. The names `lhs`, `rhs` are the helper's; the caller passes the right
    side first (see the comment printed at the call). -/
def ecPairingPF (P : PairingPlan) (il ir s : Nat) : PFn where
  pre := [.blank, c' "Final EIP-2537 pairing wrapper. `lhs_mptr` and `rhs_mptr` are",
          c' "4-word G1 slots; G2 bases are loaded from the pinned VK payload."]
  name := "ec_pairing"
  params := ["success", "lhs_mptr", "rhs_mptr"]
  rets := ["ret"]
  body :=
    let f := lowIx P.lowMptr P.framePtr
    let at' (k : Nat) : PExpr := padd (pv "scratch") (pm k)
    [.assign "ret" (pv "success"),
     .ifNZ (.op1 .iszero (pv "ret")) [.leave] true,
     .pre [c' "Lay out two (G1, G2) pairs at scratch..scratch+0x300:",
           c' "  [lhs_g1 (0x80) | G2_BASE (0x100) | rhs_g1 (0x80) | NEG_S_G2_BASE (0x100)]",
           c' "Cancun MCOPY (3 + 3·words gas) replaces what used to",
           c' "be a 4-step mstore chain for each G1 (~60 gas) and an",
           c' "8-iter mstore loop for each G2 (~240 gas). Net saving",
           c' "here is ~500 gas per ec_pairing call."]
       (.letE "scratch" (ph P.framePtr)),
     .copyM (pv "scratch") "pair" f (.pad 13 (pv "lhs_mptr")) "data" il 4 (.pad 16 .hexMin),
     .copyM (at' 0x80) "pair" (f + 4) (.pad 2 (pn "G2_BASE_MPTR" (P.vkMptr + 32 * 16))) "vk" 16 8
       (.pad 12 .hexMin),
     .copyM (at' 0x180) "pair" (f + 12) (.pad 1 (pv "rhs_mptr")) "data" ir 4 (.pad 16 .hexMin),
     .copyM (at' 0x200) "pair" (f + 16) (.pad 1 (pn "NEG_S_G2_BASE_MPTR" (P.vkMptr + 32 * 24)))
       "vk" 24 8 (.pad 6 .hexMin),
     .callFlag s "ret" { addr := 0x0f, inE := pv "scratch", inR := "pair", inI := f, inW := 24,
                         outE := pv "scratch", outR := "pair", outI := f, outW := 1 },
     .assign "ret" (.op2 .and (pv "ret") (.load (pv "scratch") "pair" f)),
     .ifNZ (.op1 .iszero (pv "ret")) [.revert0] true,
     .assign "ret" (pd 1)]

/-- The instance of `ec_pairing` at a call site: its body, decorations dropped. -/
def ecPairingI (P : PairingPlan) (il ir s : Nat) : List ACode :=
  toACodeL (ecPairingPF P il ir s).body

/-- **The helper-table entry of `ec_pairing` does not depend on the call site**: for one plan, the
    printed function is the same whatever the slots of its arguments and the call's number. Used by
    the callers' check, which has one table. It says nothing on whether an instance is accepted. -/
theorem ecPairingPF_sig (P : PairingPlan) (il ir s il' ir' s' : Nat) :
    (ecPairingPF P il ir s).sig = (ecPairingPF P il' ir' s').sig := rfl

/-! ### The batching -/

/-- The domain tag of the batching hash, ASCII `pairing-batch-acc-kzg` and eight zero bytes
    (`PAIRING_BATCH_DOMAIN_TAG_HEX`, `layout/mod.rs:149-150`). A constant of the protocol, the same
    for every circuit. -/
def pairingBatchTag : Nat := 0x70616972696e672d62617463682d6163632d6b7a670000000000000000

/-- **One side of the batching**: `P := P + alpha · P'` (template lines 30–43 and 45–57), the
    point `P` at `kzg`, `P'` at `acc`. The point `P'` and `alpha` are the pair of a multiplication
    whose product goes over them; `P` goes after it, and the sum to `P`'s slot. `b` is the frame's
    index in `bat`. It uses the call numbers `s` and `s + 1`. -/
def foldAccPC (b : Nat) (kzg acc : G1Slot) (t : List Trivia) (s : Nat) : List PCode :=
  let p := pv "batch_ptr"
  let mid := padd p (ph 0x80)
  [.pre t (acc.copyTo p "bat" b),
   .store mid "bat" (b + 4) (pv "acc_pair_alpha"),
   flagCallIfPC "success" s { addr := 0x0c, inE := p, inR := "bat", inI := b, inW := 5,
                              outE := p, outR := "bat", outI := b, outW := 4 },
   kzg.copyTo mid "bat" (b + 4),
   flagCallIfPC "success" (s + 1) { addr := 0x0b, inE := p, inR := "bat", inI := b, inW := 8,
                                    outE := kzg.e, outR := "data", outI := kzg.ix, outW := 4 }]

/-- **The batching block** (template lines 15–58). It uses four call numbers, from `s`. -/
def accBatchPC (P : PairingPlan) (s : Nat) : PCode :=
  let b := lowIx P.lowMptr P.batchPtr
  let accL := accLhsSlot P.challengeMptr P.thetaMptr
  let accR := accRhsSlot P.challengeMptr P.thetaMptr
  let kzgL := pairingLhsSlot P.challengeMptr P.thetaMptr
  let kzgR := pairingRhsSlot P.challengeMptr P.thetaMptr
  let at' (k : Nat) : PExpr := padd (pv "batch_ptr") (ph k)
  .block <|
    [.letE "batch_ptr" (ph P.batchPtr),
     .pre [.blank, c' "Domain || KZG rhs/lhs || accumulator rhs/lhs."]
       (.store (pv "batch_ptr") "bat" b (ph pairingBatchTag)),
     kzgR.copyTo (at' 0x20) "bat" (b + 1) 1,
     kzgL.copyTo (at' 0xa0) "bat" (b + 5) 1,
     accR.copyTo (at' 0x120) "bat" (b + 9) 0 4,
     accL.copyTo (at' 0x1a0) "bat" (b + 13) 0 4,
     .pre [c' "alpha is Fiat-Shamir over the fully materialized pairing",
           c' "inputs. Replace the negligible zero draw with one so the",
           c' "accumulator equation cannot be accidentally dropped."]
       (.letE "acc_pair_alpha"
         (.op2 .mod (.keccak (pv "batch_ptr") (ph 0x220) "bat" b 17) (pv "r"))),
     .ifNZ (.op1 .iszero (pv "acc_pair_alpha")) [.assign "acc_pair_alpha" (pd 1)] true] ++
    foldAccPC b kzgR accR
      [.blank, c' "PAIRING_RHS_MPTR += alpha * ACC_RHS_MPTR.",
       c' "First compute alpha * ACC_RHS with a one-pair G1MSM, then",
       c' "add it into the KZG RHS point."] s ++
    foldAccPC b kzgL accL
      [.blank, c' "PAIRING_LHS_MPTR += alpha * ACC_LHS_MPTR.",
       c' "Mirror the same randomized batching on the KZG LHS point."] (s + 2)

/-! ### The final pairing -/

/-- The comment on the batching. The template prints it with or without an accumulator. -/
def accBatchNote : List Trivia :=
  [.blank, .shifted 4 "Batch the prevalidated public IVC accumulator pairing equation",
   c' "into the final KZG pairing.", c' "",
   c' "We do not simply multiply the two pairing equations together:",
   c' "two bad equations could cancel. Instead, after all four G1",
   c' "pairing inputs are fixed, derive a verifier-local randomizer",
   c' "alpha and check:", c' "",
   c' "  e(kzg_rhs + alpha * acc_rhs, G2_BASE)",
   c' "* e(kzg_lhs + alpha * acc_lhs, NEG_S_G2_BASE) == 1", c' "",
   c' "If either original equation is bad, this combined equation",
   c' "holds for at most one alpha in Fr."]

/-- The comment on the final call. -/
def finalPairingNote : List Trivia :=
  [.blank, c' "The Yul `ec_pairing` helper checks",
   c' "  e(arg0, G2_BASE) * e(arg1, NEG_S_G2_BASE) == 1",
   c' "i.e.  e(arg0, [1]_2) = e(arg1, [s]_2).", c' "",
   c' "The KZG pairing identity is",
   c' "  e(final_com - v*G + x3*pi, [1]_2) = e(pi, [s]_2),",
   c' "so arg0 must be (final_com - v*G + x3*pi) and arg1 must be",
   c' "pi. The PAIRING_*_MPTR slots store",
   c' "  PAIRING_LHS_MPTR := pi",
   c' "  PAIRING_RHS_MPTR := final_com - v*G + x3*pi",
   c' "-- the historical \"LHS\"/\"RHS\" naming follows the dual MSM",
   c' "accumulator (left = pi, right = combined) and *not* the",
   c' "pairing argument order. Pass them swapped to ec_pairing."]

/-- **The final pairing**: with an accumulator (Rust `expected_has_accumulator`), the batching; then
    the test of `success`, and `success := ec_pairing(success, PAIRING_RHS_MPTR, PAIRING_LHS_MPTR)`
    (deployed lines 3412–3485). It uses five call numbers from `s` with an accumulator, one
    without. -/
def finalPairingPC (P : PairingPlan) (hasAcc : Bool) (s : Nat) : List PCode :=
  let lhs := pairingLhsSlot P.challengeMptr P.thetaMptr
  let rhs := pairingRhsSlot P.challengeMptr P.thetaMptr
  let call (n : Nat) : PCode :=
    .call false ["success"] "ec_pairing" [pv "success", rhs.e, lhs.e] (ecPairingI P rhs.ix lhs.ix n)
  if hasAcc then
    [.pre accBatchNote (accBatchPC P s), .pre finalPairingNote requireSuccess, call (s + 4)]
  else [.pre (accBatchNote ++ finalPairingNote) requireSuccess, call s]

/-- The lines between the final call and the return (deployed lines 3486–3488): the blank lines
    around the next include tag, which has four spaces before it and whose partial prints its first
    lines only in trace builds. To be put before `finalPC`'s first statement. -/
def returnGap : List Trivia := [.blank, .spaces 4, .blank]

end Midfall.Ir
