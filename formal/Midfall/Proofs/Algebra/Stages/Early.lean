import Midfall.Proofs.Algebra.Stages.Transcript
import Midfall.Reference.AccumulatorVerdict

/-!
# Midfall.Proofs.Algebra.Stages.Early: the accumulator's check and the Lagrange block, typed

## Purpose
Two stages of the chain (`StageFns.acc` and `StageFns.lagrange`), as total functions on field
elements and points. The first is the check of the public accumulator that the contract makes
before the transcript (`Midfall.Ir.accPrecheckPC`, template `VkLoading.yul:117-131` and
`AccumulatorHelpers.yul`). The second is the block of the Lagrange values and of the evaluation of
the public inputs (`Midfall.Ir.lagrangePC`, template `Lagrange.yul`). Groups W1 and W3 of
docs/STAGES.md compare the code with them; groups V3 and V2 compare them with the Reference.
Layer: algebra (SPEC §10), parts 1 and 2.

## Main definitions
* `accTailBasesT`: the bases of the scalars after the accumulator, in the order of the plan.
* `accT`: **the accumulator's early check**: the two points left at `ACC_LHS_MPTR` and
  `ACC_RHS_MPTR`, `some none` without an accumulator, `none` when the contract rejects.
* `rowRootT`, `lagValueT`: the root of a table entry and its Lagrange value.
* `lagrangeT`: **the Lagrange block**: the five values that later sections read, `none` when the
  evaluation challenge is in the domain.

## Main statements
None here. The statements about the code: `acc_refines` (`Stages/Accumulator/Refines.lean`) and
`lagrange_refines` (`Stages/Lagrange/Refines.lean`). The comparisons with the Reference:
`accT_none`, `accT_some`, `accT_check` (`Stages/Entry/Accumulator.lean`) and `lagrange_none`,
`lagrange_values` (`Stages/Entry/Lagrange.lean`).
`earlyKats_ok` checks `lagrangeT`'s formulas on a small field.

## Proof strategy
Not applicable.

## Assumptions
None in the definitions. What the code needs for them to be its values:
* the Lagrange block needs at least two rows below the last one (`2 ≤ numNegLagranges`); with one,
  the code's sum of the blinding rows reads the value of row 0. It holds for every plan, by the
  definition of `ConstraintSystem.blindingFactors`, which is at least 6;
* the accumulator's code is annotated for a tail without zero scalars, so `acc_refines` is for plans
  without a tail (`Plan.accTail = 0`). The generator refuses the others (`Generated.tail`,
  `Stages/Entry/Checks.lean`). `accT` itself is defined for both.

## Not covered
The word level, and the third use of the accumulator (the batching before the pairing,
`batchT` in `Midfall.Proofs.Algebra.Stages.Compare`).

## References
Templates `templates/partials/verifier/AccumulatorHelpers.yul` (whole file),
`VkLoading.yul:117-131`, `Lagrange.yul`; Rust `circuits/src/verifier/accumulator.rs:139-149`,
`proofs/src/plonk/mod.rs:488-515`, `proofs/src/plonk/verifier.rs:345-374`.
docs/contract-improvements.md, F5 and B5.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering

/-! ### The accumulator's early check -/

section Accumulator
variable {q : ℕ} [Fact (Nat.Prime q)] {G : Type}

/-- **The bases of the scalars after the accumulator**, in the order of `Plan.accBases`: the
    generator, whose scalar the contract negates, then the fixed and the permutation commitments,
    each in the order of their numbers as text. The first component says whether the scalar is
    negated. Empty when the plan has no tail.

    `gen` is the generator of `G₁` that the key contract holds (`AdmissiblePairing.g₁`, by
    `Decodes.g1Base`). -/
def accTailBasesT [One G] (gen : G) (p : Midfall.Gen.Plan) (vk : VerifyingKey (Fr q) G) :
    List (Bool × G) :=
  if p.accTail = 0 then [] else
  [(true, gen)] ++
  (Midfall.Gen.Plan.textOrder p.protocol.fixedColumns).map
    (fun i => (false, vk.fixedCommitments.getD i 1)) ++
  (Midfall.Gen.Plan.textOrder p.protocol.permColumns).map
    fun i => (false, vk.permutation.commitments.getD i 1)

/-- **The accumulator's early check** (stage 1).

    * Without an accumulator in the configuration: `some none`.
    * Point pair, at offset `o`: the left point from the words `o … o+3`, the right one from
      `o+4 … o+7`. The contract multiplies each by 1, so the points are the results.
    * Point and scalar: each side is four coordinate words, a flag and a scalar. The left result is
      the left point times its scalar; the right one is the right point times its scalar plus the
      tail: each scalar after the accumulator times its base (`accTailBasesT`).

    `none` is a rejection: a coordinate word with a bit above its limbs, a coordinate not below the
    modulus, the pair `(0, 0)` where a point must be, a flag that is not 0 or 1, or a pair of
    coordinates that the multiplication precompile refuses. The point and side readers are the
    Reference's (`accPoint`, `accSideA`): the contract reads the same words in the same way.

    Where this differs from `Reference.readAcc`: that one also asks for the number of public inputs
    that the encoding needs. The contract does not check it here, because the generator did
    (`PlanError.accumulator`) and the calldata's shape has been checked before. The results here
    are the two points; `readAcc` returns the multiplications that give them. -/
def accT [Group G] [PrimeOrderWith G q] [Module (ZMod q) (Additive G)] (g1 : G1Codec G) (gen : G)
    (p : Midfall.Gen.Plan) (vk : VerifyingKey (Fr q) G) (inst : Array (Fr q)) :
    Option (Option (G × G)) :=
  match p.input.config.accumulator with
  | none => some none
  | some e =>
    let o := e.offset
    let point (i : ℕ) := accPoint g1 (accWord inst i) (accWord inst (i + 1)) (accWord inst (i + 2))
      (accWord inst (i + 3))
    match e.kind with
    | .pointPair =>
      match point o, point (o + 4) with
      | some L, some R => some (some (L, R))
      | _, _ => none
    | .pointAndScalar =>
      match accSideA g1 inst o, accSideA g1 inst (o + 6) with
      | some (PL, sL), some (PR, sR) =>
        let tail := (accTailBasesT gen p vk).zipIdx.map fun b =>
          let s := inst.getD (o + 12 + b.2) 0
          (if b.1.1 then -s else s, b.1.2)
        some (some (gsmul sL PL,
          msmSpecific (sR :: tail.map Prod.fst).toArray (PR :: tail.map Prod.snd).toArray))
      | _, _ => none

end Accumulator

/-! ### The Lagrange block -/

section Lagrange
variable {F : Type} [Field F]

/-- **The root of entry `e` of the table**: `ω^(e - l)`, computed as the code does, from `ω^(-l)`
    by multiplications with `ω`. Entry `l` is row 0, the entries before it the last `l` rows. -/
def rowRootT (omega omegaInv : F) (l e : ℕ) : F := omegaInv ^ l * omega ^ e

/-- **The Lagrange value of a row at `x`**, for the root `w` of the row and a domain of `2^k` rows:
    `(x^n - 1) · n⁻¹ · w / (x - w)`. -/
def lagValueT (k : ℕ) (x w : F) : F := (x ^ 2 ^ k - 1) * ((2 ^ k : ℕ) : F)⁻¹ * ((x - w)⁻¹ * w)

/-- **The Lagrange block on numbers**: `k` the logarithm of the number of rows, `l` the number of
    rows at the end that are not usable, plus one, `x` the evaluation challenge, `inst` the public
    inputs. `none` when `x^n = 1`: then a denominator, or the last input of the batch inversion
    `x^n - 1`, is 0 and the code's test of `success` rejects.

    `lLast` is the value of the last usable row (entry 0), `lBlind` the sum over the rows after it
    (entries `1 … l-1`), `l0` the value of row 0 (entry `l`), `instEval` the public inputs times the
    values of rows `0, 1, …`. -/
def lagrangeValuesT [DecidableEq F] (k l : ℕ) (omega omegaInv x : F) (inst : List F) :
    Option (Lagr F) :=
  if x ^ 2 ^ k = 1 then none else
  let v := fun e => lagValueT k x (rowRootT omega omegaInv l e)
  some
    { xn := x ^ 2 ^ k
      l0 := v l
      lLast := v 0
      lBlind := ((List.range (l - 1)).map fun j => v (1 + j)).sum
      instEval := (inst.zipIdx.map fun a => v (l + a.2) * a.1).sum }

end Lagrange

/-- **The Lagrange block** (stage 3), with the numbers of the plan and the roots of the key's
    domain.

    `x = 0` needs no case: `0^n = 0`, so the block goes on, and the denominators are `-ω^i`, which
    are not 0; every Lagrange value is then `n⁻¹`. -/
def lagrangeT {q : ℕ} [Fact (Nat.Prime q)] {G : Type} (p : Midfall.Gen.Plan)
    (vk : VerifyingKey (Fr q) G) (inst : Array (Fr q)) (rd : Reads (Fr q) G) :
    Option (Lagr (Fr q)) :=
  lagrangeValuesT p.lagrange.k p.lagrange.numNegLagranges vk.domain.omega vk.domain.omegaInv rd.x
    inst.toList

/-! ### Known values -/

section Kats

/-- The small field of the known values. -/
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Over the field with 17 elements and the domain of the 4 powers of 13, with `l = 3`: at `x = 5`
    and at `x = 0` the values are those of the Reference's `lIRange` on the same rows (`l = 3` rows
    up to row -1, then rows 0 and 1), and at the root `x = 13` there is no value. The weights are
    `n⁻¹ = 13`. -/
def earlyKats_ok : Bool :=
  let d : EvaluationDomain (Fr 17) := peDom
  let agree (x : Fr 17) : Bool :=
    match lagrangeValuesT 2 3 13 4 x [3, 5] with
    | none => x ^ 4 = 1
    | some v =>
      let r := d.lIRange x (x ^ 4) [-3, -2, -1, 0, 1]
      x ^ 4 ≠ 1 && v.xn == x ^ 4 && v.lLast == r.getD 0 0 && v.lBlind == r.getD 1 0 + r.getD 2 0 &&
        v.l0 == r.getD 3 0 && v.instEval == 3 * r.getD 3 0 + 5 * r.getD 4 0
  (List.range 17).all fun x => agree ((x : ℕ) : Fr 17)

#guard earlyKats_ok
#guard (lagrangeValuesT (F := Fr 17) 2 3 13 4 13 [3, 5]).isNone
#guard (lagrangeValuesT (F := Fr 17) 2 3 13 4 0 [3, 5]).map (·.l0) == some 13

end Kats

end Midfall.Proofs.Algebra.Stages
