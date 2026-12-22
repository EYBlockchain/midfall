import Midfall.Proofs.Algebra.Stages.Opening.CallsWords

/-!
# Midfall.Proofs.Algebra.Stages.Opening.CallsOne: one multiplication, one addition, as statements

## Purpose
The blocks that build the points of the pairing (the last sub-block of the opening section, the
batching with the accumulator) use the curve precompiles in two forms only: a point times a scalar,
from five words, and the sum of two points, from eight words. This file gives the meaning of the two
statements on typed points. Layer: algebra (SPEC §10), part 1.

## Main definitions
None.

## Main statements
* `mulCall_sem`: a guarded call of `G1MSM` on one pair leaves the multiple of the point.
* `addCall_sem`: a guarded call of `G1ADD` leaves the sum.

## Proof strategy
`flagCall_point` with the answers `msm_answer` (one pair) and `add_answer`.

## Assumptions
`HonestPrecompiles`, `Eip2537.Holds` and `G1CodecLaws`, as hypotheses.

## Not covered
Calls that fail: they do not occur on typed points.

## References
`Midfall/Ir/Blocks/Opening/PairingInputs.lean` (`mulCall`, `addCall`);
`Midfall/Ir/Blocks/Pairing.lean` (`foldAccPC`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir (Ctx Oracle Precompiles Store Slot Vars PCallIO look)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

/-- **A guarded multiplication of one pair.**

    In words: `success` is 1, and the five input words hold the point `Q` and the scalar `s`. Then
    the statement ends with the same variables, the four output words hold `s · Q`, and no other
    slot has changed. Input and output may overlap: the input is read first.

    Hypotheses `ha`, `hi`, `ho`: the static data of the call are those of `G1MSM` on one pair. -/
theorem mulCall_sem (hP : HonestPrecompiles Pc product) (h : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv) (V : Vars) (σ : Store) (site : ℕ) (io : PCallIO)
    (ha : io.addr = 0x0c) (hi : io.inW = 5) (ho : io.outW = 4) (Q : G₁) (s : Fr r)
    (hV : look V "success" = some 1) (hQ : RepPt g1 io.inR io.inI Q σ)
    (hs : σ (.mem io.inR (io.inI + 4)) = wd s) :
    ∃ σ', (Midfall.Ir.flagCallIfPC "success" site io).toACode.sem C env (Oracle.ordinary Pc) V σ =
        .next V σ' ∧ RepPt g1 io.outR io.outI (gsmul s Q) σ' ∧
      ∀ k, ¬ regionW io.outR io.outI 4 k → σ' k = σ k := by
  have hans := msm_answer hP h hc [(Q, s)] (by simp) (fun j => σ (.mem io.inR (io.inI + j)))
    fun i q hq => by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ (Q, s) = q := by
        cases i with
        | zero => exact ⟨rfl, by simpa using hq⟩
        | succ i => simp at hq
      exact ⟨fun j hj => by simpa using hQ j hj, by simpa using hs⟩
  obtain ⟨σ', h1, h2, h3⟩ := flagCall_point (Pc := Pc) hc C env V σ site io ho (gsmul s Q) hV (by
    rw [ha, hi]
    simpa using hans)
  exact ⟨σ', by rw [← h1, semL_single], h2, h3⟩

/-- **A guarded addition.** As `mulCall_sem`: the eight input words hold the points `Q` and `R`, the
    four output words then hold the sum. -/
theorem addCall_sem (hP : HonestPrecompiles Pc product) (h : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv) (V : Vars) (σ : Store) (site : ℕ) (io : PCallIO)
    (ha : io.addr = 0x0b) (hi : io.inW = 8) (ho : io.outW = 4) (Q R : G₁)
    (hV : look V "success" = some 1) (hQ : RepPt g1 io.inR io.inI Q σ)
    (hR : RepPt g1 io.inR (io.inI + 4) R σ) :
    ∃ σ', (Midfall.Ir.flagCallIfPC "success" site io).toACode.sem C env (Oracle.ordinary Pc) V σ =
        .next V σ' ∧ RepPt g1 io.outR io.outI (Q * R) σ' ∧
      ∀ k, ¬ regionW io.outR io.outI 4 k → σ' k = σ k := by
  have hans := add_answer hP h hc Q R (fun j => σ (.mem io.inR (io.inI + j))) hQ fun j hj => by
    rw [← hR j hj, Nat.add_assoc]
  obtain ⟨σ', h1, h2, h3⟩ := flagCall_point (Pc := Pc) hc C env V σ site io ho (Q * R) hV (by
    rw [ha, hi]
    exact hans)
  exact ⟨σ', by rw [← h1, semL_single], h2, h3⟩

end

end Midfall.Proofs.Algebra.Stages
