import Midfall.Proofs.Algebra.Stages.Garbage.Middle
import Midfall.Proofs.Algebra.Stages.Garbage.MsmPoints
import Midfall.Proofs.Algebra.Stages.Garbage.Success

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.PairingPoints: the multiplication by `x3` takes `pi`

## Purpose
`pi`, the last point of the proof, is not among the pairs of the last multiplication. The sub-block
that computes the pairing's points multiplies it by `x3` with `G1MSM`, and that call checks it.
Layer: algebra (SPEC §10), part 1, group W0 of docs/STAGES.md.

## Main definitions
* `beforePiPC S site`: the sub-block up to the copy of `pi` into the frame.

## Main statements
* `pairingInputs_cut`: the sub-block, cut around its second multiplication.
* `pairingInputs_takes`: **the multiplication by `x3` takes `pi`.**

## Proof strategy
The run is cut before the copy of `pi` and after the call. Going back from the end, `success` is
not 0 after the call, so the call was made and answered, and its input had a point
(`msm_points`, one pair). The input's first four words are the copy of the slot of `pi`, and
nothing before the copy writes that slot.

## Assumptions
`HonestPrecompiles` and `Eip2537.Holds`, as hypotheses.

## Not covered
The other points of the sub-block: they are the contract's own.

## References
`Ir/Blocks/Opening/PairingInputs.lean`;
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:1706-1770`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir (ACode PCode Res Ctx Oracle Precompiles Store Vars semL toACodeL toACodeL_append
  OpeningSchedule OpeningWord copyPt assignsL)
open Midfall.Gen (Plan)

/-! ### The cut -/

/-- **The sub-block up to the copy of `pi`**: `pi` copied to the pairing's left point, `-v · G`
    computed, `final_com` added. -/
def beforePiPC (S : OpeningSchedule) (site : ℕ) : List PCode := (S.pairingInputsPC site).take 6

/-- The copy of `pi` into the frame and the store of `x3`. -/
def piFramePC (S : OpeningSchedule) : List PCode :=
  [copyPt (S.lowAdr 4) "pcs" 4 (S.adr .pi) ("data", S.ix .pi),
   .store (S.lowAdr 8) "pcs" 8 (S.ld .x3)]

/-- **The sub-block, cut around its second multiplication.** -/
theorem pairingInputs_cut (S : OpeningSchedule) (site : ℕ) : S.pairingInputsPC site =
    beforePiPC S site ++ (piFramePC S ++ ([S.mulCall (site + 2) 4] ++ [S.addCall (site + 3),
      copyPt (S.adr .pairingRhs) "data" (S.ix .pairingRhs) (S.lowAdr 0) ("pcs", 0)])) := rfl

section Runs
variable {C : Ctx} {env : ExecEnv} {Pc : Precompiles}

/-- The part before the copy has two guarded calls and nothing else that names `success`. -/
theorem beforePi_backward (S : OpeningSchedule) (site : ℕ) :
    Backward C env Pc (toACodeL (beforePiPC S site)) := by
  simp only [beforePiPC, OpeningSchedule.pairingInputsPC, List.take_succ_cons, List.take_zero,
    toACodeL, copyPt]
  refine .cons (by simp [PCode.toACode, ACode.assigns]) ?_
  refine .cons (by simp [PCode.toACode, ACode.assigns]) ?_
  refine .cons (by simp [PCode.toACode, ACode.assigns]) (.flag_cons _ _ ?_)
  exact .cons (by simp [PCode.toACode, ACode.assigns]) (.flag_cons _ _ .nil)

/-- The part before the copy writes `data` from the pairing's left point on. -/
theorem beforePi_only (p : Plan) (site : ℕ) :
    Only (fun i => p.layout.userChallenges + 44 ≤ i) (beforePiPC p.opening site) := by
  have h : ∀ j < 4, p.layout.userChallenges + 44 ≤ p.opening.ix .pairingLhs + j := fun j _ => by
    rw [openIx_word]; simp only [OpeningWord.entry]; omega
  simp only [beforePiPC, OpeningSchedule.pairingInputsPC, List.take_succ_cons, List.take_zero,
    copyPt, OpeningSchedule.mulCall, OpeningSchedule.addCall, Midfall.Ir.flagCallIfPC]
  only_in
  exact h

/-- **The frame of the second multiplication** has the words of `pi`'s slot. -/
theorem piFrame_words (S : OpeningSchedule) {V V' : Vars} {σ σ' : Store}
    (h : semL C env (.ordinary Pc) (toACodeL (piFramePC S)) V σ = .next V' σ') :
    V' = V ∧ ∀ j < 4, σ' (.mem "pcs" (4 + j)) = σ (.mem "data" (S.ix .pi + j)) := by
  simp only [piFramePC, copyPt, toACodeL, PCode.toACode, semL, ACode.sem, Res.next.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, fun j hj => ?_⟩
  simp only [Store.set, Store.setM]
  rw [ite_eq_right (by simp; omega), ite_eq_left ⟨trivial, by omega, by omega⟩]
  congr 2; omega

end Runs

section Points
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {product : Midfall.Yul.PairingProduct}
  {p : Plan} {C : Ctx} {env : ExecEnv} {Pc : Precompiles}

/-- **The multiplication by `x3` takes `pi`.**

    In words: if the sub-block of the pairing's points ends normally with `success` not 0, then
    `success` was not 0 before, and in the store before it the slot of `pi` held a point of the
    group. No hypothesis on the plan. Used by `opening_takes`. -/
theorem pairingInputs_takes (hP : HonestPrecompiles Pc product)
    (hH : Eip2537.Holds g1 c₂ product) (s : ℕ) {V V' : Vars} {σ σ' : Store}
    (h : semL C env (.ordinary Pc) (pairingInputsC p s) V σ = .next V' σ') (ht : Truthy V') :
    Truthy V ∧ HoldsPt g1 "data" (ptSlot p .pi) σ := by
  obtain ⟨W, h, hW⟩ := block_next h
  have hd : "success" ∉ declsL (toACodeL (p.opening.pairingInputsPC s)) := by
    simp [OpeningSchedule.pairingInputsPC, copyPt, toACodeL, PCode.toACode, declsL, decls,
      OpeningSchedule.mulCall, OpeningSchedule.addCall, Midfall.Ir.flagCallIfPC]
  have tW : Truthy W := ht.of_look (hW _ hd)
  -- cut the run around the second multiplication
  rw [pairingInputs_cut, toACodeL_append, toACodeL_append, toACodeL_append] at h
  obtain ⟨V₁, σ₁, h₁, h⟩ := next_split h
  obtain ⟨V₂, σ₂, h₂, h⟩ := next_split h
  obtain ⟨V₃, σ₃, h₃, h₄⟩ := next_split h
  have t₃ : Truthy V₃ := Backward.flag_cons (s + 3) _
    (.cons (by simp [copyPt, PCode.toACode, ACode.assigns]) .nil) _ _ _ _ h₄ tW
  obtain ⟨t₂, out, ho⟩ := flagCallIf_takes (s + 2) _ h₃ t₃
  obtain ⟨rfl, hw⟩ := piFrame_words _ h₂
  refine ⟨beforePi_backward _ _ _ _ _ _ h₁ t₂, ?_⟩
  -- the call took a point, and its words are those of the slot of `pi`
  obtain ⟨Q, hQ⟩ := msm_points hP hH 1 _ out ho 0 (by omega)
  refine ⟨Q, fun j hj => ?_⟩
  have hs : ptSlot p .pi = p.opening.ix .pi := by
    rw [openIx_word]; exact slotIx_word p .pi
  have hk : ¬ slotsWL (toACodeL (beforePiPC p.opening s)) (.mem "data" (ptSlot p .pi + j)) := by
    intro hm
    have := ((toACodeL_only _).2 (beforePi_only p s)).writes hm
    rw [hs, openIx_word] at this
    simp only [OpeningWord.entry] at this
    omega
  have hkeep := keepsL C env (.ordinary Pc) _ _ hk V σ
  rw [h₁] at hkeep
  have hkeep : σ₁ (.mem "data" (ptSlot p .pi + j)) = σ (.mem "data" (ptSlot p .pi + j)) := hkeep
  have := hQ j hj
  rw [← hkeep, hs, ← hw j hj]
  simpa using this

end Points

end Midfall.Proofs.Algebra.Stages
