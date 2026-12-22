import Midfall.Proofs.Algebra.Stages.Opening.CallsOne
import Midfall.Proofs.Algebra.Stages.Opening.PairStore
import Midfall.Proofs.Algebra.Stages.Scope

/-!
# Midfall.Proofs.Algebra.Stages.Opening.PairInputs: the points of the pairing

## Purpose
The last sub-block of the opening section (`pairingInputsPC`) leaves the two points of the pairing
check: `π`, and `final_com - v·G + x3·π`. This file proves that it computes these typed points from
the commitment, the value and the proof of the last opening. Layer: algebra (SPEC §10), part 1.

## Main definitions
None.

## Main statements
* `minusValue_sem`: the middle of the block, first half: `final_com - v·G` in the frame.
* `plusProof_sem`: second half: `+ x3·π`.
* `pairingInputs_refines`: **the block leaves `π` and `final_com - v·G + x3·π`.**

## Proof strategy
The block has eleven statements: a copy, two halves that work in the frame `pcs`, and a copy. Each
half is a chain of statements with a named store after each; a point needed later is carried over a
step by `RepPt.frame`, where the question of overlap is arithmetic on the indices (`regionW_mem`,
and `openIx_word` for the named words). The scalar `addmod(0, sub(r, v), r)` is the word of `0 - v`,
so for `v = 0` it is 0. The two orders of the sum agree, because a group of prime order is
commutative.

## Assumptions
`HonestPrecompiles`, `Eip2537.Holds` and `G1CodecLaws`, as hypotheses. None on the plan.

## Not covered
Nothing of the sub-block.

## References
`Midfall/Ir/Blocks/Opening/PairingInputs.lean`; `src/lowering/kzg/mod.rs:1706-1770`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir (Ctx Oracle Precompiles Store Slot Vars semL look toACodeL OpeningWord PCode copyPt
  pd pv)
open Midfall.Gen (Plan)

/-- A copy of a point, as a statement. -/
theorem copyPt_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store)
    (dst src : Midfall.Ir.PExpr) (reg : Midfall.Ir.RegionName) (i : ℕ)
    (s : Midfall.Ir.RegionName × ℕ) :
    (copyPt dst reg i src s).toACode.sem C env ω V σ =
      .next V (σ.setM reg i s.1 s.2 4) := by
  simp only [copyPt, PCode.toACode, Midfall.Ir.ACode.sem]

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

/-- **Statements 2 to 6 of the block**: with the generator `g` in the key and `(F, v)` in `data`,
    the first point of the frame `pcs` becomes `-v·g + F`. Only the frame changes.

    The scalar is `addmod(0, sub(r, v), r)`, the word of `0 - v`; the multiplication writes over its
    own input, which is read first. -/
theorem minusValue_sem (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv) (S : Midfall.Ir.OpeningSchedule) (site : ℕ)
    (V : Vars) (σ : Store) (g F : G₁) (v : Fr r) (hs : look V "success" = some 1)
    (hr : look V "r" = some rW) (hg : RepPt g1 "vk" 12 g σ)
    (hF : RepPt g1 "data" (S.ix .finalCom) F σ) (hv : σ (.mem "data" (S.ix .v)) = wd v) :
    ∃ σ', semL C env (Oracle.ordinary Pc) (toACodeL
        [copyPt (S.lowAdr 0) "pcs" 0 (S.keyAdr "G1_BASE_MPTR" 12) ("vk", 12),
         .store (S.lowAdr 4) "pcs" 4 (.op3 .addmod (pd 0) (.op2 .sub (pv "r") (S.ld .v)) (pv "r")),
         S.mulCall site 0,
         copyPt (S.lowAdr 4) "pcs" 4 (S.adr .finalCom) ("data", S.ix .finalCom),
         S.addCall (site + 1)]) V σ = .next V σ' ∧
      RepPt g1 "pcs" 0 (gsmul (0 - v) g * F) σ' ∧ ∀ k, ¬ regionW "pcs" 0 9 k → σ' k = σ k := by
  -- the generator
  set σ₁ := σ.setM "pcs" 0 "vk" 12 4 with h₁
  have f₁ : ∀ k, ¬ regionW "pcs" 0 4 k → σ₁ k = σ k := setM_frame _ _ _ _ _ _
  -- the scalar `-v`
  set σ₂ := σ₁.set (.mem "pcs" 4) (wd (0 - v)) with h₂
  have f₂ : ∀ k, ¬ regionW "pcs" 4 1 k → σ₂ k = σ₁ k := set_frame _ _ _ _
  have hv₁ : σ₁ (.mem "data" (S.ix .v)) = wd v := by rw [f₁ _ (by simp [regionW_mem]), hv]
  have e₂ : (PCode.store (S.lowAdr 4) "pcs" 4 (.op3 .addmod (pd 0) (.op2 .sub (pv "r") (S.ld .v))
      (pv "r"))).toACode.sem C env (Oracle.ordinary Pc) V σ₁ = .next V σ₂ := by
    have h0 : (BitVec.ofNat 256 0 : U256) = wd 0 := by rw [wd, ZMod.val_zero]
    simp only [PCode.toACode, Midfall.Ir.PExpr.toAExpr, Midfall.Ir.ACode.sem,
      Midfall.Ir.AExpr.eval, hr, Option.getD_some, Midfall.Ir.OpeningSchedule.ld, hv₁, h0, wd_sub,
      h₂]
  -- the product
  obtain ⟨σ₃, e₃, r₃, f₃⟩ := mulCall_sem hP hH hc C env V σ₂ site
    { addr := 0x0c, inE := S.lowAdr 0, inR := "pcs", inI := 0, inW := 5,
      outE := S.lowAdr 0, outR := "pcs", outI := 0, outW := 4, inF := .hexMin, outF := .hexMin }
    rfl rfl rfl g (0 - v) hs
    ((RepPt.copy hg).frame f₂ fun j hj => by simp only [regionW_mem]; omega)
    (by simp [h₂, Store.set])
  dsimp only at r₃ f₃
  have g₃ : ∀ k, ¬ regionW "pcs" 0 9 k → σ₃ k = σ k := fun k hk => by
    rw [f₃ k fun h => hk (regionW_sub h (by omega) (by omega)),
      f₂ k fun h => hk (regionW_sub h (by omega) (by omega)),
      f₁ k fun h => hk (regionW_sub h (by omega) (by omega))]
  -- `F`, and the sum
  set σ₄ := σ₃.setM "pcs" 4 "data" (S.ix .finalCom) 4 with h₄
  have f₄ : ∀ k, ¬ regionW "pcs" 4 4 k → σ₄ k = σ₃ k := setM_frame _ _ _ _ _ _
  obtain ⟨σ₅, e₅, r₅, f₅⟩ := addCall_sem hP hH hc C env V σ₄ (site + 1)
    { addr := 0x0b, inE := S.lowAdr 0, inR := "pcs", inI := 0, inW := 8,
      outE := S.lowAdr 0, outR := "pcs", outI := 0, outW := 4, inF := .hexMin, outF := .hexMin }
    rfl rfl rfl (gsmul (0 - v) g) F hs
    (r₃.frame f₄ fun j hj => by simp only [regionW_mem]; omega)
    (RepPt.copy (hF.frame g₃ fun j hj => by simp [regionW_mem]))
  dsimp only at r₅ f₅
  refine ⟨σ₅, ?_, r₅, fun k hk => ?_⟩
  · simp only [toACodeL]
    refine (semL_cons_next _ (copyPt_sem C env _ V σ _ _ _ _ ("vk", 12))).trans ?_
    refine (semL_cons_next _ e₂).trans ((semL_cons_next _ e₃).trans ?_)
    refine (semL_cons_next _ (copyPt_sem C env _ V σ₃ _ _ _ _ ("data", S.ix .finalCom))).trans ?_
    exact (semL_cons_next _ e₅).trans rfl
  · rw [f₅ k fun h => hk (regionW_sub h (by omega) (by omega)),
      f₄ k fun h => hk (regionW_sub h (by omega) (by omega)), g₃ k hk]

/-- **Statements 7 to 10 of the block**: with the point `A` first in the frame `pcs`, and `(Q, x3)`
    in `data`, the first point of the frame becomes `A + x3·Q`. Only the frame changes. -/
theorem plusProof_sem (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv) (S : Midfall.Ir.OpeningSchedule) (site : ℕ)
    (V : Vars) (σ : Store) (A Q : G₁) (x3 : Fr r) (hs : look V "success" = some 1)
    (hA : RepPt g1 "pcs" 0 A σ) (hQ : RepPt g1 "data" (S.ix .pi) Q σ)
    (hx : σ (.mem "data" (S.ix .x3)) = wd x3) :
    ∃ σ', semL C env (Oracle.ordinary Pc) (toACodeL
        [copyPt (S.lowAdr 4) "pcs" 4 (S.adr .pi) ("data", S.ix .pi),
         .store (S.lowAdr 8) "pcs" 8 (S.ld .x3),
         S.mulCall site 4,
         S.addCall (site + 1)]) V σ = .next V σ' ∧
      RepPt g1 "pcs" 0 (A * gsmul x3 Q) σ' ∧ ∀ k, ¬ regionW "pcs" 0 9 k → σ' k = σ k := by
  -- `Q` and the scalar
  set σ₁ := σ.setM "pcs" 4 "data" (S.ix .pi) 4 with h₁
  have f₁ : ∀ k, ¬ regionW "pcs" 4 4 k → σ₁ k = σ k := setM_frame _ _ _ _ _ _
  set σ₂ := σ₁.set (.mem "pcs" 8) (wd x3) with h₂
  have f₂ : ∀ k, ¬ regionW "pcs" 8 1 k → σ₂ k = σ₁ k := set_frame _ _ _ _
  have hx₁ : σ₁ (.mem "data" (S.ix .x3)) = wd x3 := by rw [f₁ _ (by simp [regionW_mem]), hx]
  have e₂ : (PCode.store (S.lowAdr 8) "pcs" 8 (S.ld .x3)).toACode.sem C env
      (Oracle.ordinary Pc) V σ₁ = .next V σ₂ := by
    simp only [PCode.toACode, Midfall.Ir.PExpr.toAExpr, Midfall.Ir.ACode.sem,
      Midfall.Ir.AExpr.eval, Midfall.Ir.OpeningSchedule.ld, hx₁, h₂]
  -- the product
  obtain ⟨σ₃, e₃, r₃, f₃⟩ := mulCall_sem hP hH hc C env V σ₂ site
    { addr := 0x0c, inE := S.lowAdr 4, inR := "pcs", inI := 4, inW := 5,
      outE := S.lowAdr 4, outR := "pcs", outI := 4, outW := 4, inF := .hexMin, outF := .hexMin }
    rfl rfl rfl Q x3 hs
    ((RepPt.copy hQ).frame f₂ fun j hj => by simp only [regionW_mem]; omega)
    (by simp [h₂, Store.set])
  dsimp only at r₃ f₃
  -- the sum
  obtain ⟨σ₄, e₄, r₄, f₄⟩ := addCall_sem hP hH hc C env V σ₃ (site + 1)
    { addr := 0x0b, inE := S.lowAdr 0, inR := "pcs", inI := 0, inW := 8,
      outE := S.lowAdr 0, outR := "pcs", outI := 0, outW := 4, inF := .hexMin, outF := .hexMin }
    rfl rfl rfl A (gsmul x3 Q) hs
    (((hA.frame f₁ fun j hj => by simp only [regionW_mem]; omega).frame f₂
      fun j hj => by simp only [regionW_mem]; omega).frame f₃
        fun j hj => by simp only [regionW_mem]; omega) r₃
  dsimp only at r₄ f₄
  refine ⟨σ₄, ?_, r₄, fun k hk => ?_⟩
  · simp only [toACodeL]
    refine (semL_cons_next _ (copyPt_sem C env _ V σ _ _ _ _ ("data", S.ix .pi))).trans ?_
    refine (semL_cons_next _ e₂).trans ((semL_cons_next _ e₃).trans ?_)
    exact (semL_cons_next _ e₄).trans rfl
  · rw [f₄ k fun h => hk (regionW_sub h (by omega) (by omega)),
      f₃ k fun h => hk (regionW_sub h (by omega) (by omega)),
      f₂ k fun h => hk (regionW_sub h (by omega) (by omega)),
      f₁ k fun h => hk (regionW_sub h (by omega) (by omega))]

/-- **The points of the pairing.**

    Reading: from `(final_com, v)` and `(π, x3)`, the block leaves `π` at `PAIRING_LHS_MPTR` and
    `final_com - v·G + x3·π` at `PAIRING_RHS_MPTR`. It never rejects.

    The code computes `((r - v) mod r)·G`, adds `final_com`, adds `x3·π`: for `v = 0` the scalar is
    0 and not `r`. The two multiplications write their result over their own input; the meaning
    reads all input words first.

    No hypothesis on the plan: the frame `pcs` is a region of its own, `PAIRING_LHS_MPTR` is written
    first and read by no later statement of the block. -/
theorem pairingInputs_refines (C : Ctx) (env : ExecEnv) (p : Plan) (g : G₁)
    (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (site : ℕ) :
    RefinesIn (pairingInputsW p) (RepPairIn g1 p g) (RepPair g1 p)
      (fun b : (G₁ × Fr r) × (G₁ × Fr r) => some
        { lhs := b.2.1
          rhs := b.1.1 * (gsmul b.1.2 g)⁻¹ * gsmul b.2.2 b.2.1 })
      (semL C env (Oracle.ordinary Pc) (pairingInputsC p site)) := by
  refine RefinesIn.block ?_
  rintro ⟨⟨F, v⟩, ⟨Q, x3⟩⟩ V σ ⟨hs, hr⟩ ⟨⟨hF, hv⟩, hpi, hx, hg⟩
  dsimp only at hF hv hpi hx hg ⊢
  set S := p.opening with hS
  -- the places of the named words, for the questions of overlap
  have iF := openIx_word p .finalCom
  have iV := openIx_word p .v
  have iP := openIx_word p .pi
  have iX := openIx_word p .x3
  have iL := openIx_word p .pairingLhs
  have iR := openIx_word p .pairingRhs
  simp only [OpeningWord.entry, ← hS] at iF iV iP iX iL iR
  have pcs : ∀ {i}, ¬ regionW "pcs" 0 9 (.mem "data" i) := by simp [regionW_mem]
  -- the left point
  set σ₁ := σ.setM "data" (S.ix .pairingLhs) "data" (S.ix .pi) 4 with h₁
  have f₁ : ∀ k, ¬ regionW "data" (S.ix .pairingLhs) 4 k → σ₁ k = σ k := setM_frame _ _ _ _ _ _
  have hL₁ : RepPt g1 "data" (S.ix .pairingLhs) Q σ₁ := RepPt.copy hpi
  -- `-v·G + final_com`
  obtain ⟨σ₂, e₂, r₂, f₂⟩ := minusValue_sem hP hH hc C env S site V σ₁ g F v hs hr
    (RepPt.frame (i := 12) hg f₁ fun j hj => by simp [regionW_mem])
    (hF.frame f₁ fun j hj => by simp only [regionW_mem]; omega)
    (by rw [f₁ _ (by simp only [regionW_mem]; omega), hv])
  -- `+ x3·π`
  obtain ⟨σ₃, e₃, r₃, f₃⟩ := plusProof_sem hP hH hc C env S (site + 2) V σ₂ _ Q x3 hs r₂
    ((hpi.frame f₁ fun j hj => by simp only [regionW_mem]; omega).frame f₂ fun _ _ => pcs)
    (by rw [f₂ _ pcs, f₁ _ (by simp only [regionW_mem]; omega), hx])
  -- the right point
  set σ₄ := σ₃.setM "data" (S.ix .pairingRhs) "pcs" 0 4 with h₄
  have f₄ : ∀ k, ¬ regionW "data" (S.ix .pairingRhs) 4 k → σ₄ k = σ₃ k := setM_frame _ _ _ _ _ _
  have hsum : gsmul (0 - v) g * F * gsmul x3 Q = F * (gsmul v g)⁻¹ * gsmul x3 Q := by
    rw [mul_comm (gsmul (0 - v) g) F]
    simp [gsmul]
  refine ⟨σ₄, ?_, ⟨?_, ?_⟩, fun k hk => ?_⟩
  · refine (semL_cons_next _ (copyPt_sem C env _ V σ _ _ _ _ ("data", S.ix .pi))).trans ?_
    refine (semL_append_next _ e₂).trans ((semL_append_next _ e₃).trans ?_)
    exact (semL_cons_next _ (copyPt_sem C env _ V σ₃ _ _ _ _ ("pcs", 0))).trans rfl
  · show RepPt g1 "data" (S.ix .pairingLhs) Q σ₄
    exact ((hL₁.frame f₂ fun _ _ => pcs).frame f₃ fun _ _ => pcs).frame f₄
      fun j hj => by simp only [regionW_mem]; omega
  · rw [← hsum]
    exact RepPt.copy r₃
  · have h9 : ¬ regionW "pcs" 0 9 k := fun h => hk (.inl h)
    rw [f₄ k fun h => hk (.inr (.inr h)), f₃ k h9, f₂ k h9, f₁ k fun h => hk (.inr (.inl h))]

end

end Midfall.Proofs.Algebra.Stages
