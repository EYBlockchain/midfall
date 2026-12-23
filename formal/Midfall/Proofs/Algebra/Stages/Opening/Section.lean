import Midfall.Proofs.Algebra.Stages.Opening.FinalMsm
import Midfall.Proofs.Algebra.Stages.Opening.PairInputs
import Midfall.Proofs.Algebra.Stages.Opening.PairStable
import Midfall.Proofs.Algebra.Stages.Opening.Sources

/-!
# Midfall.Proofs.Algebra.Stages.Opening.Section: the opening section computes `openingT`

## Purpose
The six sub-blocks of the opening section in a row. Layer: algebra (SPEC §10), part 1; the result of
group W6 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `opening_refines`: **the section computes `openingT`, and rejects exactly when it is `none`.**

## Proof strategy
One sub-block after the other. Each writes only its own slots, and the entry and the results of the
sub-blocks before are stable under these writes (`opening_stable`). Only sub-block 4 can reject;
then the sub-blocks before it have ended normally and the rest does not run.

## Assumptions
`OpenShape`: what the planner guarantees. `HonestPrecompiles`, `Eip2537.Holds`, `G1CodecLaws`: the
curve precompiles. `hF`: the helper `scalar_inv` as printed. `hfit`: the calldata position of the
number of public inputs is a word, which is true on the good path because the calldata is longer
than that position and shorter than `2^256`.

## Not covered
That an accepted plan has `OpenShape`: `openShape_of_plan` (`Stages/OpeningRef/Shape.lean`). That
`openingT` is the Reference's function: `opening_sound` and `opening_complete`
(`Stages/OpeningRef.lean`). A calldata that is not the encoding of typed values: `garbage`
(`Stages/Garbage/Accepted.lean`).

## References
`proofs/solidity-verifier/src/lowering/kzg/mod.rs`; deployed contract lines 2796–3410;
docs/STAGES.md §2.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir (Ctx Oracle Precompiles Store Slot Vars ACode semL siSig)
open Midfall.Gen (Plan)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

/-- **The opening section computes `openingT`.**

    Reading: take an accepted plan, any environment, honest precompiles, the printed helper
    `scalar_inv`, and a store that represents the entry `a`. If `openingT` has the value `k`, the
    section ends normally, the entry is still represented, `k.lhs` and `k.rhs` are at
    `PAIRING_LHS_MPTR` and `PAIRING_RHS_MPTR`, and only the slots of `openingW` have changed. If
    `openingT` is `none`, the section rejects. -/
theorem opening_refines (C : Ctx) (env : ExecEnv) (p : Plan) (hs : OpenShape p)
    (vk : VerifyingKey (Fr r) G₁) (g : G₁) (hP : HonestPrecompiles Pc product)
    (hH : Eip2537.Holds g1 c₂ product) (hc : G1CodecLaws g1)
    (hF : C.F.lookup "scalar_inv" = some (siSig p.invFrame).2)
    (hfit : p.layout.numInstanceCptr < 2 ^ 256) (site : ℕ) :
    RefinesIn (openingW p) (RepOpenIn g1 env p vk g)
      (fun (b : OpenArg G₁ × PairIn G₁) σ => RepOpenIn g1 env p vk g b.1 σ ∧ RepPair g1 p b.2 σ)
      (fun a => (openingT p vk g a.1 a.2.1 a.2.2).map fun k => (a, k))
      (semL C env (Oracle.ordinary Pc) (openingC p site)) := by
  rw [openingC_eq]
  refine RefinesIn.block ?_
  intro a V σ hV h
  have hst := opening_stable (g1 := g1) (env := env) hs vk g a
  -- a change inside a part of `openingW` keeps the entry
  have keep : ∀ {W : Slot → Prop} {σ σ' : Store}, (∀ k, W k → openingW p k) →
      (∀ k, ¬ W k → σ' k = σ k) → RepOpenIn g1 env p vk g a σ → RepOpenIn g1 env p vk g a σ' :=
    fun hW hf => hst.1 _ _ fun k hk => hf k fun h => hk (hW k h)
  -- 1 and 2
  obtain ⟨_, σ₁, e₁, ⟨hV₁, r₁⟩, f₁⟩ := rotations_refines (Pc := Pc) C env p vk a.1.x V σ hV
    ⟨h.reads.x, h.key.omega, h.key.omegaInv⟩
  have h₁ := keep (fun k hk => .inl hk) f₁ h
  obtain ⟨_, σ₂, e₂, ⟨hV₂, r₂⟩, f₂⟩ :=
    x1Powers_refines (Pc := Pc) C env p a.1.x1 V σ₁ hV h₁.reads.x1
  have h₂ := keep (fun k hk => .inr (.inl hk)) f₂ h₁
  have r₁₂ := hst.2.1 _ _ f₂ r₁
  -- 3
  obtain ⟨_, σ₃, e₃, ⟨hV₃, r₃⟩, f₃⟩ :=
    evalSets_refines (Pc := Pc) C env p hs (a.1, a.2.1) V σ₂ hV
    ⟨r₂, (repOpenIn_sources hs h₂).1⟩
  have h₃ := keep (fun k hk => .inr (.inr (.inl hk))) f₃ h₂
  have r₁₃ := hst.2.2.1 _ _ f₃ ⟨r₁₂, r₂⟩
  -- 4: the only sub-block that can reject
  have h4 := fEval_refines (Pc := Pc) C env p hs vk hP hF hfit site (a.1, a.2.1) V σ₃ hV
    { x2 := h₃.reads.x2, x3 := h₃.reads.x3, qCptr := h₃.reads.qCptr, qEvals := h₃.reads.qEvals,
      length := h₃.qEvalsLength, rots := r₁₃.1, evals := r₃ }
  have pre : ∀ cs, semL C env (Oracle.ordinary Pc)
      (rotationsC p ++ (x1PowersC p ++ (evalSetsC p ++ cs))) V σ =
        semL C env (Oracle.ordinary Pc) cs V σ₃ := fun cs => by
    rw [hV₁] at e₁; rw [hV₂] at e₂; rw [hV₃] at e₃
    rw [semL_append_next _ e₁, semL_append_next _ e₂, semL_append_next _ e₃]
  unfold openingT RunsTo
  rw [pre]
  dsimp only at h4 ⊢
  cases hfe : fEvalT p vk a.1 a.2.1 with
  | error e =>
      rw [hfe] at h4
      have h4' : semL C env (Oracle.ordinary Pc) (fEvalC p site) V σ₃ = .reject := h4
      change semL C env (Oracle.ordinary Pc) _ V σ₃ = .reject
      rw [semL_append, h4']
  | ok fe =>
      rw [hfe] at h4
      obtain ⟨_, σ₄, e₄, ⟨hV₄, r₄⟩, f₄⟩ := h4
      have h₄ := keep (fun k hk => .inr (.inr (.inr (.inl hk)))) f₄ h₃
      -- 5
      obtain ⟨_, σ₅, e₅, ⟨hV₅, r₅⟩, f₅⟩ := finalMsm_refines (Pc := Pc) C env p hs vk hP hH hc hfit
        (site + p.fEval.sets.length) (a, fe) V σ₄ hV
        { x4 := h₄.reads.x4, qCptr := h₄.reads.qCptr, qEvals := h₄.reads.qEvals, fEval := r₄,
          split := h₄.split, oneMinus := h₄.oneMinus, x1 := hst.2.2.2 _ _ f₄ r₁₃.2,
          buckets := h₄.buckets, coms := (repOpenIn_sources hs h₄).2 }
      have h₅ := keep (fun k hk => .inr (.inr (.inr (.inr (.inl hk))))) f₅ h₄
      -- 6
      obtain ⟨_, σ₆, e₆, ⟨hV₆, r₆⟩, f₆⟩ := pairingInputs_refines (Pc := Pc) C env p g hP hH hc
        (site + p.fEval.sets.length + 1)
        ((finalComT p vk a.1 a.2.1 a.2.2, vT p a.1 fe), (a.1.ptNamed p.protocol .pi, a.1.x3))
        V σ₅ hV { final := r₅, pi := h₅.reads.pi, x3 := h₅.reads.x3, g1Base := h₅.key.g1Base }
      have h₆ := keep (fun k hk => .inr (.inr (.inr (.inr (.inr hk))))) f₆ h₅
      refine ⟨_, σ₆, ?_, ⟨rfl, h₆, r₆⟩, fun k hk => ?_⟩
      · rw [hV₄] at e₄; rw [hV₅] at e₅; rw [hV₆] at e₆
        rw [semL_append_next _ e₄, semL_append_next _ e₅, e₆]
      · simp only [openingW, not_or] at hk
        obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hk
        rw [f₆ k n₆, f₅ k n₅, f₄ k n₄, f₃ k n₃, f₂ k n₂, f₁ k n₁]

end

end Midfall.Proofs.Algebra.Stages
