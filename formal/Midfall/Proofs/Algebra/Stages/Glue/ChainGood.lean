import Midfall.Proofs.Algebra.Stages.Glue.ChainFrames
import Midfall.Proofs.Algebra.Stages.Parts
import Midfall.Proofs.Algebra.Stages.TranscriptV

/-!
# Midfall.Proofs.Algebra.Stages.Glue.ChainGood: the good path, from the sections

## Purpose
The good path of part 1: the statements about the sections, the entry fact and the facts about the
plan give `GoodPath` for the typed verdict of the plan's stages.
Layer: algebra (SPEC §10), part 1.

## Main definitions
* `EntryFact`: the statement of the entry (theorem `entry`, group WE) as one proposition.

## Main statements
* `accT_isSome`, `transcriptT_qEvals`: the two facts of the typed stages that the seams use.
* `goodPath_of_sections`: **`GoodPath` from the sections.**

## Proof strategy
`Refines.verdict` with `chain_refines`, `chain_verdict`, `restC_split`, `chainFrames`; then
`StageFns.tacc_iff`.

## Assumptions
None: the statements about the sections, the entry and the plan's facts are hypotheses.

## Not covered
`Garbage`, and part 2 (`Glue/Agrees.lean`).

## References
docs/STAGES.md §7; `Refine.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir (Ctx Oracle Precompiles Store Slot Vars Res semL)
open Midfall.Gen (Plan QuotientCode QuotientSection)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The accumulator's check gives two points exactly when the plan has an accumulator.** -/
theorem accT_isSome (g1 : G1Codec G₁) (gen : G₁) (p : Plan) (vk : VerifyingKey (Fr r) G₁)
    (inst : Array (Fr r)) (o : Option (G₁ × G₁)) (h : accT g1 gen p vk inst = some o) :
    o.isSome = p.acc.isSome := by
  unfold accT at h
  have hp : p.acc.isSome = p.input.config.accumulator.isSome := by
    unfold Plan.acc; simp
  rw [hp]
  split at h
  · rename_i hn; cases h; rw [hn]; rfl
  · rename_i e he
    rw [he]
    dsimp only at h
    split at h <;> split at h <;> first | (cases h; rfl) | cases h

omit [Module (ZMod r) (Additive G₁)] in
/-- **The typed transcript reads one evaluation at `x3` for each point set.** -/
theorem transcriptT_qEvals (g1 : G1Codec G₁) (H : Halo2.Hash) (p : Plan)
    (digest : Fr r) (inst : Array (Fr r)) (ms : List (Msg (Fr r) G₁)) (rd : Reads (Fr r) G₁)
    (h : transcriptT g1 H p digest inst ms = some rd) : rd.qEvals.length = p.sets.length := by
  obtain ⟨a, b, s₁, s₂, -, hb, -, rfl⟩ := transcriptT_parts h
  exact openT_qEvals hb

variable (g1 : G1Codec G₁) (gen : G₁) (c₂ : G2Enc G₂) (params : ParamsVerifierKZG G₁ G₂)
  (H : Halo2.Hash) (C : Ctx) (ω : Oracle) (p : Plan) (Q : QuotientSection)
  (vk : VerifyingKey (Fr r) G₁) (c : QuotientCode)

/-- **The entry fact** (theorem `entry` of group WE), for a run `run`, environments `envOf` and
    kinds `K`: on the encoding of `ni` public inputs and messages of the kinds `K`, the calldata
    selects `verifyProof`, and the run is the run of the sections after the key load from variables
    with the flags and a store in the entry relation. -/
def EntryFact (ni : ℕ) (K : List WireSlot) (envOf : Bytes → ExecEnv) (run : Bytes → Res) : Prop :=
  ∀ (inst : Array (Fr r)) (ms : List (Msg (Fr r) G₁)), inst.size = ni → ms.map Msg.slot = K →
    Shell.Selects (calldataOf g1 ms (inst.toList.map frWord)) ∧ ∃ V σ, Flags V ∧
      RepEntry g1 c₂ gen params p vk c (calldataOf g1 ms (inst.toList.map frWord)) (inst, ms) σ ∧
      run (calldataOf g1 ms (inst.toList.map frWord)) =
        semL C (envOf (calldataOf g1 ms (inst.toList.map frWord))) ω (restC p Q) V σ

variable {g1 gen c₂ params H C ω p Q vk c}

/-- **The good path, from the sections.**

    In words: let the entry fact hold, and for the calldata of every encoding of `ni` public
    inputs and messages of the kinds `K` let the statements about the sections (`StepThms`) and the
    facts about the plan hold in the environment of that calldata, and let the Lagrange table fit.
    Then on such a calldata the run returns `true` exactly when the typed verdict of the plan's
    stages holds. -/
theorem goodPath_of_sections {ni : ℕ} {K : List WireSlot} {envOf : Bytes → ExecEnv}
    {run : Bytes → Res} (hE : EntryFact g1 gen c₂ params C ω p Q vk c ni K envOf run)
    (hs : ∀ (inst : Array (Fr r)) (ms : List (Msg (Fr r) G₁)), inst.size = ni →
      ms.map Msg.slot = K →
      StepThms g1 gen c₂ params H C (envOf (calldataOf g1 ms (inst.toList.map frWord))) ω p Q vk)
    (hf : ∀ (inst : Array (Fr r)) (ms : List (Msg (Fr r) G₁)), inst.size = ni →
      ms.map Msg.slot = K →
      ChainFacts g1 gen H (envOf (calldataOf g1 ms (inst.toList.map frWord))) p vk
        (calldataOf g1 ms (inst.toList.map frWord)))
    (hL : LagrFits p) :
    GoodPath g1 ni K ((stagesOf g1 gen H p vk).program.Tacc H g1 params) (fun cd =>
      Shell.Selects cd ∧
        ∃ w σ, run cd = .returned w σ ∧ Midfall.Ir.Bytes.wordBytes w = abiTrue) := by
  intro inst ms hn hk
  obtain ⟨hsel, V, σ, hV, hR, hrun⟩ := hE inst ms hn hk
  obtain ⟨W, hW⟩ := chain_refines (c₂ := c₂) (params := params) (c := c) (hs inst ms hn hk)
    (chainFrames hL) (hf inst ms hn hk)
  obtain ⟨hiff, hone⟩ := hW.verdict (chain_verdict (hs inst ms hn hk)) (inst, ms) V σ hV hR
  rw [(stagesOf g1 gen H p vk).tacc_iff H g1 params inst ms, ← hiff]
  beta_reduce
  rw [hrun, restC_split]
  constructor
  · rintro ⟨-, w, τ, hw, -⟩
    exact ⟨w, τ, hw⟩
  · rintro ⟨w, τ, hw⟩
    refine ⟨hsel, w, τ, hw, ?_⟩
    rw [hone w τ hw]
    rfl

end

end Midfall.Proofs.Algebra.Stages
