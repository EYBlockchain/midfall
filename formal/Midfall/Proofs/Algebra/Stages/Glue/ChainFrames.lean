import Midfall.Proofs.Algebra.Stages.Entry.Key
import Midfall.Proofs.Algebra.Stages.Garbage
import Midfall.Proofs.Algebra.Stages.Glue.Chain
import Midfall.Proofs.Algebra.Stages.Opening.PairStable
import Midfall.Proofs.Algebra.Stages.Transcript.Frames

/-!
# Midfall.Proofs.Algebra.Stages.Glue.ChainFrames: what each section keeps for the later ones

## Purpose
The seven frame facts of the chain (`ChainFrames` of `Glue/Chain.lean`): each section writes no
slot of the relations that a later section still reads. Layer: algebra (SPEC §10), part 1.

## Main definitions
None.

## Main statements
* `RepEntry.of_vk`, `RepAcc.of_data`, `RepReads.of_data`, `RepLagr.of_data`, `RepQuot.of_slots`:
  each relation looks at a known set of slots only (the key: `RepKey.of_vk`, `Entry/Key.lean`).
* `chainFrames`: **the seven frames**, from the fit of the Lagrange table.

## Proof strategy
Each relation is first reduced to "these slots are equal in the two stores". Then for each section
the set of slots written is compared with these: the region differs, or the word of `data` does.
The words after `THETA_MPTR`: challenges 0 to 9, `f_com` 10, `pi` 14, the accumulator's points 18
to 25, the Lagrange values 26 to 31, `QUOTIENT_EVAL` 32, the linearization 33 and 34, the opening
from 38 on, the position of the evaluations at `x3` 201, evaluations and commitments from 220 on.
Each frame then rebuilds the relation at the cut field by field, by the fields' names: a field that
looks at the store is moved to the new store by its lemma above; a field that does not
(`accSome`, `qEvalsLength`) is the same.

## Assumptions
None. `LagrFits` (the Lagrange table ends before word 201) is the planner's refusal
`.lagrangeTable`.

## Not covered
Frames inside a section: the folder of the section.

## References
`Transcript/Frames.lean`, `Opening/PairStable.lean`, `QuotientRel.lean` (`quotW_data`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir (Store Slot dataIx)
open Midfall.Gen (Plan QuotientCode ThetaSlot)

section Looks
variable {G : Type} {g1 : G1Codec G} {env : ExecEnv} {p : Plan}

/-- **The entry relation looks at the region `vk` only.** -/
theorem RepEntry.of_vk {G₂ : Type} [Inv G₂] {c₂ : G2Enc G₂} {gen : G}
    {params : ParamsVerifierKZG G G₂} {vk : VerifyingKey (Fr r) G} {c : QuotientCode}
    {cd : Bytes} {a : St0 (Fr r) G} {σ σ' : Store} (e : ∀ i, σ' (.mem .vk i) = σ (.mem .vk i))
    (h : RepEntry g1 c₂ gen params p vk c cd a σ) : RepEntry g1 c₂ gen params p vk c cd a σ' :=
  { h with key := h.key.of_vk e }

/-- **The accumulator's points are the words 18 to 25 after `THETA_MPTR`.** -/
theorem RepAcc.of_data {o : Option (G × G)} {σ σ' : Store}
    (e : ∀ w, 18 ≤ w → w < 26 → σ' (.mem .data (p.layout.userChallenges + w)) =
      σ (.mem .data (p.layout.userChallenges + w)))
    (hk : RepAcc g1 p o σ) : RepAcc g1 p o σ' := by
  rcases o with _ | ⟨L, R⟩
  · trivial
  have hl : slotIx p .accLhs = p.layout.userChallenges + 18 := slotIx_word p _
  have hr : slotIx p .accRhs = p.layout.userChallenges + 22 := slotIx_word p _
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := hk.1 j hj
    rw [hl, Nat.add_assoc] at this ⊢
    exact (e _ (by omega) (by omega)).trans this
  · have := hk.2 j hj
    rw [hr, Nat.add_assoc] at this ⊢
    exact (e _ (by omega) (by omega)).trans this

/-- **The Lagrange values are the words 26 to 31 after `THETA_MPTR`.** -/
theorem RepLagr.of_data {b : Lagr (Fr r)} {σ σ' : Store}
    (e : ∀ w, 26 ≤ w → w < 32 → σ' (.mem .data (p.layout.userChallenges + w)) =
      σ (.mem .data (p.layout.userChallenges + w)))
    (h : RepLagr p b σ) : RepLagr p b σ' := by
  have es : ∀ s : ThetaSlot, 26 ≤ s.word → s.word < 32 → σ' (.mem .data (slotIx p s)) =
      σ (.mem .data (slotIx p s)) := fun s h1 h2 => by rw [slotIx_word]; exact e _ h1 h2
  exact ⟨(es _ (by decide) (by decide)).trans h.xn, (es _ (by decide) (by decide)).trans h.xnInv,
    (es _ (by decide) (by decide)).trans h.lLast, (es _ (by decide) (by decide)).trans h.lBlind,
    (es _ (by decide) (by decide)).trans h.l0, (es _ (by decide) (by decide)).trans h.instEval⟩

/-- **The quotient block's results are word 32 after `THETA_MPTR` and the region `sel`.** -/
theorem RepQuot.of_slots {b : Quot (Fr r)} {σ σ' : Store}
    (e : σ' (.mem .data (p.layout.userChallenges + 32)) =
      σ (.mem .data (p.layout.userChallenges + 32)))
    (es : ∀ i, σ' (.mem .sel i) = σ (.mem .sel i)) (h : RepQuot p b σ) : RepQuot p b σ' := by
  refine ⟨?_, fun s hs => (es s).trans (h.buckets s hs)⟩
  have := h.eval
  rw [slotIx_word] at this ⊢
  exact e.trans this

end Looks

section Reads
variable {G : Type} [Group G] {g1 : G1Codec G} {env : ExecEnv} {p : Plan}

/-- **What the transcript left is in the words 0 to 17, 201, and from 220 on** (and the
    challenges of the user phases before them). -/
theorem RepReads.of_data {rd : Reads (Fr r) G} {σ σ' : Store}
    (e : ∀ i, i < p.layout.userChallenges + 18 ∨ p.layout.userChallenges + 201 ≤ i →
      σ' (.mem .data i) = σ (.mem .data i))
    (hk : RepReads g1 env p rd σ) : RepReads g1 env p rd σ' := by
  have es : ∀ s : ThetaSlot, s.word < 18 → σ' (.mem .data (slotIx p s)) =
      σ (.mem .data (slotIx p s)) := fun s hs => e _ (.inl (by rw [slotIx_word]; omega))
  exact
    { coms := fun c hc a ha j hj =>
        (e _ (.inr (by have := datIx_ge (comRef_ge hc ha); omega))).trans (hk.coms c hc a ha j hj)
      limbs := fun i hi j hj => (e _ (.inr (by
        have := datIx_ge (p := p) (a := p.layout.quotientLimbBase + Midfall.Gen.g1Bytes * i) (by
          have : p.layout.evalsMptr ≤ p.layout.quotientLimbBase := by
            unfold Midfall.Gen.LayoutPlan.quotientLimbBase Midfall.Gen.LayoutPlan.trashcanBase
              Midfall.Gen.LayoutPlan.lookupZBase Midfall.Gen.LayoutPlan.lookupHelperBase
              Midfall.Gen.LayoutPlan.permZBase Midfall.Gen.LayoutPlan.lookupMBase
              Midfall.Gen.LayoutPlan.commsBase
            omega
          omega)
        omega))).trans (hk.limbs i hi j hj)
      fCom := fun j hj => (e _ (.inl (by
        have := slotIx_word p .fCom
        have : ThetaSlot.word .fCom = 10 := rfl
        omega))).trans (hk.fCom j hj)
      pi := fun j hj => (e _ (.inl (by
        have := slotIx_word p .pi
        have : ThetaSlot.word .pi = 14 := rfl
        omega))).trans (hk.pi j hj)
      evals := fun i hi => (e _ (.inr (by
        have := datIx_ge (p := p) (a := p.evalPtr i) (Nat.le_add_right _ _)
        omega))).trans (hk.evals i hi)
      user := fun i hi => (e _ (.inl (by omega))).trans (hk.user i hi)
      theta := (es _ (by decide)).trans hk.theta
      beta := (es _ (by decide)).trans hk.beta
      gamma := (es _ (by decide)).trans hk.gamma
      trash := (es _ (by decide)).trans hk.trash
      y := (es _ (by decide)).trans hk.y
      x := (es _ (by decide)).trans hk.x
      x1 := (es _ (by decide)).trans hk.x1
      x2 := (es _ (by decide)).trans hk.x2
      x3 := (es _ (by decide)).trans hk.x3
      x4 := (es _ (by decide)).trans hk.x4
      qCptr := (e _ (.inr (by
        have : datIx p (p.layout.window .qEvalCptr) = p.layout.userChallenges + 201 :=
          datIx_theta p 201
        omega))).trans hk.qCptr
      qEvals := hk.qEvals }

end Reads

section Frames
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {gen : G₁} {c₂ : G2Enc G₂}
  {params : ParamsVerifierKZG G₁ G₂} {env : ExecEnv} {p : Plan} {vk : VerifyingKey (Fr r) G₁}
  {c : QuotientCode} {cd : Bytes}

/-- A slot that is not written is the same in the two stores, by region and word. -/
theorem kept {W : Slot → Prop} {σ σ' : Store} (h : ∀ k, ¬ W k → σ' k = σ k) {k : Slot}
    (hk : ¬ W k) : σ' k = σ k := h k hk

/-- The accumulator's check writes no word of the key. -/
theorem accW_vk (i : ℕ) : ¬ accW p (.mem .vk i) := by
  rintro ⟨A, -, ⟨j, -, h⟩ | ⟨j, -, h⟩ | ⟨j, -, h⟩⟩ <;>
    exact absurd (Slot.mem.inj h).1 (by decide)

/-- The Lagrange block writes no word of the key. -/
theorem lagrangeW_vk (i : ℕ) : ¬ lagrangeW p (.mem .vk i) := by
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact absurd (Slot.mem.inj h).1 (by decide)

/-- The Lagrange block writes in `data` the words 26 to `26 + max den 5` after `THETA_MPTR`. -/
theorem lagrangeW_data {i : ℕ} (h : lagrangeW p (.mem .data i)) :
    p.layout.userChallenges + 26 ≤ i ∧ i ≤ p.layout.userChallenges + 26 + max p.lagrange.den 5 := by
  rcases h with ⟨n, hn, h⟩ | ⟨_, _, h⟩
  · have h := (Slot.mem.inj h).2
    have ht : p.lagrange.tab n = p.layout.userChallenges + 26 + n :=
      congrArg (· + n) (slotIx_word p .xN)
    omega
  · exact absurd (Slot.mem.inj h).1 (by decide)

/-- The linearization writes the words 33 and 34 after `THETA_MPTR`, and nothing else. -/
theorem linW_cases {k : Slot} (h : linW p.lin k) :
    k = .mem .data (p.layout.userChallenges + 33) ∨
      k = .mem .data (p.layout.userChallenges + 34) := by
  have e : dataIx p.lin.dataBase p.lin.quotMptr = p.layout.userChallenges + 33 :=
    slotIx_word p .quotient
  rcases h with h | h
  · exact .inl (h.trans (by rw [e]))
  · exact .inr (h.trans (by rw [e]))

omit [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)] in
/-- **The seven frames of the chain.**

    In words: the accumulator's check keeps the key; the transcript keeps the key and the
    accumulator's points; the Lagrange block keeps these and what the transcript left; the
    quotient block keeps these and the Lagrange values; the linearization keeps all of it; the
    opening keeps the key and the accumulator's points; the batching keeps the key.

    `hL`: the Lagrange table ends before the position of the evaluations at `x3`
    (`lagrFits_of_plan`). Without it the third frame is false (`lagrange_reaches_qEvalCptr`). -/
theorem chainFrames (hL : LagrFits p) : ChainFrames g1 gen c₂ params env p vk c cd where
  acc := fun a σ σ' h hk => hk.of_vk fun i => kept h (accW_vk i)
  transcript := fun a σ σ' h hk =>
    { entry := { hk.entry with key := transcriptW_key c₂ gen params vk c σ σ' h hk.entry.key }
      accPts := transcriptW_acc a.accPts σ σ' h hk.accPts
      accSome := hk.accSome }
  lagrange := fun a σ σ' h hk => by
    have hq : datIx p (p.layout.window .qEvalCptr) = p.layout.userChallenges + 201 :=
      datIx_theta p 201
    have ht : p.lagrange.tab (max p.lagrange.den 5) =
        p.layout.userChallenges + 26 + max p.lagrange.den 5 :=
      congrArg (· + max p.lagrange.den 5) (slotIx_word p .xN)
    have hL : p.layout.userChallenges + 26 + max p.lagrange.den 5 < p.layout.userChallenges + 201 :=
      by have := hL; unfold LagrFits at this; omega
    have e : ∀ i, i < p.layout.userChallenges + 26 ∨ p.layout.userChallenges + 201 ≤ i →
        σ' (.mem .data i) = σ (.mem .data i) := fun i hi =>
      kept h fun hw => by have := lagrangeW_data hw; omega
    exact
      { entry := hk.entry.of_vk fun i => kept h (lagrangeW_vk i)
        accPts := hk.accPts.of_data fun w _ _ => e _ (.inl (by omega))
        accSome := hk.accSome
        reads := hk.reads.of_data fun i hi => e i (by omega)
        qEvalsLength := hk.qEvalsLength }
  quotient := fun a σ σ' h hk => by
    have e : ∀ w, w ≠ 32 → σ' (.mem .data (p.layout.userChallenges + w)) =
        σ (.mem .data (p.layout.userChallenges + w)) := fun w hw =>
      kept h (quotW_data (by rw [slotIx_word]; show _ ≠ _ + 32; omega))
    have e' : ∀ i, i < p.layout.userChallenges + 18 ∨ p.layout.userChallenges + 201 ≤ i →
        σ' (.mem .data i) = σ (.mem .data i) := fun i hi =>
      kept h (quotW_data (by rw [slotIx_word]; show _ ≠ _ + 32; omega))
    exact
      { entry := hk.entry.of_vk fun i => kept h (quotW_vk i)
        accPts := hk.accPts.of_data fun w _ _ => e w (by omega)
        accSome := hk.accSome
        reads := hk.reads.of_data e'
        qEvalsLength := hk.qEvalsLength
        lagr := hk.lagr.of_data fun w _ _ => e w (by omega) }
  lin := fun a σ σ' h hk => by
    have ev : ∀ n i, n ≠ Ir.RegionName.data → σ' (.mem n i) = σ (.mem n i) := fun n i hn =>
      kept h fun hw => by
        rcases linW_cases hw with hw | hw <;> exact hn (Slot.mem.inj hw).1
    have e : ∀ i, i ≠ p.layout.userChallenges + 33 → i ≠ p.layout.userChallenges + 34 →
        σ' (.mem .data i) = σ (.mem .data i) := fun i h1 h2 =>
      kept h fun hw => by
        rcases linW_cases hw with hw | hw
        · exact h1 (Slot.mem.inj hw).2
        · exact h2 (Slot.mem.inj hw).2
    exact
      { entry := hk.entry.of_vk fun i => ev _ i (by decide)
        accPts := hk.accPts.of_data fun w _ _ => e _ (by omega) (by omega)
        accSome := hk.accSome
        reads := hk.reads.of_data fun i hi => e i (by omega) (by omega)
        qEvalsLength := hk.qEvalsLength
        lagr := hk.lagr.of_data fun w _ _ => e _ (by omega) (by omega)
        quot := hk.quot.of_slots (e _ (by omega) (by omega)) (fun i => ev _ i (by decide)) }
  opening := fun a σ σ' h hk => by
    obtain ⟨hacc, hvk⟩ := opening_stable_later (g1 := g1) p a.accPts
    exact
      { entry := hvk _ (fun _ _ e hr => hr.of_vk e) σ σ' h hk.entry
        accPts := hacc σ σ' h hk.accPts
        accSome := hk.accSome }
  batch := fun a => batch_stable_vk p _ fun _ _ e hr => hr.of_vk e

end Frames

end Midfall.Proofs.Algebra.Stages
