import Midfall.Proofs.Algebra.Stages.QuotientEval

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.GatesWords: the gates read the block's inputs

## Purpose
The compiler's theorems are about a memory that holds the evaluations at the addresses of the
compiler's layout (`EvalWords`). The statements about the quotient block are about a store with the
block's inputs (`QuotIn`). This file proves that the second gives the first. Layer: algebra
(SPEC §10).

## Main definitions
None.

## Main statements
* `idxOf_of_idxOf?`: the two searches of a list agree.
* `slot_inMap`: the address of a named slot is in the region `data` of the map.
* `evalWords_of_quotIn`: **the inputs of the block are what the compiled gates read.**

## Proof strategy
The layout (`Plan.qLayout`) and the values (`idInOf`) both look up a query's pair (polynomial,
rotation) in `ProtocolPlan.evals`: the layout with `idxOf?`, the values with `idxOf`. So the number
of the evaluation is the same, and `QuotIn` says what is in the word with this number. Nothing is
needed about repetitions in the list. The addresses are in the region by `places_plan`.

## Assumptions
None.

## Not covered
That the store has the inputs: `QuotIn.of` (`Stages/QuotientRel.lean`).

## References
`Midfall/Gen/Plan/Blocks.lean` (`Plan.qLayout`), `Midfall/Proofs/Quotient/Lower.lean`
(`EvalWords`); SPEC §7.4.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir (Store Slot dataIx)
open Midfall.Ir.Qvm (dIdx QCfg PermPlan LookupPlan QTrash)
open Midfall.Gen (Plan ThetaSlot)
open Midfall.Proofs.Algebra Midfall.Proofs.Quotient

/-- Where `idxOf?` finds an element, `idxOf` gives the same number. -/
theorem idxOf_of_idxOf? {α : Type} [BEq α] {a : α} {l : List α} {i : ℕ}
    (h : l.idxOf? a = some i) : l.idxOf a = i ∧ i < l.length := by
  rw [List.idxOf?] at h
  obtain ⟨h1, h2, h3⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨(List.findIdx_eq h1).2 ⟨h2, fun j hj => by simpa using h3 j hj⟩, h1⟩

/-- **The address of a named slot is in the region `data` of the map**: the slots are before the
    evaluations, and these before the buckets. -/
theorem slot_inMap (p : Plan) (s : ThetaSlot) : InMap p.quotientMap (p.addresses.slot s) := by
  have hs : p.quotientMap.sel = p.addresses.evalsMptr + 32 * p.protocol.evals.length +
    Midfall.Gen.g1Bytes * p.addresses.commitmentG1s := rfl
  have ht : p.addresses.thetaMptr =
    p.quotientMap.dataBase + 32 * p.protocol.challengePhases.flatten.length := rfl
  have hv : p.addresses.evalsMptr = p.addresses.thetaMptr + 32 * Midfall.Gen.Window.evals.word :=
    rfl
  have hw : Midfall.Gen.Window.evals.word = 220 := rfl
  have h1 : p.addresses.slot s = p.addresses.thetaMptr + 32 * s.word := rfl
  have h2 : s.word < 220 := by cases s <;> decide
  unfold InMap
  omega

section
variable {G : Type} {p : Plan} {vk : VerifyingKey (Fr r) G} {pp : PermPlan}
  {ls : List LookupPlan} {ts : List QTrash} {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- **The inputs of the block are what the compiled gates read.**

    In words: take a store with the block's inputs (`QuotIn`): the proof's evaluations in reading
    order, the challenges, the Lagrange values. Then at the address that the compiler's layout gives
    to a query there is the evaluation that the typed stage gives to it: by the pair (polynomial,
    rotation) for an evaluation of the proof, by number for a challenge, `INSTANCE_EVAL_MPTR` for
    the public column; a simple selector has the value 1.

    `cfg` and `len` say where the region `data` is; for both quotients it is the memory map's
    (`DataAt`).

    What it does not say: that the layout has an address for every query of the key; the compiler
    refuses a gate with a query that has none.

    Used by the proofs about the gates, the lookups and the trash arguments, and by
    `quotient_sem`. -/
theorem evalWords_of_quotIn (S : QCommon p vk pp ls ts) {cfg : QCfg} {len : Nat}
    (H : DataAt p cfg len) {σ : Store} (h : QuotIn p (rd, lg) σ) :
    EvalWords cfg len vk.cs p.qWords.toQLayout (vals).advice (vals).fixed (vals).inst
      (vals).chal fun k => σ (.mem "data" k) := by
  -- Strategy: an address is in the region by `places_plan`; its word is the one of `QuotIn`,
  -- because the two searches in the plan's list agree.
  have hP := places_plan p
  have hD : ∀ a, dIdx cfg len a = datIx p a := fun a => by
    rw [dIdx, H.base]; rfl
  -- an evaluation of the proof
  have he : ∀ (s : CommitSlot) (rot : ℤ) (a : ℕ), p.evalPtr? s rot = some a →
      InMap p.quotientMap a →
      HoldsAt cfg len (fun k => σ (.mem "data" k)) a (rd.evalNamed p.protocol s rot) := by
    intro s rot a ha hm
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨h1, h2⟩ := idxOf_of_idxOf? hi
    refine ⟨InMap.inData H hm, ?_⟩
    rw [hD, Reads.evalNamed, h1]
    exact h.evals i h2
  constructor
  · intro i q a hq ha
    exact ⟨_, by simp [idInOf, hq], he _ _ _ ha (hP.advice _ _ _ ha)⟩
  · intro i q a hq hs ha
    exact ⟨_, by simp [idInOf, hq, hs], he _ _ _ ha (hP.fixed _ _ _ ha)⟩
  · intro i q hq hs
    simp [idInOf, hq, hs]
  · intro i q a hq hc ha
    have hc' : q.1.index < 1 := hc
    exact ⟨_, by simp only [idInOf, List.getElem?_toArray, List.getElem?_map, Array.getElem?_toList,
      hq, Option.map_some, hc', ite_true], he _ _ _ ha (hP.committed _ _ _ ha)⟩
  · intro i q hq hc
    have hc' : ¬ q.1.index < 1 := hc
    refine ⟨lg.instEval, by simp only [idInOf, List.getElem?_toArray, List.getElem?_map,
      Array.getElem?_toList, hq, Option.map_some, hc', ite_false],
      InMap.inData H (slot_inMap p .instanceEval), ?_⟩
    rw [hD]
    exact h.instEval
  · intro j a ha
    have hm := hP.challenge _ _ ha
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨h1, h2⟩ := idxOf_of_idxOf? hi
    have hj : j < vk.cs.numChallenges := by
      simpa [idInOf] using (sized S rd lg).chal j (Option.isSome_iff_exists.2 ⟨_, ha⟩)
    refine ⟨rd.userNamed p.protocol j, by simp [idInOf, hj], InMap.inData H hm, ?_⟩
    rw [hD, Reads.userNamed, h1]
    have e : datIx p (p.addresses.challengeMptr + 32 * i) = i := by
      have : p.layout.challengeMptr = p.addresses.challengeMptr := rfl
      simp only [datIx, dataIx, this]; omega
    rw [e]
    exact h.user i h2

end

end Midfall.Proofs.Algebra.Stages
