import Midfall.Proofs.Planned
import Midfall.Proofs.Coverage.Sections.QuotientPlan.Families

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.Plan: the plan and its addresses

## Purpose
How the addresses of a plan change when it gets the sizes of its program, and what the planner's
tables of addresses have. Layer: coverage (SPEC §3, §11).

## Main definitions
* `resize p s`: the plan with the sizes `s`. `dist s`: the bytes of its constants and program.

## Main statements
* `moved_resize`: **the gates' addresses in `resize p s` are those of `p`, `dist s` bytes higher**,
  when `p` was made with the sizes 0.
* `wordCounts_plan`: the tables of a plan have one entry for each part of the key.
* `low_plan`: the gates' addresses are at least `0x100`.

## Proof strategy
The addresses are sums: the key's payload, which has the constants and the program, is in front of
challenges and evaluations.

## Assumptions
None.

## Not covered
What the success of `Plan.of` says about the key: `checked_of_plan`, `Midfall/Proofs/Planned.lean`.

## References
`Midfall/Gen/Plan/Protocol.lean` (`checkInput`, `checkCounts`), `Blocks.lean` (`addresses`),
`Midfall/Gen/MemoryMap.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2 Midfall.Spec
open Midfall.Proofs.Quotient Midfall.Reference Midfall.Assumptions

/-! ### The addresses move by one distance -/

/-- The plan with other sizes of its quotient. -/
def resize (p : Plan) (s : QuotientSizes) : Plan := { p with quotient := s }

/-- The distance: the words of the constants and of the program. -/
def dist (s : QuotientSizes) : Nat := 32 * (s.consts + s.programWords)

section
variable {p : Plan} (h0 : p.quotient = ⟨0, 0, 0, 0, 0⟩) (s : QuotientSizes)
include h0

/-- With the sizes of the program, the challenges are `dist s` bytes higher: the constants and the
    program are in the payload in front of them. -/
theorem challenge_resize : (resize p s).addresses.challengeMptr =
    p.addresses.challengeMptr + dist s := by
  have h1 : (resize p s).addresses.vkMptr = p.addresses.vkMptr := rfl
  have h2 : (resize p s).addresses.payloadWords = p.addresses.payloadWords +
      (s.consts + s.programWords) := by
    simp only [resize, Plan.addresses, h0, QuotientSizes.programWords]; omega
  rw [LayoutPlan.challengeMptr, LayoutPlan.challengeMptr, h1, h2, dist]; omega

/-- The slots of the verifier's scalars are `dist s` bytes higher. -/
theorem theta_resize : (resize p s).addresses.thetaMptr = p.addresses.thetaMptr + dist s := by
  have h1 : (resize p s).addresses.userChallenges = p.addresses.userChallenges := rfl
  rw [LayoutPlan.thetaMptr, LayoutPlan.thetaMptr, h1, challenge_resize h0]; omega

/-- The evaluations are `dist s` bytes higher. -/
theorem evalPtr_resize (i : Nat) : (resize p s).evalPtr i = p.evalPtr i + dist s := by
  simp only [Plan.evalPtr, LayoutPlan.evalsMptr, LayoutPlan.window, theta_resize h0]; omega

/-- **The gates' addresses move by one distance** when the plan gets the sizes of its program. -/
theorem moved_resize : MovedQ (dist s) p.qWords.toQLayout (resize p s).qWords.toQLayout := by
  have h1 : ∀ (c : CommitSlot) (rot : Int), (resize p s).evalPtr? c rot =
      (p.evalPtr? c rot).map (· + dist s) := fun c rot => by
    simp only [Plan.evalPtr?, Option.map_map]
    change (p.protocol.evalIndex c rot).map _ = _
    congr 1; funext i; exact evalPtr_resize h0 s i
  refine { fixed := fun c r => h1 _ _, advice := fun c r => h1 _ _, committed := fun c r => h1 _ _,
           challenge := fun j => ?_, numCommitted := rfl, token := ?_ }
  · simp only [Plan.qWords, Plan.qLayout, Option.map_map, challenge_resize h0]
    change (p.protocol.challengePhases.flatten.idxOf? j).map _ = _
    congr 1; funext i; simp only [Function.comp]; omega
  · change (resize p s).addresses.slot .instanceEval = p.addresses.slot .instanceEval + dist s
    simp only [LayoutPlan.slot, theta_resize h0]; omega

end

/-! ### The words of the three families -/

/-- **The planner's tables have an entry for each part of the key**, whatever the sizes of the
    quotient are. -/
theorem wordCounts_plan {I : GenInput} {q : QuotientSizes} {p : Plan} (h : Checked I q p)
    (s : QuotientSizes) : WordCounts I.vk.cs I.vk.csDegree (resize p s).qWords := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Plan.qWords, Plan.sigmaPtrs, resize, h.protocol, ProtocolPlan.ofKey]
  · simp [Plan.qWords, Plan.productPtrs, resize, h.protocol, ProtocolPlan.ofKey,
      Schedule.permSets, Permutation.numChunksOf, divCeil]
  · simp only [Plan.qWords, Plan.lookupPtrs, resize, h.protocol, ProtocolPlan.ofKey,
      Schedule.helperCounts]
    apply List.ext_getElem <;> simp
  · simp [Plan.qWords, Plan.trashPtrs, resize, h.protocol, ProtocolPlan.ofKey]

/-- **The evaluations and challenges are above the first page of memory.** -/
theorem low_plan {p : Plan} {e : Expression (Fr r)} {x : NExpr} {cs : ConstraintSystem (Fr r)}
    (h : lowerN cs p.qWords.toQLayout e = .ok x) : ∀ a ∈ x.addrs, 0x100 ≤ a := by
  have hc : 0x100 ≤ p.addresses.challengeMptr := by
    have : p.addresses.payloadWords = 32 + p.quotient.consts + p.quotient.programWords +
      4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns := rfl
    rw [LayoutPlan.challengeMptr, this]; omega
  have hw : ∀ k c rot w, evalWord cs p.qWords.toQLayout k c rot = .ok (some (.at w)) →
      0x100 ≤ w := by
    have he : ∀ c rot w, p.evalPtr? c rot = some w → 0x100 ≤ w := by
      intro c rot w h
      obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [Plan.evalPtr, LayoutPlan.evalsMptr, LayoutPlan.window, LayoutPlan.thetaMptr]
      omega
    have ho : ∀ (o : Option Nat) (e : QError) w, (match o with
        | some a => .ok (some (.at a)) | none => .error e : Except QError (Option EvalWord)) =
        .ok (some (.at w)) → o = some w := by
      intro o e w h; cases o <;> cases h; rfl
    intro k c rot w h
    cases k with
    | advice => exact he _ _ _ (ho _ _ _ h)
    | fixed =>
      simp only [evalWord] at h
      split at h
      · cases h
      · exact he _ _ _ (ho _ _ _ h)
    | «instance» =>
      simp only [evalWord] at h
      split at h
      · exact he _ _ _ (ho _ _ _ h)
      · cases h
    | challenge =>
      obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 (ho _ _ _ h)
      omega
  have hq : ∀ b k c rot y, queryN cs p.qWords.toQLayout b k c rot = .ok y →
      ∀ a ∈ y.addrs, 0x100 ≤ a := by
    intro b k c rot y h a ha
    unfold queryN at h
    split at h
    · cases hv : evalWord cs p.qWords.toQLayout k c rot with
      | error e => rw [hv] at h; cases h
      | ok w =>
        rw [hv] at h
        cases w with
        | none => cases h; cases ha
        | some w =>
          cases h
          cases w with
          | «at» w => cases List.mem_singleton.1 ha; exact hw _ _ _ _ hv
          | sym s w => cases ha
    · cases h
  induction e generalizing x with
  | constant c => cases h; exact fun _ h => absurd h List.not_mem_nil
  | selector s => cases h
  | fixed q | advice q | «instance» q | challenge c => exact hq _ _ _ _ _ h
  | negated a ih | scaled a c ih =>
    obtain ⟨y, h1, h⟩ := bind_ok h
    cases h; exact (ih h1 : ∀ a ∈ y.addrs, 0x100 ≤ a)
  | sum a b iha ihb | product a b iha ihb =>
    obtain ⟨y, h1, h⟩ := bind_ok h
    obtain ⟨z, h2, h⟩ := bind_ok h
    cases h
    intro v hv
    exact (List.mem_append.1 hv).elim (iha h1 v) (ihb h2 v)

end Midfall.Proofs.Coverage.QuotientPlan
