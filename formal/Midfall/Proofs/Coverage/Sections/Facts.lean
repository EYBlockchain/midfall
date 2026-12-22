import Midfall.Proofs.Coverage.Sections.Counts
import Midfall.Proofs.Coverage.Sections.Lin
import Midfall.Proofs.Coverage.Sections.QuotientPlan.DirectBounds
import Midfall.Proofs.Coverage.Sections.Records
import Midfall.Proofs.Coverage.Sections.Transcript.OfPlan

/-!
# Midfall.Proofs.Coverage.Sections.Facts: the sizes of a built plan

## Purpose
Task F1 of `docs/COVERAGE.md`. The sections of the main block need that memory ends below `2^32`,
that some tables fit, and that the calldata is short. This file proves it for every plan that the
generator builds, from bounds on the key that a reader can check. Layer: coverage (SPEC §3, §11).

## Main definitions
* `MapSizes l`: the sizes that bound a memory map; `QuotientSmall q`: those of the quotient.
* `Sized p`: **what the sections need of the sizes of a plan.**

## Main statements
* `traceMptr_lt`: memory ends below `2^32` in a map with bounded sizes.
* `evals_lt`: with the interpreter **the evaluations start below `2^16`.**
* `BuildOf.small`: **the sizes of the quotient of a built plan**, for either option.
* `BuildOf.sized`: **the sizes of a built plan**, from four plain conditions on the key and the
  condition on the quotient.
* `LinFacts.of_plan`: the facts of the section on the linearization, for every plan.

## Proof strategy
The counts of the key bound everything that the proof and the key put in memory, except what the
quotient needs. With the direct quotient its condition `DirectOk` bounds that (`direct_small`). The
interpreter's program is bounded by its own addresses: it has two bytes for each, and a
gate that reads an advice cell needs the address of an evaluation. The evaluations are after the
program, so the program ends below `2^16`. A key without gate polynomials has a program of at most
two instructions. The regions after the evaluations have sizes of their own: the interpreter's state
and stack, bounded by the counts and the length of the program; and the tables and multiplications
of the opening, bounded by the planner's test of the tables and by the number of point sets.

## Assumptions
None.

## Not covered
Keys with gate polynomials none of which reads an advice cell. The planner has no test
against them, and nothing in this file bounds their program; the proposed `Supported` leaves them
out.

## References
`Midfall/Gen/MemoryMap.lean` (`traceMptr`), `Midfall/Gen/Plan/Blocks.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall.Ir Midfall.Halo2 Midfall.Reference Midfall.Reference.Schedule Midfall.Gen Midfall.Spec

/-! ### The memory map -/

/-- **The sizes that bound a memory map.** -/
structure MapSizes (l : LayoutPlan) : Prop where
  /-- Where the evaluations start: after the transcript, the key and the challenges. -/
  evals : l.evalsMptr ≤ 2 ^ 25
  /-- The evaluations of the proof. -/
  numEvals : l.numEvals ≤ 2 ^ 17
  /-- The commitments of the proof. -/
  coms : l.commitmentG1s ≤ 2 ^ 16 + 1
  /-- The terms of the linearized commitment. -/
  lin : l.numQuotients + l.numSimpleSelectors ≤ 2 ^ 15 + 1
  /-- The table of the Lagrange section has room. -/
  inputs : max l.numInstances 1 + l.rotationLast + 1 ≤ 175
  /-- The quotient's state, with the powers of `y`. -/
  state : l.quotientStateWords ≤ 2 ^ 20
  /-- The interpreter's stack, or the scratch of the direct quotient. -/
  stack : l.quotientStackWords ≤ 2 ^ 20
  /-- The largest fixed table of the opening: 65 polynomials at 56 points. -/
  table : l.qEvalSourceWords ≤ 65 * 56
  /-- The multi-scalar multiplication of a set. -/
  setTerms : l.qComTraceTerms ≤ 520 * (l.numQuotients + l.numSimpleSelectors + 1) + 1
  /-- The last multi-scalar multiplication: 8 sets of 65 polynomials, each of which may be the
      linearized one, and one more term. -/
  msmTerms : l.finalMsmTerms ≤ 520 * (l.numQuotients + l.numSimpleSelectors + 1) + 1
  /-- The multiplication of the accumulator: no scalar for a fixed base. -/
  accTerms : l.accMsmTerms ≤ 1

/-- **The sizes of a quotient that fits**, for either way to compute it. -/
structure QuotientSmall (q : QuotientSizes) : Prop where
  /-- The constants and the program, in the key's payload. -/
  words : q.consts + q.programWords ≤ 2 ^ 16
  /-- The powers of `y`. -/
  powers : q.powers ≤ 2 ^ 16 + 2
  /-- The stack or the scratch. -/
  stack : q.stack ≤ 2 ^ 18

/-- **What is before the evaluations**: the transcript, the selectors' returns, the payload, the
    challenges and the 220 named words. -/
theorem before_evals (l : LayoutPlan) :
    l.low + 32 * l.transcriptWords ≤ l.vkMptr ∧ l.low + 32 * (2 + l.numSimpleSelectors) ≤ l.vkMptr ∧
    l.vkMptr + 32 * l.payloadWords + 32 * l.userChallenges + 32 * 220 = l.evalsMptr := by
  refine ⟨transcriptEnd_le l, ?_, rfl⟩
  simp only [LayoutPlan.vkMptr, List.foldl, LayoutPlan.quotientReturnBytes]; omega

/-- The ends of the 22 regions, in the order of `LayoutPlan.traceMptr`. -/
def ends (p : LayoutPlan) : List Nat :=
  [p.low + pairingBytes, p.transcriptEnd, p.pcsLowEnd, p.low + 32,
   p.low + p.quotientReturnBytes, p.finalPairingEnd, p.vkMptr - 8 * 32 + modexpBytes,
   p.challengeMptr, p.thetaMptr, p.window .rotPoints, p.window .g1Identity + Gen.g1Bytes,
   p.commsBase, p.selectorAccMptr, p.quotientTmp, p.selectorAccMptr + p.batchInvertBytes,
   p.quotientTmp + 32 * p.quotientStateWords + max (32 * p.quotientStackWords) modexpBytes,
   p.quotientTmp + 32 * p.qEvalSourceWords, p.quotientTmp + msmPairBytes * p.qComTraceTerms,
   p.quotientTmp + msmPairBytes * p.finalMsmTerms, p.selectorAccMptr + p.smokeBytes,
   max p.selectorAccMptr 0x7000 + msmPairBytes * p.accMsmTerms,
   p.pairingBatchStart + (pairingBytes - 2 * Gen.g1Bytes + 32)]

/-- **Memory ends below `2^32`.** `quotientTmp`, the last address in the order of the map, is below
    `2^26`, by the four bounds on counts. Each region after it has a bounded size. The largest is
    the multi-scalar multiplication, with `520 * 32770 + 1` pairs of 160 bytes. -/
theorem traceMptr_lt {l : LayoutPlan} (h : MapSizes l) : l.traceMptr < 2 ^ 32 := by
  obtain ⟨h1, a1, a2, a3, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨b1, b2, b3⟩ := before_evals l
  have c1 : l.commsBase = l.evalsMptr + 32 * l.numEvals := rfl
  have c2 : l.selectorAccMptr = l.commsBase + 128 * l.commitmentG1s := rfl
  have c3 : l.quotientTmp = l.selectorAccMptr + 32 * l.numSimpleSelectors := rfl
  have c4 : l.challengeMptr = l.vkMptr + 32 * l.payloadWords := rfl
  have c5 : l.thetaMptr = l.challengeMptr + 32 * l.userChallenges := rfl
  have c6 : l.batchInvertBytes ≤ 192 + 32 * 175 := by
    simp only [LayoutPlan.batchInvertBytes, modexpBytes]; split <;> omega
  have c7 : l.smokeBytes ≤ 160 * (520 * 32770 + 1) := by
    refine Nat.mul_le_mul_left _ (foldl_max_le (Nat.zero_le _) fun x hx => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  have q1 : l.quotientTmp ≤ 2 ^ 26 := by omega
  have q2 : l.selectorAccMptr ≤ l.quotientTmp := by omega
  have q3 : l.low + 32 ≤ l.vkMptr ∧ l.vkMptr ≤ l.evalsMptr := by omega
  have q5 : l.qComTraceTerms ≤ 520 * 32770 + 1 ∧ l.finalMsmTerms ≤ 520 * 32770 + 1 := by omega
  have q6 : l.transcriptEnd ≤ l.vkMptr := b1
  have q7 : l.commsBase ≤ l.quotientTmp ∧ l.thetaMptr ≤ l.evalsMptr ∧
      l.challengeMptr ≤ l.evalsMptr := by omega
  have e1 : pairingBytes = 768 ∧ modexpBytes = 192 ∧ msmPairBytes = 160 ∧ Gen.g1Bytes = 128 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hmax : List.foldl max 0 (ends l) ≤ 4294967264 := by
    refine foldl_max_le (Nat.zero_le _) ?_
    clear b1 b2 b3 c1 c2 c3 c4 c5
    simp only [ends, LayoutPlan.pairingBatchStart, LayoutPlan.finalPairingEnd,
      LayoutPlan.pcsLowEnd, LayoutPlan.finalPairingStart, LayoutPlan.window, Window.word,
      LayoutPlan.quotientReturnBytes, e1,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    and_intros <;> omega
  have hdef : l.traceMptr = (List.foldl max 0 (ends l) + 31) / 32 * 32 := rfl
  rw [hdef]
  omega

/-! ### The sizes of a plan -/

/-- A sum is at most the length times a bound of the elements. -/
theorem sum_le_mul {l : List Nat} {b : Nat} (h : ∀ x ∈ l, x ≤ b) : l.sum ≤ l.length * b := by
  have := List.sum_le_length_nsmul l b h
  simpa using this

/-- A commitment of the schedule gives at most the terms of the linearized one, and one. -/
theorem comTerms_le (S : OpeningSchedule) (c : ComRef) : S.comTerms c ≤ S.linTerms + 1 := by
  cases c <;> simp [OpeningSchedule.comTerms]

section
variable {I : GenInput} {q : QuotientSizes} {p : Plan} (hp : Plan.of I q = .ok p)
include hp

/-- **The table of the Lagrange section fits** its room of 175 words: the planner refused the other
    keys (`PlanError.lagrangeTable`). -/
theorem plan_lagrange : max p.ni 1 + p.protocol.rotationLast + 1 ≤ 175 := by
  have h := checked_of_plan hp
  rw [h.protocol, Plan.ni, h.input]
  exact h.table

/-- The domain has at most `2^32` rows. -/
theorem plan_domain : p.protocol.k ≤ 32 := by
  rw [(checked_of_plan hp).protocol]
  exact domainOk_le (checked_of_plan hp).domain

/-- **The tables of the opening**, for a plan with at most eight point sets: the planner's own test
    (`windowNeeds`) bounds the polynomials of a set by 65 and the rotations of all sets by 56. -/
theorem plan_tables (h8 : p.sets.length ≤ 8) :
    p.layout.qEvalSourceWords ≤ 65 * 56 ∧
    p.layout.qComTraceTerms ≤
      520 * (p.layout.numQuotients + p.layout.numSimpleSelectors + 1) + 1 ∧
    p.layout.finalMsmTerms ≤
      520 * (p.layout.numQuotients + p.layout.numSimpleSelectors + 1) + 1 := by
  have hw := (checked_of_plan hp).room
  simp only [windowNeeds, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at hw
  obtain ⟨-, w2, w3⟩ := hw
  have w2 : ∀ s ∈ p.sets, s.coms.length ≤ 65 := fun s hs =>
    ((le_foldl_max _ 0).2 _ (List.mem_map_of_mem hs)).trans w2
  have hlin : p.opening.linTerms = p.layout.numQuotients +
      p.layout.numSimpleSelectors := by
    show p.protocol.limbs + (p.protocol.selectors.map p.fixedCom).length = _
    rw [List.length_map]; rfl
  have hset : ∀ P ∈ p.opening.sets, P.coms.length ≤ 65 ∧ P.rots.length ≤ 56 ∧
      ∀ c ∈ P.coms, c.evals.length = P.rots.length := by
    intro P hP
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (hP : P ∈ p.sets.map _)
    refine ⟨by simpa using w2 s hs, ?_, fun c hc => ?_⟩
    · exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f := fun s : PointSet => s.rots.length) hs)).trans w3
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hc
      simp
  have hnum : p.opening.sets.length ≤ 8 := by
    show (p.sets.map _).length ≤ 8
    rwa [List.length_map]
  have hcoms : ∀ P ∈ p.opening.sets, (P.coms.map (p.opening.comTerms ·.com)).sum ≤
      65 * (p.opening.linTerms + 1) := by
    intro P hP
    refine (sum_le_mul fun x hx => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      exact comTerms_le _ _
    · rw [List.length_map]; exact (hset P hP).1
  refine ⟨foldl_max_le (Nat.zero_le _) fun x hx => ?_, foldl_max_le (Nat.zero_le _) fun x hx => ?_,
    ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨⟨P, s⟩, hP, hx⟩ := List.mem_filterMap.1 ht
    have hr : t = (evalTab s, p.opening.tab P) := by
      dsimp only at hx
      split at hx
      · exact (Option.some.inj hx).symm
      · cases hx
    subst hr
    obtain ⟨h1, h2, h3⟩ := hset P (List.fst_mem_of_mem_zipIdx hP)
    simp only [OpeningSchedule.tab, OpeningSet.refs, List.length_map, List.length_flatMap]
    refine (sum_le_mul (b := 56) fun x hx => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      rw [h3 c hc]; exact h2
    · rw [List.length_map]; exact h1
  · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
    have := hcoms P hP
    rw [hlin] at this; omega
  · show (p.opening.entries.map _).sum + 1 ≤ _
    have h1 : p.opening.entries.length ≤ 520 := by
      simp only [OpeningSchedule.entries, List.length_flatMap, List.length_map, List.length_zipIdx]
      refine (sum_le_mul (b := 65) fun x hx => ?_).trans ?_
      · obtain ⟨⟨P, s⟩, hP, rfl⟩ := List.mem_map.1 hx
        exact (hset P (List.fst_mem_of_mem_zipIdx hP)).1
      · rw [List.length_map, List.length_zipIdx]; omega
    have h2 := sum_le_mul (l := p.opening.entries.map fun e => p.opening.comTerms e.2.2)
      (b := p.opening.linTerms + 1) fun x hx => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        exact comTerms_le _ _
    rw [List.length_map] at h2
    have h3 := h2.trans (Nat.mul_le_mul_right _ h1)
    rw [hlin] at h3
    exact Nat.succ_le_succ h3

/-- The counts of a plan, bounded by the size `S` of its key: `CountsLe` for its memory map. -/
theorem plan_counts {S : Nat} (hS : keySize I.vk ≤ S) :
    p.layout.totalAdvices ≤ S ∧ p.layout.userChallenges ≤ S ∧
    p.layout.commitmentG1s ≤ 2 * S + 1 ∧ p.layout.numEvals ≤ 4 * S ∧
    p.layout.numQuotients + p.layout.numSimpleSelectors ≤ S + 1 ∧
    p.layout.payloadWords ≤ 32 + p.quotient.consts + p.quotient.programWords + 4 * S := by
  obtain ⟨P, sets, -, -, rfl⟩ := plan_eq hp
  obtain rfl : P = listsOf I := (checked_of_plan hp).protocol
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := counts_ofKey (checked_of_plan hp).counts
  have e1 : ((listsOf I).advicePhases.map List.length).sum =
      (listsOf I).advicePhases.flatten.length := List.length_flatten.symm
  refine ⟨?_, c2.trans hS, ?_, c4.trans (Nat.mul_le_mul_left 4 hS), c5.trans (by omega), ?_⟩
  · show ((listsOf I).advicePhases.map List.length).sum ≤ S
    rw [e1]; exact c1.trans hS
  · show ((listsOf I).advicePhases.map List.length).sum + (listsOf I).helpers.length +
      (listsOf I).permSets + (listsOf I).helpers.sum + (listsOf I).helpers.length +
      (listsOf I).trash + (listsOf I).limbs ≤ _
    rw [e1]; simp only [listsOf] at c3 ⊢; omega
  · show 32 + q.consts + q.programWords + 4 * (listsOf I).fixedColumns +
      4 * (listsOf I).permColumns ≤ _
    simp only [listsOf] at c6 ⊢; omega

/-- **A plan's memory map has bounded sizes.** Hypotheses:
    * `hS`: the key has at most `2^15` parts (`keySize`).
    * `h8`: at most eight point sets; `ht`: no scalar for a fixed base.
    * `hz`: the quotient has bounded sizes. -/
theorem MapSizes.of_plan (hS : keySize I.vk ≤ 2 ^ 15) (h8 : p.sets.length ≤ 8)
    (ht : p.accTail = 0) (hz : QuotientSmall p.quotient) : MapSizes p.layout := by
  obtain ⟨hc, hq, hs⟩ := hz
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := plan_counts hp hS
  obtain ⟨t1, t2, t3⟩ := plan_tables hp h8
  have hl := plan_lagrange hp
  have hv : p.layout.vkMptr ≤ 2 ^ 24 := by
    have hlow : p.layout.low ≤ 0x1000 := by
      show lowBase _ ≤ _
      cases p.layout.mode <;> decide
    have h0 : p.layout.userAdvices.headD 0 ≤ p.layout.totalAdvices := by
      unfold LayoutPlan.totalAdvices
      cases p.layout.userAdvices <;> simp
    have hset : p.layout.numPointSets = p.sets.length := rfl
    have hni : p.layout.numInstances = p.ni := rfl
    have hg : Gen.g1Bytes = 128 := rfl
    have hpb : pairingBytes = 768 := rfl
    have hw : p.layout.transcriptWords ≤ 400000 := by
      simp only [LayoutPlan.transcriptWords, hg]; omega
    refine foldl_max_le (Nat.zero_le _) ?_
    simp only [LayoutPlan.transcriptEnd, LayoutPlan.pcsLowEnd, LayoutPlan.finalPairingEnd,
      LayoutPlan.finalPairingStart, LayoutPlan.quotientReturnBytes, hpb, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    and_intros <;> omega
  obtain ⟨-, -, b3⟩ := before_evals p.layout
  refine ⟨by omega, c4, by omega, c5, hl, ?_, ?_, t1, t2, t3, ?_⟩
  · show 2 + p.quotient.powers ≤ _; omega
  · show p.quotient.stack ≤ _; omega
  · show (if p.input.config.accumulator.isSome then p.accTail + 1 else 0) ≤ 1
    rw [ht]; split <;> omega
end

/-! ### The conditions of the sections -/

/-- **The facts of the linearization hold for every plan**: its two slots are among the 220 named
    words at `THETA_MPTR`, which are in `data`. `hk`: the domain is small (`Sized.k`). -/
theorem LinFacts.of_plan (p : Plan) (hk : p.protocol.k < 256) :
    LinFacts p.layout.mainMap p.lin := by
  obtain ⟨b1, b2, b3, -⟩ := mapBases p.layout
  have hx : p.lin.xMptr = p.layout.thetaMptr + 32 * ThetaSlot.x.word := rfl
  have hq : p.lin.quotMptr = p.layout.thetaMptr + 32 * ThetaSlot.quotient.word := rfl
  have wx : ThetaSlot.x.word ≤ 100 := by decide
  have wq : ThetaSlot.quotient.word ≤ 100 := by decide
  have hd : p.layout.mainMap.dataBase = p.layout.challengeMptr := rfl
  have hs : p.layout.mainMap.sel = p.layout.commsBase + 128 * p.layout.commitmentG1s := rfl
  refine ⟨rfl, ?_, ?_, lt_trans hk (by decide)⟩ <;> rw [hd, hs] <;> omega

/-- **The size conditions on a plan** that the sections of the main block need. `BuildOf.sized`
    proves them for every plan that the generator builds from a key with the plain bounds. -/
structure Sized (p : Plan) : Prop where
  /-- `TRACE_MPTR`, the end of memory in use, is below `2^32`. -/
  top : p.layout.traceMptr < 2 ^ 32
  /-- The table of the Lagrange section (`p.lagrange.den + 1` words from theta word 26) ends at or
      before the window word of the evaluations' positions (theta word 201). -/
  lagrange : max p.ni 1 + p.protocol.rotationLast + 1 ≤ 175
  /-- At most eight point sets: the memory map names eight tables. -/
  sets : p.sets.length ≤ 8
  /-- The calldata is shorter than `2^64` bytes. -/
  calldata : 0x84 + p.layout.proofLen + 32 * p.ni < 2 ^ 64
  /-- What is absorbed before the first challenge fits the transcript buffer. Neither the planner
      nor the Rust generator tests it. -/
  firstRun : FirstRunFits p
  /-- The domain's logarithm is below 256. -/
  k : p.protocol.k < 256

/-! ### The interpreter's program -/

section
variable {H : Hash} {p₀ p : Plan} {q : CompiledQuotient} (hq : p.compile H = .ok q)
include hq

/-- **With the interpreter the evaluations of a plan start below `2^16`**, if some gate reads an
    advice cell: the quotient's program has two bytes for the address of that evaluation, and the
    planner compiled it. -/
theorem evals_lt (ha : gatesReadAdvice p.input.vk.cs = true) : p.layout.evalsMptr < 2 ^ 16 := by
  obtain ⟨c, hc, -⟩ := bind_ok hq
  obtain ⟨col, rot, a, h1, h2⟩ := advice_addr hc ha
  obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1
    (h1 : (p.protocol.evalIndex (.advice 0 col) rot).map p.evalPtr = some a)
  have h3 : p.layout.evalsMptr + 32 * i < 65536 := h2
  omega

/-- **The program of a plan and its constants have at most `2^12` words**, if there is no gate
    polynomial or one of them reads an advice cell. In the second case they are in memory before the
    evaluations, which start below `2^16`. `hs`: the plan has the sizes of its program. -/
theorem program_le (hs : p₀.withSizes = .ok p) (hg : GatesRead p.input.vk.cs) :
    p.quotient.consts + p.quotient.programWords ≤ 2 ^ 12 := by
  rcases hg with h0 | ha
  · obtain ⟨h1, h2⟩ := sizes_of_withSizes hs
    have hi : p.input = p₀.input := by rw [h2]
    rw [hi] at h0
    obtain ⟨h1, h2⟩ := sizes_empty h1 h0
    simp only [QuotientSizes.programWords]; omega
  · have hE := evals_lt hq ha
    obtain ⟨-, -, b3⟩ := before_evals p.layout
    have : p.layout.payloadWords = vkHeaderWords + p.quotient.consts + p.quotient.programWords +
      4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns := rfl
    omega
end

/-! ### The sizes of a built plan -/

section
variable {H : Hash} {I : GenInput} {R : Contracts} {p₀ : Plan} {c : QuotientCode}
  {Q : QuotientSection} (h : BuildOf H I R p₀ c Q)
include h

/-- **The quotient of a built plan has bounded sizes**, for either option. Hypotheses:
    * `hQ`: the condition of the option on the key. The direct quotient needs its bounds on the
      constants and the vectors; the interpreter does not use it.
    * `hg`: if there is a gate polynomial, one of them reads an advice cell. Only the interpreter
      needs it.
    * `hk`: the counts of the key add up to at most `2^15`. -/
theorem BuildOf.small (hQ : QuotientSupported I) (hg : GatesRead I.vk.cs)
    (hk : keyTerms I.vk.cs ≤ 2 ^ 15) : QuotientSmall R.plan.quotient := by
  cases h.quot with
  | vm hs hq _ _ =>
      have h1 := program_le hq hs (h.input ▸ hg)
      obtain ⟨h2, h3⟩ := sizes_of_withSizes hs
      have hi : R.plan.input = _ := congrArg Plan.input h3
      obtain ⟨s1, s2⟩ := sizes_le h2
      rw [← show R.plan.input = _ from hi, h.input] at s1 s2
      have hlen : R.plan.quotient.len ≤ 32 * R.plan.quotient.programWords := by
        simp only [QuotientSizes.programWords]; omega
      exact ⟨by omega, by omega, by omega⟩
  | @direct d hd ho =>
      obtain ⟨s, hs⟩ := h.plan_eq
      have hC := checked_of_plan h.plan₀
      rw [h.input] at ho
      simp only [QuotientSupported, ho] at hQ
      rw [hs] at hd
      obtain ⟨d1, d2, d3, d4⟩ := QuotientPlan.direct_small hC (hQ _ h.plan₀) hd
      rw [hs]
      have hw : (0 + 31) / 32 = 0 := rfl
      refine ⟨?_, ?_, ?_⟩
      · change s.consts + (s.len + 31) / 32 ≤ _
        rw [d2]; omega
      · change s.powers ≤ _; omega
      · change s.stack ≤ _; omega

/-- **F1. The sizes of a built plan.** Hypotheses, all conditions on the key:
    * `hQ`: the condition on the quotient, for the option of the input.
    * `hg`: if there is a gate polynomial, one of them reads an advice cell.
    * `hk`: the counts of the key add up to at most `2^15` (`keySize`).
    * `hs`: the queries fall in at most eight sets of rotations.
    * `hf`: at most 67 public inputs, or one advice phase, or a challenge after the first phase.
    * Used for `sectionsOk_plan`, for the calldata positions and for the end of memory. -/
theorem BuildOf.sized (hQ : QuotientSupported I) (hg : GatesRead I.vk.cs)
    (hk : keySize I.vk ≤ 2 ^ 15) (hs : (rotationSets (openingQueries I)).card ≤ 8)
    (hf : I.ni ≤ 67 ∨ I.vk.cs.phases.length ≤ 1 ∨ phaseChallenges I.vk.cs ⟨0⟩ ≠ []) :
    Sized R.plan := by
  have h8 : R.plan.sets.length ≤ 8 := (plan_setsOf h.plan_of).length.trans_le hs
  have hk' : keyTerms I.vk.cs ≤ 2 ^ 15 := by simp only [keySize] at hk; omega
  have hm : MapSizes R.plan.layout := .of_plan h.plan_of hk h8 h.tail (h.small hQ hg hk')
  have hl := plan_lagrange h.plan_of
  refine ⟨traceMptr_lt hm, hl, h8, ?_, FirstRunFits.of_input _ h.plan_of hf,
    (plan_domain h.plan_of).trans_lt (by decide)⟩
  have b1 := hm.coms
  have b2 := hm.numEvals
  have b3 : R.plan.layout.proofLen = 128 * (R.plan.layout.commitmentG1s + 2) +
      32 * (R.plan.layout.numEvals + R.plan.sets.length) := rfl
  omega
end

end Midfall.Proofs.Coverage
