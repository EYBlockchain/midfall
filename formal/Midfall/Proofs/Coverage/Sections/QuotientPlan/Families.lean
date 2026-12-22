import Midfall.Gen.Plan.Quotient.Certificate
import Midfall.Gen.Plan.Schedule
import Midfall.Proofs.Coverage.Sections.QuotientPlan.Condition

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.Families: permutation, lookups and trash arguments

## Purpose
The parts of the quotient after the gates are generated for every key whose polynomials can be read:
their plans, the certificate, and the size of their scratch. Layer: coverage (SPEC §3, §11).

## Main definitions
* `WordCounts`: the planner's tables have one entry for each part of the key.
* `Lowered`: the polynomials of the three families have their evaluations.
* `chunkSizes`: the sizes of a lookup's chunks, from the key.

## Main statements
* `permPlan_total`, `lookupPlans_total`, `trashTerms_total`: the plans exist.
* `permPlan_len`, `lookupPlans_len`: their lengths come from the key.
* `certificateHash_total`: the certificate's hash exists and is a word.
* `scratchWords_eq`: the scratch depends on the numbers of columns, sets and chunks only.

## Proof strategy
Each function reads one polynomial after the other and pairs it with an entry of a table; it fails
only when a polynomial cannot be read or a table is too short. The lengths are read off a successful
run.

## Assumptions
`2 < deg`, which `compilable` gives (`degree_gt`), and any successful count of the identities
(`degree_of_counts`); every lookup can be cut into chunks.

## Not covered
Nothing.

## References
`Midfall/Gen/Plan/Quotient/Plans.lean`, `Certificate.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2
open Midfall.Proofs.Quotient

section
variable {p : ℕ} {cs : ConstraintSystem (Fr p)} {deg : Nat} {W : QWords}

/-! ### The tables have an entry for each part of the key -/

/-- **The number of words of the permutation, the lookups and the trash arguments** is that of the
    key: a permutation evaluation for each column, the products of each set, the words of each
    lookup with a helper for each chunk, and one evaluation for each trash argument. -/
structure WordCounts (cs : ConstraintSystem (Fr p)) (deg : Nat) (W : QWords) : Prop where
  /-- The permutation evaluations. -/
  sigmas : W.sigmas.length = cs.permutation.columns.size
  /-- The products of the sets. -/
  zs : W.zs.length = (cs.permutation.columns.size + (deg - 2) - 1) / (deg - 2)
  /-- The lookups and their helpers. -/
  lookups : W.lookups.map (·.2.1.length) =
    cs.lookups.toList.map (Reference.Schedule.helperCount deg)
  /-- The trash evaluations. -/
  trash : W.trash.length = cs.trashcans.size

/-- **The polynomials of the three families have their evaluations.** -/
structure Lowered (cs : ConstraintSystem (Fr p)) (deg : Nat) (L : QLayout) : Prop where
  /-- The lookups' and the trash arguments' polynomials. -/
  polys : ∀ e ∈ otherPolys cs deg, ∃ x, lowerN cs L e = .ok x
  /-- The columns of the permutation. -/
  columns : ∀ c ∈ cs.permutation.columns.toList, ∃ w, evalWord cs L (colKind c) c.index 0 = .ok w

/-- The condition says so for the first compilation. -/
theorem _root_.Midfall.Gen.Quotient.QuotientOk.lowered (h : QuotientOk cs deg W) :
    Lowered cs deg W.toQLayout :=
  ⟨fun e he => isSome_ok (h.others e he), fun c hc => isSome_ok (h.columns c hc)⟩

/-- The moved table has the evaluations that the table has. -/
theorem Lowered.up {d : Nat} {L L' : QLayout} (h : Lowered cs deg L) (hm : MovedQ d L L') :
    Lowered cs deg L' :=
  ⟨fun e he => by obtain ⟨x, hx⟩ := h.polys e he; exact ⟨_, by rw [lowerN_up hm, hx]; rfl⟩,
    fun c hc => by obtain ⟨x, hx⟩ := h.columns c hc; exact ⟨_, by rw [evalWord_up hm, hx]; rfl⟩⟩

/-- The other identities can be counted. -/
theorem counts_ok {L : QLayout} {forms : List Form} (h : compilable cs deg L forms = true) :
    ∃ n, countsOf cs deg = .ok n := by
  unfold compilable at h
  split at h
  · next n _ hn => exact ⟨_, hn⟩
  · cases h

/-- The degree is at least 3 when the other identities can be counted. -/
theorem degree_of_counts {n : Counts}
    (h : countsOf cs deg = .ok n) : 2 < deg := by
  obtain ⟨a, hc, -⟩ := bind_ok h
  unfold permCount at hc
  split at hc
  · cases hc
  · omega

/-- The degree is at least 3. -/
theorem degree_gt {L : QLayout} {forms : List Form} (h : compilable cs deg L forms = true) :
    2 < deg := by
  obtain ⟨n, hn⟩ := counts_ok h
  exact degree_of_counts hn

/-! ### The permutation -/

/-- **The lengths in the plan of the permutation argument**, from the key. -/
theorem permPlan_len {P : PermPlan}
    (h : permPlan cs deg W = .ok P) : P.vals.length = cs.permutation.columns.size ∧
      P.zs.length = (cs.permutation.columns.size + (deg - 2) - 1) / (deg - 2) := by
  obtain ⟨vals, hv, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ite_ok h
  obtain ⟨-, h⟩ := ite_ok h
  obtain ⟨h3, h⟩ := ite_ok h
  rw [not_not] at h3
  cases h
  have h1 := (mapM_ok hv).length_eq
  rw [Array.length_toList] at h1 h3
  exact ⟨h1.symm, by rw [List.length_map, h3]⟩

/-- **The permutation has a plan.** -/
theorem permPlan_total (hd : 2 < deg) (hW : WordCounts cs deg W)
    (hL : Lowered cs deg W.toQLayout) : ∃ P, permPlan cs deg W = .ok P := by
  obtain ⟨vals, hv⟩ := mapM_total (l := cs.permutation.columns.toList)
    (f := fun c => liftQ (evalWord cs W.toQLayout (colKind c) c.index 0)) fun c hc => by
      obtain ⟨w, hw⟩ := hL.columns c hc
      exact ⟨w, by rw [hw]; rfl⟩
  have h1 : deg - 2 ≠ 0 := by omega
  have h2 := hW.sigmas
  have h3 := hW.zs
  rw [← Array.length_toList] at h2 h3
  unfold permPlan
  simp only [hv, bind, Except.bind, h1, h2, h3, ne_eq, not_true_eq_false, ite_false]
  exact ⟨_, rfl⟩

/-! ### The lookups -/

/-- A list of polynomials can be read when each one can. -/
theorem lowerAll_total {es : Array (Expression (Fr p))}
    (h : ∀ e ∈ es.toList, ∃ x, lowerN cs W.toQLayout e = .ok x) :
    ∃ r, lowerAll cs W es = .ok r :=
  mapM_total fun e he => by obtain ⟨x, hx⟩ := h e he; exact ⟨x, by rw [hx]; rfl⟩

/-- The sizes of the chunks of a lookup, from the key. -/
def chunkSizes (deg : Nat) (l : LogupBatchedArgument (Fr p)) : List Nat :=
  match l.chunkByDegree deg with
  | .ok c => c.inputExpressionChunks.toList.map (·.size)
  | .error _ => []

/-- **The lengths in the plans of the lookups**, from the key. -/
theorem lookupPlans_len {ls : List LookupPlan} (h : lookupPlans cs deg W = .ok ls) :
    ls.map (fun l => l.chunks.map List.length) = cs.lookups.toList.map (chunkSizes deg) := by
  -- Strategy: position by position. A chunk's plan has one entry for each input of the chunk.
  obtain ⟨h0, h⟩ := ite_ok h
  rw [not_not] at h0
  have hm := mapM_ok h
  have hl := hm.length_eq
  rw [List.length_zipIdx, List.length_zip, h0, Nat.min_self] at hl
  refine List.ext_getElem (by simp only [List.length_map]; exact hl.symm) fun i h1 h2 => ?_
  rw [List.length_map] at h1 h2
  rw [List.getElem_map, List.getElem_map]
  have hx := List.forall₂_iff_get.1 hm |>.2 i (by
    rw [List.length_zipIdx, List.length_zip, h0, Nat.min_self]; exact h2) h1
  simp only [List.get_eq_getElem, List.getElem_zipIdx, List.getElem_zip] at hx
  generalize cs.lookups.toList[i] = l at hx ⊢
  unfold lookupPlan at hx
  unfold chunkSizes
  cases hc : l.chunkByDegree deg with
  | error e => rw [hc] at hx; cases hx
  | ok c =>
  rw [hc] at hx
  obtain ⟨_, hc', hx⟩ := bind_ok hx
  cases hc'
  obtain ⟨chunks, hch, hx⟩ := bind_ok hx
  obtain ⟨-, hx⟩ := ite_ok hx
  obtain ⟨t, -, hx⟩ := bind_ok hx
  obtain ⟨sel, -, hx⟩ := bind_ok hx
  rw [← Except.ok.inj hx]
  have hm := mapM_ok hch
  change chunks.map List.length = c.inputExpressionChunks.toList.map (·.size)
  generalize c.inputExpressionChunks.toList = l at hm
  clear * - hm
  induction hm with
  | nil => rfl
  | cons h1 _ ih =>
      rw [List.map_cons, List.map_cons, ih, ← (mapM_ok h1).length_eq, Array.length_toList]

/-- **One lookup has its plan**, when its polynomials have their evaluations. -/
theorem lookupPlan_total {i : Nat} {l : LogupBatchedArgument (Fr p)}
    {w : Nat × List Nat × Nat × Nat} (hl : l ∈ cs.lookups.toList)
    (hc : ∃ c, l.chunkByDegree deg = .ok c)
    (hw : w.2.1.length = Reference.Schedule.helperCount deg l)
    (hL : Lowered cs deg W.toQLayout) :
    ∃ P, lookupPlan cs deg W i l w = .ok P := by
  obtain ⟨c, hc⟩ := hc
  have hp : ∀ e, (e ∈ c.inputExpressionChunks.toList.flatMap (fun ins =>
      ins.toList.flatMap (·.toList)) ++ (c.selector :: c.tableExpressions.toList)) →
      ∃ x, lowerN cs W.toQLayout e = .ok x := fun e he => hL.polys e (by
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨l, hl, ?_⟩)
    rw [hc]; exact he)
  obtain ⟨chunks, h1⟩ := mapM_total (l := c.inputExpressionChunks.toList)
    (f := fun ins => ins.toList.mapM (lowerAll cs W)) fun ins hi =>
      mapM_total fun es he => lowerAll_total fun e h => hp e (List.mem_append_left _
        (List.mem_flatMap.2 ⟨ins, hi, List.mem_flatMap.2 ⟨es, he, h⟩⟩))
  obtain ⟨table, h2⟩ := lowerAll_total (W := W) (es := c.tableExpressions) fun e h =>
    hp e (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  obtain ⟨sel, h3⟩ := hp c.selector (List.mem_append_right _ (List.mem_cons_self ..))
  have h4 : w.2.1.length = chunks.length := by
    rw [hw, Reference.Schedule.helperCount, hc, ← (mapM_ok h1).length_eq]
    exact Array.length_toList.symm
  unfold lookupPlan
  simp only [hc, h1, h2, h3, h4, bind, Except.bind, ne_eq, not_true_eq_false, ite_false, liftQ,
    Except.mapError]
  exact ⟨_, rfl⟩

/-- **Every lookup has a plan.** -/
theorem lookupPlans_total (hW : WordCounts cs deg W) (hL : Lowered cs deg W.toQLayout)
    (hc : ∀ l ∈ cs.lookups.toList, ∃ c, l.chunkByDegree deg = .ok c) :
    ∃ ls, lookupPlans cs deg W = .ok ls := by
  have h0 : W.lookups.length = cs.lookups.toList.length := by
    have := congrArg List.length hW.lookups; simpa using this
  -- The passes over any list of lookups with their words.
  have key : ∀ (l : List (LogupBatchedArgument (Fr p))) (ws : List (Nat × List Nat × Nat × Nat))
      (n : Nat), (∀ x ∈ l, x ∈ cs.lookups.toList) →
      ws.map (·.2.1.length) = l.map (Reference.Schedule.helperCount deg) →
      ∃ ls, ((l.zip ws).zipIdx n).mapM (fun x => lookupPlan cs deg W x.2 x.1.1 x.1.2) =
        .ok ls := by
    intro l
    induction l with
    | nil => intro ws n _ _; exact ⟨[], rfl⟩
    | cons x l ih =>
      intro ws n hm h
      cases ws with
      | nil => cases h
      | cons w ws =>
        rw [List.map_cons, List.map_cons, List.cons.injEq] at h
        have hx := hm x (List.mem_cons_self ..)
        obtain ⟨P, h1⟩ := lookupPlan_total (i := n) hx (hc x hx) h.1 hL
        obtain ⟨ls, h3⟩ := ih ws (n + 1) (fun x hx => hm x (List.mem_cons_of_mem _ hx)) h.2
        refine ⟨P :: ls, ?_⟩
        rw [List.zip_cons_cons, List.zipIdx_cons, List.mapM_cons, h1, h3]; rfl
  obtain ⟨ls, h1⟩ := key _ W.lookups 0 (fun _ h => h) hW.lookups
  refine ⟨ls, ?_⟩
  unfold lookupPlans
  simp only [h0, ne_eq, not_true_eq_false, ite_false]
  exact h1

/-! ### The trash arguments -/

/-- The polynomials of a trash argument can be read. -/
theorem trash_mem {t : TrashArgument (Fr p)} (ht : t ∈ cs.trashcans.toList)
    (hL : Lowered cs deg W.toQLayout) :
    (∃ x, lowerN cs W.toQLayout t.selector = .ok x) ∧
      ∃ r, lowerAll cs W t.constraintExpressions = .ok r :=
  have h : ∀ e ∈ t.selector :: t.constraintExpressions.toList, ∃ x,
      lowerN cs W.toQLayout e = .ok x := fun e he =>
    hL.polys e (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, he⟩))
  ⟨h _ (List.mem_cons_self ..), lowerAll_total fun e he => h e (List.mem_cons_of_mem _ he)⟩

/-- **The trash arguments have their plans.** -/
theorem trashTerms_total (hW : WordCounts cs deg W) (hL : Lowered cs deg W.toQLayout) :
    ∃ ts, trashTerms cs W = .ok ts := by
  obtain ⟨ts, h⟩ := mapM_total (l := cs.trashcans.toList.zip W.trash)
    (f := fun x => trashTerm cs W x.1 x.2) fun x hx => by
      obtain ⟨⟨s, h1⟩, r, h2⟩ := trash_mem (List.of_mem_zip hx).1 hL
      exact ⟨_, by simp only [trashTerm, h1, h2, bind, Except.bind, liftQ, Except.mapError]; rfl⟩
  have h0 : W.trash.length = cs.trashcans.toList.length := by rw [hW.trash, Array.length_toList]
  refine ⟨ts, ?_⟩
  unfold trashTerms
  simp only [h0, ne_eq, not_true_eq_false, ite_false]
  exact h

/-- The trash arguments have their trees for the certificate. -/
theorem trashTrees_total (hL : Lowered cs deg W.toQLayout) : ∃ ts, trashTrees cs W = .ok ts :=
  mapM_total fun x hx => by
    obtain ⟨⟨s, h1⟩, r, h2⟩ := trash_mem (List.of_mem_zip hx).1 hL
    exact ⟨_, by simp only [h1, h2, bind, Except.bind, liftQ, Except.mapError]; rfl⟩

/-! ### The certificate -/

/-- **The certificate has a hash.** -/
theorem certificateHash_total (H : Hash) (P : Program p) (forms : List Form) (hd : 2 < deg)
    (hW : WordCounts cs deg W) (hL : Lowered cs deg W.toQLayout)
    (hc : ∀ l ∈ cs.lookups.toList, ∃ c, l.chunkByDegree deg = .ok c)
    (hn : ∃ n, countsOf cs deg = .ok n) : ∃ h, certificateHash cs deg W H P forms = .ok h ∧
      h < 2 ^ 256 := by
  obtain ⟨perm, h1⟩ := permPlan_total hd hW hL
  obtain ⟨ls, h2⟩ := lookupPlans_total hW hL hc
  obtain ⟨ts, h3⟩ := trashTrees_total hL
  obtain ⟨n, h4⟩ := hn
  have he : ∃ es, entries cs deg W P forms = .ok es := by
    unfold entries; simp only [h1, h2, h3, bind, Except.bind]; exact ⟨_, rfl⟩
  obtain ⟨es, he⟩ := he
  have hb : ∃ b, certificateBytes cs deg W H P forms = .ok b := by
    unfold certificateBytes; simp only [he, h4, bind, Except.bind]; exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hb
  exact ⟨_, by unfold certificateHash; rw [hb]; rfl, BitVec.isLt _⟩

/-! ### The scratch -/

/-- **The words that the permutation and the lookups need do not depend on the addresses.** -/
theorem scratchWords_eq {P P' : PermPlan} {ls ls' : List LookupPlan}
    (h1 : P.vals.length = P'.vals.length) (h2 : P.zs.length = P'.zs.length)
    (h3 : ls.map (fun l => l.chunks.map List.length) =
      ls'.map (fun l => l.chunks.map List.length)) :
    scratchWords P ls = scratchWords P' ls' := by
  have h4 : ls.isEmpty = ls'.isEmpty := by
    have := congrArg List.isEmpty h3; simpa using this
  have h5 : P.vals.isEmpty = P'.vals.isEmpty := by
    cases hP : P.vals <;> cases hP' : P'.vals <;> simp_all
  have h6 : P.scratchWords = P'.scratchWords := by
    simp only [PermPlan.scratchWords, PermPlan.kDelta, PermPlan.kLast, PermPlan.kNext,
      PermPlan.kCur, PermPlan.n, PermPlan.m, h1, h2]
  have h7 : ls.flatMap (fun l => l.chunks.map List.length) =
      ls'.flatMap (fun l => l.chunks.map List.length) := by
    rw [List.flatMap_def, List.flatMap_def, h3]
  simp only [scratchWords, h4, h5, h6, lookupScratchWords, maxParallel, h7]

end

end Midfall.Proofs.Coverage.QuotientPlan
