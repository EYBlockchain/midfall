import MidfallSecurity.Opening.Code.Base
import MidfallSecurity.Opening.Code.BuildQ
import MidfallSecurity.Abstract.Formulas
import Midfall.Proofs.Grouping.Rename
import Midfall.Proofs.Planned
import Midfall.Proofs.Algebra.Schedule.Queries

/-!
# Opening.Code.Grouping: code lemma 1, what `constructIntermediateSets` returns

* What this file is: chapter E §5, code lemma 1. The main package's `Proofs/Grouping` describes
  the result of `constructIntermediateSets` (`Reference/Exec/Kzg/Utils.lean`) for any comparison
  of commitments that is the equality of a key on the queries at hand (`grouping_ok`,
  `grouping_err`, `IsGrouping`). Here the key of the verifier's comparison `kzgCommitBeq` is
  `comKey` (the slot of a one-piece commitment, the points and scalars of a linear one), so a run
  of the grouping that succeeds has distinct names and returns an `IsGrouping`.
* Where it sits: imports `Opening/Code/Base` and `Proofs/Grouping/Rename`; used by `Opening/Guard`.
* Status (2026-12-27, wave 2): everything here is proved.
* What it does not do: the dummy-query pass (`dummyQueries = false`, SPEC S12).
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2 Midfall.Reference Midfall.Reference.Schedule

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The key of the verifier's comparison** `kzgCommitBeq`: the allocation slot of a one-piece
    commitment, the points and scalars of a linear one (labels ignored, as in Rust). -/
def comKey : CommitmentReference (Fr p) G₁ → CommitSlot ⊕ (List G₁ × List (Fr p))
  | .onePiece s _ => .inl s
  | .linear pts ss _ => .inr (pts.toList, ss.toList)

omit [Fact (Nat.Prime p)] in
/-- **An element-wise test on two lists of one length is their equality**, when the test on a pair
    is the equality of its two sides. Proof: induction on the lists. -/
theorem all_zip_iff {α : Type} {c : α × α → Bool} (hc : ∀ x y, c (x, y) = true ↔ x = y) :
    ∀ l₁ l₂ : List α, l₁.length = l₂.length → ((l₁.zip l₂).all c = true ↔ l₁ = l₂)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l₁, y :: l₂, h => by
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, hc,
      all_zip_iff hc l₁ l₂ (by simpa using h), List.cons.injEq]

open Classical in
/-- **`kzgCommitBeq` is the equality of `comKey`.** Proof: by cases; for two linear combinations,
    a size test and two element-wise tests are list equality (`all_zip_iff`). -/
theorem kzgCommitBeq_eq_decide (a b : CommitmentReference (Fr p) G₁) :
    kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) a b = decide (comKey a = comKey b) := by
  cases a with
  | onePiece s _ =>
    cases b with
    | onePiece t _ =>
      show (s == t) = decide (Sum.inl s = Sum.inl t)
      rw [Bool.eq_iff_iff, beq_iff_eq]
      simp
    | linear _ _ _ => exact (decide_eq_false Sum.inl_ne_inr).symm
  | linear ps ss ls =>
    cases b with
    | onePiece t _ => exact (decide_eq_false Sum.inr_ne_inl).symm
    | linear ps' ss' ls' =>
      have h1 : ∀ x y : G₁, decideBool (P.decEqG₁ x y) = true ↔ x = y :=
        fun x y => decideBool_iff _
      have h2 : ∀ x y : Fr p, (x == y) = true ↔ x = y := fun x y => beq_iff_eq
      rw [Bool.eq_iff_iff]
      simp only [kzgCommitBeq, comKey, Sum.inr.injEq, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨hp, hs⟩, hp'⟩, hs'⟩
        exact ⟨(all_zip_iff (fun x y => h1 x y) _ _ (by simpa using hp)).mp hp',
          (all_zip_iff (fun x y => h2 x y) _ _ (by simpa using hs)).mp hs'⟩
      · rintro ⟨hp, hs⟩
        have hp0 : ps.size = ps'.size := by simpa using congrArg List.length hp
        have hs0 : ss.size = ss'.size := by simpa using congrArg List.length hs
        exact ⟨⟨⟨hp0, hs0⟩, (all_zip_iff (fun x y => h1 x y) _ _ (by simpa using hp0)).mpr hp⟩,
          (all_zip_iff (fun x y => h2 x y) _ _ (by simpa using hs0)).mpr hs⟩

open Classical in
/-- **Code lemma 1 (grouping).**

    * In words: if the verifier's grouping of the queries succeeds with `(cm, ps)`, then no
      commitment is queried twice at a point (the names are distinct) and `(cm, ps)` is the
      grouping of the names (`IsGrouping`: one entry per commitment key, each with the set of its
      points and its evaluations at the positions of the points, and the point sets).
    * Hypotheses: `h`, the run of `constructIntermediateSets` with `kzgCommitBeq`.
    * Does not say: anything about the order of the sets after `buildQ` (`setOrder`).
    * Proof: `kzgCommitBeq_eq_decide`; `grouping_err` excludes repeated names, `grouping_ok` gives
      the result, which is `(cm, ps)` because the function is deterministic. -/
theorem grouping_sound (queries : Array (VerifierQuery (Fr p) G₁))
    (cm : Array (CD (Fr p) G₁)) (ps : Array (Array (Fr p)))
    (h : constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) queries = .ok (cm, ps)) :
    (Midfall.Proofs.Grouping.names comKey queries.toList).Nodup ∧
      Midfall.Proofs.Grouping.IsGrouping comKey queries.toList cm ps := by
  -- The comparison is the equality of the key; then the two cases of `pass1_spec`.
  have hkey : ∀ a ∈ queries.toList, ∀ b ∈ queries.toList,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) a.commitment b.commitment =
        decide (comKey a.commitment = comKey b.commitment) :=
    fun a _ b _ => kzgCommitBeq_eq_decide _ _
  by_cases hn : (Midfall.Proofs.Grouping.names comKey queries.toList).Nodup
  · obtain ⟨cm', ps', h', hG⟩ := Midfall.Proofs.Grouping.grouping_ok hkey hn
    rw [h] at h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h')
    exact ⟨hn, hG⟩
  · obtain ⟨e, he⟩ := Midfall.Proofs.Grouping.grouping_err hkey hn
    rw [h] at he
    cases he

/-- **The point sets of a successful grouping**, in the order `buildQ` leaves them: position `i`
    is the set `s = (setOrder ps).getD i 0`, with its points `ps[s]` and its members `members cm s`
    in the order `buildQ` batches them, each with its commitment value `refVal` and its evaluations
    at the set's points. -/
def groupingSets (cm : Array (CD (Fr p) G₁)) (ps : Array (Array (Fr p))) :
    List (List (Fr p) × List (G₁ × List (Fr p))) :=
  (List.range ps.size).map fun i =>
    let s := (setOrder ps).getD i 0
    ((ps.getD s #[]).toList, (members cm s).map fun cd =>
      (refVal cd.commitment, cd.evals.toList))

namespace GroupingSetAux

open Midfall.Proofs.Grouping Midfall.Security.Abstract.Formulas Midfall.Reference.Schedule

/-- The claim item of one query in a slot group. -/
private def slotClaimItem (c : Fr p × G₁ × Fr p) (pid : ℕ) : SlotItem (Fr p) G₁ :=
  (pid, c.2.1, c.2.2)

private abbrev slotBEq : BEq (Option CommitSlot) := @instBEqOfDecidableEq (Option CommitSlot) inferInstance
private abbrev slotLawfulBEq : @LawfulBEq (Option CommitSlot) slotBEq :=
  @instLawfulBEq (Option CommitSlot) inferInstance

private def slotFirsts (slots : List (Option CommitSlot)) : List (Option CommitSlot) :=
  @Proofs.Grouping.firsts (Option CommitSlot) slotBEq slotLawfulBEq slots

private theorem slotFirsts_nodup (slots : List (Option CommitSlot)) :
    (slotFirsts slots).Nodup :=
  @Proofs.Grouping.firsts_nodup (Option CommitSlot) slotBEq slotLawfulBEq slots

private theorem slotMem_firsts {slots : List (Option CommitSlot)} {s : Option CommitSlot} :
    s ∈ slotFirsts slots ↔ s ∈ slots :=
  @Proofs.Grouping.mem_firsts (Option CommitSlot) slotBEq slotLawfulBEq _ _

private theorem slotFirsts_snoc (slots : List (Option CommitSlot)) (s : Option CommitSlot) :
    slotFirsts (slots ++ [s]) =
      @Proofs.Grouping.addNew (Option CommitSlot) slotBEq slotLawfulBEq (slotFirsts slots) s :=
  @Proofs.Grouping.firsts_snoc (Option CommitSlot) slotBEq slotLawfulBEq slots s

/-- **The groups of a list of claims by slot**, as `setsOf` builds them: the slots in first
    appearance order, each with its claims in query order. -/
private def slotGroupsSpec (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ) :
    List (SlotGroup (Fr p) G₁) :=
  (slotFirsts slots).map fun s =>
    (s, (slots.zip (claims.zip pids)).filterMap fun e =>
      if e.1 == s then some (slotClaimItem e.2.1 e.2.2) else none)

private theorem slotGroupsSpec_fst (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ) :
    (slotGroupsSpec slots claims pids).map Prod.fst = slotFirsts slots := by
  unfold slotGroupsSpec
  rw [List.map_map]
  change (slotFirsts slots).map id = slotFirsts slots
  simp

/-- The points of `setsOf` are the first appearances of the claim points. -/
private theorem foldl_points_eq_firsts (claims : List (Fr p × G₁ × Fr p)) :
    claims.foldl (fun acc c => if acc.contains c.1 then acc else acc ++ [c.1]) [] =
      firsts (claims.map fun c => c.1) := by
  unfold firsts
  rw [List.foldl_map]
  congr 1
  funext acc c
  unfold addNew
  by_cases h : c.1 ∈ acc
  · have hc : acc.contains c.1 = true := List.contains_iff_mem.mpr h
    simp [h, hc]
  · have hc : acc.contains c.1 = false := by
      cases hb : acc.contains c.1 with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hb) h
    simp [h, hc]

/-- The point indices of the claims are their positions in the list of distinct points. -/
private theorem mapM_pointIdx (claims : List (Fr p × G₁ × Fr p)) (pts : List (Fr p))
    (h : ∀ c ∈ claims, c.1 ∈ pts) :
    claims.mapM (fun c => pts.findIdx? (fun p => p == c.1)) =
      some (claims.map fun c => pts.idxOf c.1) := by
  induction claims with
  | nil => rfl
  | cons c cs ih =>
    have hc : pts.findIdx? (fun p => p == c.1) = some (pts.idxOf c.1) := by
      rw [findIdx?_eq, if_pos (h c (by simp))]
    rw [List.mapM_cons, hc, ih (fun x hx => h x (by simp [hx]))]
    simp

private theorem map_set_idxOf {α β : Type} [BEq α] [LawfulBEq α] (L : List α) (s : α)
    (h : s ∈ L) (hnd : L.Nodup) (gOld gNew : α → β) (newVal : β)
    (hAgree : ∀ a ∈ L, a ≠ s → gOld a = gNew a)
    (hS : gNew s = newVal) :
    (L.map gOld).set (L.idxOf s) newVal = L.map gNew := by
  have hi : L.idxOf s < L.length := List.idxOf_lt_length_of_mem h
  refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
  have hjl : j < L.length := by simpa using hj2
  by_cases hjs : j = L.idxOf s
  · subst hjs
    rw [List.getElem_set_self]
    rw [List.getElem_map]
    have hLj : L[L.idxOf s]'hi = s := List.getElem_idxOf hi
    rw [hLj, hS]
  · rw [List.getElem_set_ne (Ne.symm hjs)]
    simp only [List.getElem_map]
    have hLjne : L[j]'hjl ≠ s := by
      intro heq
      have h2 : L[j]'hjl = L[L.idxOf s]'hi := by rw [heq, List.getElem_idxOf hi]
      exact hjs ((List.Nodup.getElem_inj_iff hnd).mp h2)
    exact hAgree (L[j]'hjl) (List.getElem_mem hjl) hLjne

private theorem findIdx?_slotGroupsSpec (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ) (s : Option CommitSlot) :
    (slotGroupsSpec slots claims pids).findIdx? (fun g => g.1 == s) =
      if s ∈ slotFirsts slots then some ((slotFirsts slots).idxOf s) else none := by
  unfold slotGroupsSpec
  rw [List.findIdx?_map]
  exact findIdx?_eq (slotFirsts slots) s

private theorem getD_slotGroupsSpec_of_mem (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ) (s : Option CommitSlot)
    (hs : s ∈ slotFirsts slots) :
    (slotGroupsSpec slots claims pids).getD ((slotFirsts slots).idxOf s) (none, []) =
      (s, (slots.zip (claims.zip pids)).filterMap fun e =>
        if e.1 == s then some (slotClaimItem e.2.1 e.2.2) else none) := by
  rw [List.getD_eq_getElem?_getD]
  unfold slotGroupsSpec
  rw [List.getElem?_map, List.getElem?_idxOf hs]
  rfl

private theorem zip_append_single_slots (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ)
    (s : Option CommitSlot) (c : Fr p × G₁ × Fr p) (pid : ℕ)
    (hlen : slots.length = claims.length) (hclen : claims.length = pids.length) :
    (slots ++ [s]).zip ((claims ++ [c]).zip (pids ++ [pid])) =
      slots.zip (claims.zip pids) ++ [(s, (c, pid))] := by
  rw [List.zip_append hclen]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right]
  rw [List.zip_append (by simp [hlen, hclen])]
  simp

private theorem pair_not_mem_of_zip_append_nodup (slots : List (Option CommitSlot))
    (pids : List ℕ) (s : Option CommitSlot) (pid : ℕ)
    (hlen : slots.length = pids.length)
    (hnd : ((slots ++ [s]).zip (pids ++ [pid])).Nodup) :
    (s, pid) ∉ slots.zip pids := by
  have hzip : (slots ++ [s]).zip (pids ++ [pid]) = slots.zip pids ++ [(s, pid)] := by
    rw [List.zip_append hlen]
    simp
  rw [hzip] at hnd
  have hdisj := (List.nodup_append.mp hnd).2.2
  intro hmem
  exact hdisj (s, pid) hmem (s, pid) (List.mem_singleton_self _) rfl

private theorem mem_zip_pids_of_mem_zip_claims (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ)
    (hclen : claims.length = pids.length)
    {e : Option CommitSlot × ((Fr p × G₁ × Fr p) × ℕ)}
    (he : e ∈ slots.zip (claims.zip pids)) :
    (e.1, e.2.2) ∈ slots.zip pids := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hi_s : i < slots.length := by
    have := hi; rw [List.length_zip] at this; exact lt_of_lt_of_le this (min_le_left _ _)
  have hi_cp : i < (claims.zip pids).length := by
    have := hi; rw [List.length_zip] at this; exact lt_of_lt_of_le this (min_le_right _ _)
  have hi_c : i < claims.length := by
    have := hi_cp; rw [List.length_zip] at this; exact lt_of_lt_of_le this (min_le_left _ _)
  have hi_p : i < pids.length := by
    have := hi_cp; rw [List.length_zip] at this; exact lt_of_lt_of_le this (min_le_right _ _)
  have hval : ((slots.zip (claims.zip pids))[i]'hi).1 =
        (slots[i]'hi_s) := by rw [List.getElem_zip]
  have hval2 : ((slots.zip (claims.zip pids))[i]'hi).2.2 =
        (pids[i]'hi_p) := by
    rw [List.getElem_zip]
    have hcp := List.getElem_zip (l := claims) (l' := pids) (i := i) (h := hi_cp)
    rw [hcp]
  apply List.mem_iff_getElem.mpr
  refine ⟨i, ?_, ?_⟩
  · rw [List.length_zip]
    exact Nat.lt_min.mpr ⟨hi_s, hi_p⟩
  · rw [List.getElem_zip]
    exact Prod.ext hval.symm hval2.symm

private theorem slotGroupsSpec_getD_items_nodup (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ) (s : Option CommitSlot)
    (hs : s ∈ slotFirsts slots) :
    ((slotGroupsSpec slots claims pids).getD ((slotFirsts slots).idxOf s) (none, [])).2 =
      (slots.zip (claims.zip pids)).filterMap (fun e =>
        if e.1 == s then some (slotClaimItem e.2.1 e.2.2) else none) := by
  rw [getD_slotGroupsSpec_of_mem slots claims pids s hs]

private theorem filterMap_append_single_slot
    (l : List (Option CommitSlot × ((Fr p × G₁ × Fr p) × ℕ)))
    (s : Option CommitSlot) (c : Fr p × G₁ × Fr p) (pid : ℕ) (x : Option CommitSlot) :
    (l ++ [(s, (c, pid))]).filterMap (fun e =>
        if e.1 == x then some (slotClaimItem e.2.1 e.2.2) else none) =
      l.filterMap (fun e =>
          if e.1 == x then some (slotClaimItem e.2.1 e.2.2) else none) ++
        (if s == x then [slotClaimItem c pid] else []) := by
  rw [List.filterMap_append]
  congr 1
  by_cases h : s = x
  · subst h
    simp [slotClaimItem]
  · have hb : (s == x) = false := beq_false_of_ne h
    rw [List.filterMap_cons]
    simp only [hb, Bool.false_eq_true, ite_false, List.filterMap_nil]

private theorem filterMap_slot_not_mem
    (slots : List (Option CommitSlot)) (claims : List (Fr p × G₁ × Fr p))
    (pids : List ℕ) (s : Option CommitSlot) (hs : s ∉ slots) :
    (slots.zip (claims.zip pids)).filterMap (fun e =>
      if e.1 == s then some (slotClaimItem e.2.1 e.2.2) else none) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e he
  have hsm : e.1 ∈ slots := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hi_s : i < slots.length := by
      have := hi; rw [List.length_zip] at this; exact lt_of_lt_of_le this (min_le_left _ _)
    rw [List.getElem_zip]
    exact List.getElem_mem hi_s
  have hne : e.1 ≠ s := fun h => hs (h ▸ hsm)
  simp [beq_false_of_ne hne]

private theorem slotGroupInsert_spec (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ)
    (s : Option CommitSlot) (c : Fr p × G₁ × Fr p) (pid : ℕ)
    (hlen : slots.length = claims.length) (hclen : claims.length = pids.length)
    (hnd : ((slots ++ [s]).zip (pids ++ [pid])).Nodup) :
    slotGroupInsert s (slotClaimItem c pid) (slotGroupsSpec slots claims pids) =
      some (slotGroupsSpec (slots ++ [s]) (claims ++ [c]) (pids ++ [pid])) := by
  classical
  set oldzip := slots.zip (claims.zip pids) with hold
  set oldItems : Option CommitSlot → List (SlotItem (Fr p) G₁) := fun x =>
    oldzip.filterMap fun e => if e.1 == x then some (slotClaimItem e.2.1 e.2.2) else none
    with holdItems
  set gOld : Option CommitSlot → Option CommitSlot × List (SlotItem (Fr p) G₁) := fun x =>
    (x, oldItems x) with hgOld
  set newVal : Option CommitSlot × List (SlotItem (Fr p) G₁) :=
    (s, oldItems s ++ [slotClaimItem c pid]) with hnewVal
  have hgs : slotGroupsSpec slots claims pids = (slotFirsts slots).map gOld := by
    unfold slotGroupsSpec
    rfl
  have hspec_new : slotGroupsSpec (slots ++ [s]) (claims ++ [c]) (pids ++ [pid]) =
      (slotFirsts (slots ++ [s])).map (fun x =>
        (x, oldItems x ++ (if s == x then [slotClaimItem c pid] else []))) := by
    unfold slotGroupsSpec
    rw [holdItems, hold, zip_append_single_slots slots claims pids s c pid hlen hclen]
    refine List.map_congr_left fun x _ => ?_
    simp only [filterMap_append_single_slot]
  rw [hgs, hspec_new]
  by_cases hmem : s ∈ slotFirsts slots
  · have hf : slotFirsts (slots ++ [s]) = slotFirsts slots := by
      rw [slotFirsts_snoc]; unfold addNew; simp [hmem]
    rw [hf]
    have hfind : ((slotFirsts slots).map gOld).findIdx? (fun g => g.1 == s) =
        some ((slotFirsts slots).idxOf s) := by
      rw [hgs.symm, findIdx?_slotGroupsSpec]
      simp [hmem]
    have hget : ((slotFirsts slots).map gOld).getD ((slotFirsts slots).idxOf s) (none, []) =
        (s, oldItems s) := by
      rw [← hgs, getD_slotGroupsSpec_of_mem slots claims pids s hmem]
    have hpair : (s, pid) ∉ slots.zip pids :=
      pair_not_mem_of_zip_append_nodup slots pids s pid (hlen.trans hclen) hnd
    have hany : (((slotFirsts slots).map gOld).getD ((slotFirsts slots).idxOf s)
        (none, [])).2.any (fun t => t.1 == pid) = false := by
      rw [hget]
      rw [List.any_eq_false]
      intro t ht hte
      have ht' : t ∈ (slots.zip (claims.zip pids)).filterMap (fun e =>
          if e.1 == s then some (slotClaimItem e.2.1 e.2.2) else none) := ht
      obtain ⟨e, he, hteq⟩ := List.mem_filterMap.mp ht'
      split at hteq
      · rename_i hcond
        have hcond' : e.1 = s := beq_iff_eq.mp hcond
        have hteq' : slotClaimItem e.2.1 e.2.2 = t := Option.some.inj hteq
        have hpid : e.2.2 = pid := by
          have h1 : t.1 = e.2.2 := by rw [← hteq']; rfl
          rw [← h1]
          exact beq_iff_eq.mp hte
        have hm := mem_zip_pids_of_mem_zip_claims slots claims pids hclen he
        rw [hcond', hpid] at hm
        exact hpair hm
      · cases hteq
    have hins : slotGroupInsert s (slotClaimItem c pid) ((slotFirsts slots).map gOld) =
        some (((slotFirsts slots).map gOld).set ((slotFirsts slots).idxOf s) newVal) := by
      unfold slotGroupInsert
      change (match ((slotFirsts slots).map gOld).findIdx? (fun g => g.1 == s) with
        | some i =>
            if (((slotFirsts slots).map gOld).getD i (none, [])).2.any
                (fun t => t.1 == pid) then none
            else some (((slotFirsts slots).map gOld).set i
              (s, (((slotFirsts slots).map gOld).getD i (none, [])).2 ++
                [slotClaimItem c pid]))
        | none => some (((slotFirsts slots).map gOld) ++
            [(s, [slotClaimItem c pid])])) = _
      rw [hfind]
      simp only
      rw [hany]
      simp only [Bool.false_eq_true, ite_false]
      rw [hget]
    rw [hins]
    congr 2
    -- show set equals appended map
    have hAgree : ∀ a ∈ slotFirsts slots, a ≠ s → gOld a =
        (fun x => (x, oldItems x ++ (if s == x then [slotClaimItem c pid] else []))) a := by
      intro a ha hne
      have hb : (s == a) = false := beq_false_of_ne (Ne.symm hne)
      simp [gOld, hb]
    have hS : (fun x => (x, oldItems x ++ (if s == x then [slotClaimItem c pid] else []))) s =
        newVal := by
      simp [newVal, beq_self_eq_true]
    have hset := map_set_idxOf (slotFirsts slots) s hmem (slotFirsts_nodup slots) gOld
      (fun x => (x, oldItems x ++ (if s == x then [slotClaimItem c pid] else [])))
      newVal hAgree hS
    rw [hset]
  · have hf : slotFirsts (slots ++ [s]) = slotFirsts slots ++ [s] := by
      rw [slotFirsts_snoc]; unfold addNew; simp [hmem]
    rw [hf]
    have hfind : ((slotFirsts slots).map gOld).findIdx? (fun g => g.1 == s) = none := by
      rw [hgs.symm, findIdx?_slotGroupsSpec]
      simp [hmem]
    have hins : slotGroupInsert s (slotClaimItem c pid) ((slotFirsts slots).map gOld) =
        some ((slotFirsts slots).map gOld ++ [(s, [slotClaimItem c pid])]) := by
      unfold slotGroupInsert
      have hnone : ((slotFirsts slots).map gOld).findIdx? (fun g => g.1 == s) = none := by
        rw [hgs.symm, findIdx?_slotGroupsSpec]
        simp [hmem]
      rw [hnone]
    rw [hins]
    congr 1
    rw [List.map_append]
    congr 1
    · refine List.map_congr_left fun x hx => ?_
      have hxs : x ≠ s := fun h => hmem (h ▸ hx)
      have hb : (s == x) = false := beq_false_of_ne (Ne.symm hxs)
      simp [gOld, hb]
    · have hsn : s ∉ slots := fun h => hmem (slotMem_firsts.mpr h)
      have hnil : oldItems s = [] := filterMap_slot_not_mem slots claims pids s hsn
      simp [hnil, beq_self_eq_true, slotClaimItem]

private theorem nodup_zip_cons_prefix (preS : List (Option CommitSlot))
    (preP : List ℕ) (ss : List (Option CommitSlot)) (is : List ℕ)
    (s : Option CommitSlot) (i : ℕ)
    (hpre : preS.length = preP.length)
    (hnd : ((preS ++ s :: ss).zip (preP ++ i :: is)).Nodup) :
    ((preS ++ [s]).zip (preP ++ [i])).Nodup := by
  have hsplit : (preS ++ s :: ss).zip (preP ++ i :: is) =
      ((preS ++ [s]).zip (preP ++ [i])) ++ (ss.zip is) := by
    rw [show preS ++ s :: ss = (preS ++ [s]) ++ ss by simp,
      show preP ++ i :: is = (preP ++ [i]) ++ is by simp,
      List.zip_append (by simp [hpre])]
  rw [hsplit] at hnd
  exact (List.nodup_append.mp hnd).1

private theorem slotGroups_go_spec :
    ∀ (slots : List (Option CommitSlot)) (claims : List (Fr p × G₁ × Fr p))
      (pids : List ℕ) (preS : List (Option CommitSlot))
      (preC : List (Fr p × G₁ × Fr p)) (preP : List ℕ)
      (gs : List (SlotGroup (Fr p) G₁)),
      gs = slotGroupsSpec preS preC preP →
      preS.length = preC.length → preC.length = preP.length →
      slots.length = claims.length → claims.length = pids.length →
      ((preS ++ slots).zip (preP ++ pids)).Nodup →
      slotGroups.go slots claims pids gs =
        some (slotGroupsSpec (preS ++ slots) (preC ++ claims) (preP ++ pids)) := by
  intro slots
  induction slots with
  | nil =>
    intro claims pids preS preC preP gs hgs hpreS hpreC hcl hpl hnd
    have hclaims : claims = [] := by
      cases claims with
      | nil => rfl
      | cons c cs => simp at hcl
    have hpids : pids = [] := by
      subst hclaims
      cases pids with
      | nil => rfl
      | cons i is => simp at hpl
    subst hclaims hpids
    rw [List.append_nil, List.append_nil, List.append_nil]
    subst hgs
    rfl
  | cons s ss ih =>
    intro claims pids preS preC preP gs hgs hpreS hpreC hcl hpl hnd
    cases claims with
    | nil => simp at hcl
    | cons c cs =>
      cases pids with
      | nil => simp at hpl
      | cons i is =>
        simp only [List.length_cons, Nat.succ.injEq] at hcl hpl
        let newGs := slotGroupsSpec (preS ++ [s]) (preC ++ [c]) (preP ++ [i])
        have hpreSP : preS.length = preP.length := hpreS.trans hpreC
        have hndpre : ((preS ++ [s]).zip (preP ++ [i])).Nodup :=
          nodup_zip_cons_prefix preS preP ss is s i hpreSP hnd
        have hins : slotGroupInsert s (slotClaimItem c i) gs = some newGs := by
          subst hgs
          exact slotGroupInsert_spec preS preC preP s c i hpreS hpreC hndpre
        have hstep : slotGroups.go (s :: ss) (c :: cs) (i :: is) gs =
            (slotGroupInsert s (slotClaimItem c i) gs).bind
              (fun gs' => slotGroups.go ss cs is gs') := rfl
        rw [hstep, hins]
        change slotGroups.go ss cs is newGs =
          some (slotGroupsSpec (preS ++ s :: ss) (preC ++ c :: cs) (preP ++ i :: is))
        have hrec := ih cs is (preS ++ [s]) (preC ++ [c]) (preP ++ [i]) newGs rfl
          (by simp [hpreS]) (by simp [hpreC]) hcl hpl
          (by simpa [List.append_assoc] using hnd)
        rw [hrec]
        congr 1
        simp [List.append_assoc]

private theorem slotGroups_eq_spec (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ)
    (h1 : slots.length = claims.length) (h2 : claims.length = pids.length)
    (hnd : (slots.zip pids).Nodup) :
    slotGroups slots claims pids = some (slotGroupsSpec slots claims pids) := by
  have h := slotGroups_go_spec slots claims pids [] [] [] [] rfl (by simp) (by simp) h1 h2
    (by simpa using hnd)
  simpa [slotGroups] using h

private def setOfItems (items : List (SlotItem (Fr p) G₁)) : List ℕ :=
  natSort (items.map (·.1))

private def valsOfItems (items : List (SlotItem (Fr p) G₁)) : List (Fr p) :=
  (setOfItems items).map fun i =>
    ((items.find? (fun t => t.1 == i)).map (·.2.2)).getD 0

private def tableOfGroups [One G₁] (gs : List (SlotGroup (Fr p) G₁)) :
    List (List ℕ × List (G₁ × List (Fr p))) :=
  gs.foldl (fun tab g =>
    let items := g.2
    let set := setOfItems items
    let vals := valsOfItems items
    let com := match items with | t :: _ => t.2.1 | [] => 1
    setTableInsert set vals com tab) []

private theorem mapM_find?_some (items : List (SlotItem (Fr p) G₁)) (set : List ℕ)
    (h : ∀ i ∈ set, i ∈ items.map Prod.fst) :
    set.mapM (fun i => (items.find? (fun t => t.1 == i)).map (·.2.2)) =
      some (set.map fun i => ((items.find? (fun t => t.1 == i)).map (·.2.2)).getD 0) := by
  induction set with
  | nil => rfl
  | cons i is ih =>
    have hi : i ∈ items.map Prod.fst := h i (by simp)
    obtain ⟨t, ht, hti⟩ := List.mem_map.mp hi
    have hsome : (items.find? (fun t => t.1 == i)).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨t, ht, beq_iff_eq.mpr hti⟩
    cases hf : items.find? (fun t => t.1 == i) with
    | none => rw [hf] at hsome; cases hsome
    | some u =>
      have ih' := ih fun j hj => h j (by simp [hj])
      rw [List.mapM_cons, hf, ih']
      simp [hf, List.map_cons]

private theorem groupValues_eq_some_valsOfItems (items : List (SlotItem (Fr p) G₁)) :
    groupValues items (setOfItems items) = some (valsOfItems items) := by
  unfold groupValues valsOfItems setOfItems
  apply mapM_find?_some
  intro i hi
  exact (Proofs.natSort_perm (items.map (·.1))).mem_iff.mp hi

private theorem foldlM_table_go [One G₁] (gs : List (SlotGroup (Fr p) G₁))
    (hne : ∀ g ∈ gs, g.2 ≠ []) :
    ∀ tab : List (List ℕ × List (G₁ × List (Fr p))),
      gs.foldlM (init := tab) (fun tab g => do
        let items := g.2
        let set := setOfItems items
        let vals ← groupValues items set
        let com ← match items with | t :: _ => some t.2.1 | [] => none
        pure (setTableInsert set vals com tab)) =
      some (gs.foldl (fun tab g =>
        let items := g.2
        let set := setOfItems items
        let vals := valsOfItems items
        let com := match items with | t :: _ => t.2.1 | [] => 1
        setTableInsert set vals com tab) tab) := by
  induction gs with
  | nil =>
    intro tab
    simp [List.foldlM_nil]
  | cons g gs ih =>
    intro tab
    have hg : g.2 ≠ [] := hne g (by simp)
    have hstep : (do
        let items := g.2
        let set := setOfItems items
        let vals ← groupValues items set
        let com ← match items with | t :: _ => some t.2.1 | [] => none
        pure (setTableInsert set vals com tab)) =
        some (let items := g.2
          let set := setOfItems items
          let vals := valsOfItems items
          let com := match items with | t :: _ => t.2.1 | [] => 1
          setTableInsert set vals com tab) := by
      cases hitems : g.2 with
      | nil => exact absurd hitems hg
      | cons t ts =>
        dsimp only
        rw [groupValues_eq_some_valsOfItems (t :: ts)]
        simp [valsOfItems, setOfItems]
    rw [List.foldlM_cons, List.foldl_cons, hstep]
    change gs.foldlM (init := (let items := g.2
      let set := setOfItems items
      let vals := valsOfItems items
      let com := match items with | t :: _ => t.2.1 | [] => 1
      setTableInsert set vals com tab)) _ = _
    rw [ih (fun x hx => hne x (by simp [hx]))]

private theorem foldlM_table [One G₁] (gs : List (SlotGroup (Fr p) G₁))
    (hne : ∀ g ∈ gs, g.2 ≠ []) :
    gs.foldlM (init := []) (fun tab g => do
      let items := g.2
      let set := setOfItems items
      let vals ← groupValues items set
      let com ← match items with | t :: _ => some t.2.1 | [] => none
      pure (setTableInsert set vals com tab)) = some (tableOfGroups gs) := by
  unfold tableOfGroups
  exact foldlM_table_go gs hne []

private theorem slotGroupsSpec_items_ne_nil (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ)
    (h1 : slots.length = claims.length) (h2 : claims.length = pids.length) :
    ∀ g ∈ slotGroupsSpec slots claims pids, g.2 ≠ [] := by
  intro g hg
  unfold slotGroupsSpec at hg
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hg
  intro hnil
  have hsm : s ∈ slots := slotMem_firsts.mp hs
  obtain ⟨k, hk, hks⟩ := List.mem_iff_getElem.mp hsm
  have hk_c : k < claims.length := by rw [← h1]; exact hk
  have hk_p : k < pids.length := by rw [← h2]; exact hk_c
  have hm_pair : (s, pids[k]'hk_p) ∈ slots.zip pids := by
    apply List.mem_iff_getElem.mpr
    refine ⟨k, ?_, ?_⟩
    · rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hk, hk_p⟩
    · rw [List.getElem_zip, hks]
  -- simpler: directly show item in zip with claims
  have hm : (s, (claims[k]'hk_c, pids[k]'hk_p)) ∈ slots.zip (claims.zip pids) := by
    apply List.mem_iff_getElem.mpr
    refine ⟨k, ?_, ?_⟩
    · rw [List.length_zip]
      have hc_zip : k < (claims.zip pids).length := by
        rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hk_c, hk_p⟩
      exact Nat.lt_min.mpr ⟨hk, hc_zip⟩
    · rw [List.getElem_zip, List.getElem_zip, hks]
  have hitem : slotClaimItem (claims[k]'hk_c) (pids[k]'hk_p) ∈
      (slots.zip (claims.zip pids)).filterMap (fun e =>
        if e.1 == s then some (slotClaimItem e.2.1 e.2.2) else none) := by
    apply List.mem_filterMap.mpr
    refine ⟨(s, (claims[k]'hk_c, pids[k]'hk_p)), hm, ?_⟩
    simp [beq_self_eq_true]
  change List.filterMap (fun e =>
      if (e.1 == s) = true then some (slotClaimItem e.2.1 e.2.2) else none)
      (slots.zip (claims.zip pids)) = [] at hnil
  rw [hnil] at hitem
  exact List.not_mem_nil hitem

private def tableToSets (pts : List (Fr p))
    (tab : List (List ℕ × List (G₁ × List (Fr p)))) :
    List (List (Fr p) × List (G₁ × List (Fr p))) :=
  let order := MultiPrepare.sortById (fun i => ((tab.getD i ([], [])).1.length, i))
    (List.range tab.length)
  let ordered := order.filterMap fun i => tab[i]?
  ordered.map fun t => (t.1.filterMap fun i => pts[i]?, t.2)

private def pidsOf (claims : List (Fr p × G₁ × Fr p)) : List ℕ :=
  let pts := firsts (claims.map fun c => c.1)
  claims.map fun c => pts.idxOf c.1

private theorem setsOf_eq_table [One G₁] (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p))
    (h1 : slots.length = claims.length)
    (hnd : (slots.zip (pidsOf claims)).Nodup) :
    setsOf slots claims = some (tableToSets (firsts (claims.map fun c => c.1))
      (tableOfGroups (slotGroupsSpec slots claims (pidsOf claims)))) := by
  have hpts : claims.foldl (fun acc c => if acc.contains c.1 then acc else acc ++ [c.1]) [] =
      firsts (claims.map fun c => c.1) := foldl_points_eq_firsts claims
  have hpids : claims.mapM (fun c =>
      (firsts (claims.map fun c => c.1)).findIdx? (fun p => p == c.1)) =
      some (pidsOf claims) := by
    have hmem : ∀ c ∈ claims, c.1 ∈ firsts (claims.map fun c => c.1) := by
      intro c hc
      exact mem_firsts.mpr (List.mem_map_of_mem hc)
    simpa [pidsOf] using mapM_pointIdx claims (firsts (claims.map fun c => c.1)) hmem
  have hgs := slotGroups_eq_spec slots claims (pidsOf claims) h1 (by simp [pidsOf]) hnd
  have hne := slotGroupsSpec_items_ne_nil slots claims (pidsOf claims) h1 (by simp [pidsOf])
  have htab := foldlM_table (slotGroupsSpec slots claims (pidsOf claims)) hne
  have hpts_mem : claims.foldl (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) [] =
      firsts (claims.map fun c => c.1) := by
    simpa [List.contains_iff_mem] using hpts
  have htab' : (List.foldlM (fun tab g =>
        let items := g.2
        let set := natSort (items.map (·.1))
        (groupValues items set).bind fun vals =>
          match items with
          | t :: _ => some (setTableInsert set vals t.2.1 tab)
          | [] => none) []
        (slotGroupsSpec slots claims (pidsOf claims))) =
      some (tableOfGroups (slotGroupsSpec slots claims (pidsOf claims))) := by
    simpa [setOfItems] using htab
  unfold setsOf
  simp only [h1, ↓reduceIte, List.contains_iff_mem]
  rw [hpts_mem, hpids]
  change (do
      let gs ← slotGroups slots claims (pidsOf claims)
      let tab ← List.foldlM (fun tab g => do
          let vals ← groupValues g.2 (natSort (List.map (fun x => x.1) g.2))
          match g.2 with
          | t :: _ => do
              let com ← some t.2.1
              pure (setTableInsert (natSort (List.map (fun x => x.1) g.2)) vals com tab)
          | [] => do
              let com ← none
              pure (setTableInsert (natSort (List.map (fun x => x.1) g.2)) vals com tab)) [] gs
      pure (List.map (fun t =>
          (List.filterMap (fun x => (firsts (List.map (fun c => c.1) claims))[x]?) t.1, t.2))
        (List.filterMap (fun i => tab[i]?)
          (MultiPrepare.sortById (fun i => ((tab.getD i ([], [])).1.length, i))
            (List.range tab.length))))) =
    some (tableToSets (firsts (claims.map fun c => c.1))
      (tableOfGroups (slotGroupsSpec slots claims (pidsOf claims))))
  rw [hgs]
  change (do
      let tab ← List.foldlM (fun tab g => do
          let vals ← groupValues g.2 (natSort (List.map (fun x => x.1) g.2))
          match g.2 with
          | t :: _ => do
              let com ← some t.2.1
              pure (setTableInsert (natSort (List.map (fun x => x.1) g.2)) vals com tab)
          | [] => do
              let com ← none
              pure (setTableInsert (natSort (List.map (fun x => x.1) g.2)) vals com tab)) []
        (slotGroupsSpec slots claims (pidsOf claims))
      pure (List.map (fun t =>
          (List.filterMap (fun x => (firsts (List.map (fun c => c.1) claims))[x]?) t.1, t.2))
        (List.filterMap (fun i => tab[i]?)
          (MultiPrepare.sortById (fun i => ((tab.getD i ([], [])).1.length, i))
            (List.range tab.length))))) =
    some (tableToSets (firsts (claims.map fun c => c.1))
      (tableOfGroups (slotGroupsSpec slots claims (pidsOf claims))))
  rw [show (List.foldlM (fun tab g => do
          let vals ← groupValues g.2 (natSort (List.map (fun x => x.1) g.2))
          match g.2 with
          | t :: _ => do
              let com ← some t.2.1
              pure (setTableInsert (natSort (List.map (fun x => x.1) g.2)) vals com tab)
          | [] => do
              let com ← none
              pure (setTableInsert (natSort (List.map (fun x => x.1) g.2)) vals com tab)) []
        (slotGroupsSpec slots claims (pidsOf claims))) =
      some (tableOfGroups (slotGroupsSpec slots claims (pidsOf claims))) from htab']
  simp [tableToSets, List.getD_eq_getElem?_getD]

private abbrev queryClaim (q : VerifierQuery (Fr p) G₁) : Fr p × G₁ × Fr p :=
  (q.point, refVal q.commitment, q.eval)

private def slotPts (Q : List (VerifierQuery (Fr p) G₁)) : List (Fr p) :=
  Proofs.Grouping.points (names slotOf Q)

private def slotItems (Q : List (VerifierQuery (Fr p) G₁)) (s : Option CommitSlot) :
    List (SlotItem (Fr p) G₁) :=
  (Q.filter fun q => slotOf q.commitment == s).map fun q =>
    ((slotPts Q).idxOf q.point, refVal q.commitment, q.eval)

private theorem slotGroup_items_eq (Q : List (VerifierQuery (Fr p) G₁))
    (g : VerifierQuery (Fr p) G₁ → ℕ) (s : Option CommitSlot) :
    ((Q.map fun q => slotOf q.commitment).zip
        ((Q.map queryClaim).zip (Q.map g))).filterMap (fun e =>
          if e.1 == s then some (slotClaimItem e.2.1 e.2.2) else none) =
      (Q.filter fun q => slotOf q.commitment == s).map
        fun q => (g q, refVal q.commitment, q.eval) := by
  induction Q with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, List.filter_cons]
    by_cases h : slotOf q.commitment = s
    · have hb : (slotOf q.commitment == s) = true := beq_iff_eq.mpr h
      simp only [hb, ↓reduceIte, slotClaimItem, queryClaim]
      exact congrArg (List.cons (g q, refVal q.commitment, q.eval)) ih
    · have hb : (slotOf q.commitment == s) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem points_names (Q : List (VerifierQuery (Fr p) G₁)) :
    Proofs.Grouping.points (names slotOf Q) = firsts (Q.map fun q => q.point) := by
  unfold Proofs.Grouping.points Proofs.Grouping.names
  rw [List.map_map]
  rfl

private theorem idxOf_points_eq (Q : List (VerifierQuery (Fr p) G₁)) (q : VerifierQuery (Fr p) G₁) :
    (Proofs.Grouping.points (names slotOf Q)).idxOf q.point =
      (firsts (Q.map fun x => x.point)).idxOf q.point := by
  rw [points_names]

private theorem filter_names (Q : List (VerifierQuery (Fr p) G₁)) (s : Option CommitSlot) :
    (names slotOf Q).filter (fun e => decide (e.1 = s)) =
      (Q.filter fun q => slotOf q.commitment == s).map
        fun q => (slotOf q.commitment, q.point) := by
  unfold names
  induction Q with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases h : slotOf q.commitment = s
    · have hb : (slotOf q.commitment == s) = true := beq_iff_eq.mpr h
      simpa [h, hb] using congrArg (List.cons (slotOf q.commitment, q.point)) ih
    · have hb : (slotOf q.commitment == s) = false := beq_false_of_ne h
      simpa [h, hb] using ih

private theorem rowOf_names (Q : List (VerifierQuery (Fr p) G₁)) (s : Option CommitSlot) :
    Proofs.Grouping.rowOf (names slotOf Q) s =
      (Q.filter fun q => slotOf q.commitment == s).map
        fun q => (Proofs.Grouping.points (names slotOf Q)).idxOf q.point := by
  unfold Proofs.Grouping.rowOf
  rw [filter_names Q s, List.map_map]
  rfl

private theorem slotGroup_set_eq (Q : List (VerifierQuery (Fr p) G₁)) (s : Option CommitSlot) :
    setOfItems (slotItems Q s) = Proofs.Grouping.numbers (names slotOf Q) s := by
  unfold setOfItems Proofs.Grouping.numbers slotItems slotPts
  congr 1
  simp only [List.map_map, Function.comp_def]
  rw [← rowOf_names Q s]

private theorem pidsOf_queryClaims (Q : List (VerifierQuery (Fr p) G₁)) :
    pidsOf (Q.map queryClaim) =
      Q.map fun q => (Proofs.Grouping.points (names slotOf Q)).idxOf q.point := by
  unfold pidsOf
  simp only [List.map_map, Function.comp_def, queryClaim]
  rw [points_names]

private theorem keys_names_slots (Q : List (VerifierQuery (Fr p) G₁)) :
    Proofs.Grouping.keys (names slotOf Q) =
      slotFirsts (Q.map fun q => slotOf q.commitment) := by
  unfold Proofs.Grouping.keys Proofs.Grouping.names slotFirsts
  rw [List.map_map]
  simp only [Function.comp_def]

private theorem slotGroupsSpec_queries (Q : List (VerifierQuery (Fr p) G₁)) :
    slotGroupsSpec (Q.map fun q => slotOf q.commitment) (Q.map queryClaim)
        (pidsOf (Q.map queryClaim)) =
      (slotFirsts (Q.map fun q => slotOf q.commitment)).map fun s => (s, slotItems Q s) := by
  unfold slotGroupsSpec slotItems slotPts
  rw [pidsOf_queryClaims]
  refine List.map_congr_left fun s _ => ?_
  exact congrArg (Prod.mk s) (slotGroup_items_eq Q
    (fun q => (Proofs.Grouping.points (names slotOf Q)).idxOf q.point) s)

private def tableSpec (l : List (List ℕ × G₁ × List (Fr p))) :
    List (List ℕ × List (G₁ × List (Fr p))) :=
  (firsts (l.map fun e => e.1)).map fun key =>
    (key, (l.filter fun e => e.1 == key).map fun e => (e.2.1, e.2.2))

private theorem tableSpec_fst (l : List (List ℕ × G₁ × List (Fr p))) :
    (tableSpec l).map Prod.fst = firsts (l.map fun e => e.1) := by
  unfold tableSpec
  rw [List.map_map]
  change (firsts (l.map fun e => e.1)).map id = _
  simp

private theorem findIdx?_tableSpec (l : List (List ℕ × G₁ × List (Fr p))) (key : List ℕ) :
    (tableSpec l).findIdx? (fun t => t.1 == key) =
      if key ∈ firsts (l.map fun e => e.1) then
        some ((firsts (l.map fun e => e.1)).idxOf key) else none := by
  unfold tableSpec
  rw [List.findIdx?_map]
  exact findIdx?_eq _ key

private theorem getD_tableSpec_of_mem (l : List (List ℕ × G₁ × List (Fr p))) (key : List ℕ)
    (h : key ∈ firsts (l.map fun e => e.1)) :
    (tableSpec l).getD ((firsts (l.map fun e => e.1)).idxOf key) ([], []) =
      (key, (l.filter fun e => e.1 == key).map fun e => (e.2.1, e.2.2)) := by
  rw [List.getD_eq_getElem?_getD]
  unfold tableSpec
  rw [List.getElem?_map, List.getElem?_idxOf h]
  rfl

private theorem filter_snoc_eq (l : List (List ℕ × G₁ × List (Fr p)))
    (e : List ℕ × G₁ × List (Fr p)) (key : List ℕ) :
    ((l ++ [e]).filter fun x => x.1 == key) =
      (l.filter fun x => x.1 == key) ++ (if e.1 == key then [e] else []) := by
  rw [List.filter_append]
  simp only [List.filter_cons, List.filter_nil]

private theorem setTableInsert_tableSpec_snoc (l : List (List ℕ × G₁ × List (Fr p)))
    (e : List ℕ × G₁ × List (Fr p)) :
    setTableInsert e.1 e.2.2 e.2.1 (tableSpec l) = tableSpec (l ++ [e]) := by
  classical
  set L := firsts (l.map fun x => x.1) with hL
  set key := e.1 with hkey
  have hfind : (tableSpec l).findIdx? (fun t => t.1 == key) =
      if key ∈ L then some (L.idxOf key) else none := by
    rw [findIdx?_tableSpec]
  by_cases hmem : key ∈ L
  · unfold setTableInsert
    rw [hfind, if_pos hmem]
    have hget : (tableSpec l).getD (L.idxOf key) ([], []) =
        (key, (l.filter fun x => x.1 == key).map fun x => (x.2.1, x.2.2)) := by
      have := getD_tableSpec_of_mem l key (by simpa [hL] using hmem)
      simpa [hL] using this
    -- rewrite set by map_set_idxOf
    have hLnodup : L.Nodup := firsts_nodup _
    have hAgree : ∀ a ∈ L, a ≠ key →
        (a, (l.filter fun x => x.1 == a).map fun x => (x.2.1, x.2.2)) =
        (a, ((l ++ [e]).filter fun x => x.1 == a).map fun x => (x.2.1, x.2.2)) := by
      intro a ha hne
      rw [filter_snoc_eq]
      have hb : (e.1 == a) = false := beq_false_of_ne (Ne.symm (by
        intro h; apply hne; rw [hkey, h] ))
      simp [hb]
    have hS : (key, ((l ++ [e]).filter fun x => x.1 == key).map fun x => (x.2.1, x.2.2)) =
        (key, ((l.filter fun x => x.1 == key).map fun x => (x.2.1, x.2.2)) ++
          [(e.2.1, e.2.2)]) := by
      rw [filter_snoc_eq]
      have hb : (e.1 == key) = true := beq_self_eq_true key
      simp [hb, List.map_append]
    have htable_old : tableSpec l = L.map fun a =>
        (a, (l.filter fun x => x.1 == a).map fun x => (x.2.1, x.2.2)) := rfl
    have htable_new : tableSpec (l ++ [e]) = L.map fun a =>
        (a, ((l ++ [e]).filter fun x => x.1 == a).map fun x => (x.2.1, x.2.2)) := by
      unfold tableSpec
      rw [show (l ++ [e]).map (fun x => x.1) = l.map (fun x => x.1) ++ [e.1] by simp,
        firsts_snoc, addNew, if_pos hmem]
    rw [htable_old, htable_new]
    have hset := map_set_idxOf L key hmem hLnodup
      (fun a => (a, (l.filter fun x => x.1 == a).map fun x => (x.2.1, x.2.2)))
      (fun a => (a, ((l ++ [e]).filter fun x => x.1 == a).map fun x => (x.2.1, x.2.2)))
      (key, ((l.filter fun x => x.1 == key).map fun x => (x.2.1, x.2.2)) ++
        [(e.2.1, e.2.2)]) hAgree hS
    -- goal after unfolding setTableInsert: tableSpec l set idx = tableSpec (l++e)
    -- need charate getD in the set step; convert old table
    rw [← htable_old]
    -- setTableInsert after match some idx yields tableSpec l .set idx (key, getD ... ++ [pair])
    have hget' : (tableSpec l).getD (L.idxOf key) ([], []) =
        (key, (l.filter fun x => x.1 == key).map fun x => (x.2.1, x.2.2)) := hget
    simp only [hget']
    exact hset
  · unfold setTableInsert
    rw [hfind, if_neg hmem]
    have htable_new : tableSpec (l ++ [e]) = tableSpec l ++
        [(key, [(e.2.1, e.2.2)])] := by
      unfold tableSpec
      rw [show (l ++ [e]).map (fun x => x.1) = l.map (fun x => x.1) ++ [e.1] by simp,
        firsts_snoc, addNew, if_neg hmem]
      simp only [List.map_append, List.map_singleton]
      congr 1
      · refine List.map_congr_left fun a ha => ?_
        have hane : a ≠ key := by
          intro h; apply hmem; rw [← h]; exact ha
        rw [filter_snoc_eq]
        have hne : a ≠ e.1 := fun h => hane (h.trans hkey.symm)
        have hb : (e.1 == a) = false := beq_false_of_ne (Ne.symm hne)
        simp [hb]
      · have hnil : l.filter (fun x => x.1 == key) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hxb
          have hxe : x.1 = key := beq_iff_eq.mp hxb
          have hxL : x.1 ∈ L := by
            rw [hL]
            exact Proofs.Grouping.mem_firsts.mpr (List.mem_map_of_mem hx)
          exact hmem (hxe ▸ hxL)
        rw [filter_snoc_eq, hnil, List.nil_append]
        have hb : (e.1 == key) = true := by
          rw [← hkey]
          exact beq_self_eq_true key
        rw [hb]
        simp only [↓reduceIte, List.map_cons, List.map_nil]
        rw [← hkey]
    rw [htable_new]

private theorem foldl_setTableInsert_eq_tableSpec
    (l : List (List ℕ × G₁ × List (Fr p))) :
    l.foldl (fun tab e => setTableInsert e.1 e.2.2 e.2.1 tab) [] = tableSpec l := by
  have happend : ∀ (suf pre : List (List ℕ × G₁ × List (Fr p))),
      suf.foldl (fun tab e => setTableInsert e.1 e.2.2 e.2.1 tab) (tableSpec pre) =
        tableSpec (pre ++ suf) := by
    intro suf
    induction suf with
    | nil =>
      intro pre
      simp
    | cons e es ih =>
      intro pre
      rw [List.foldl_cons, setTableInsert_tableSpec_snoc]
      simpa [List.append_assoc] using ih (pre ++ [e])
  have hnil : (tableSpec (p := p) (G₁ := G₁) []) = [] := by unfold tableSpec; rfl
  have h := happend l []
  rw [hnil] at h
  simpa using h

private theorem map_range_getD {A : Type} (l : List A) (d : A) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  have hi : i < l.length := by simpa using hi2
  simp [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem find?_eq_some_of_mem_unique {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l) (hp : p x = true)
    (huniq : ∀ y ∈ l, p y = true → y = x) :
    l.find? p = some x := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    rw [List.find?_cons]
    by_cases hpa : p a = true
    · have hax : a = x := huniq a (by simp) hpa
      rw [hax] at hpa ⊢
      rw [hpa]
    · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpa']
      have hxne : x ≠ a := fun h => hpa (by rw [← h]; exact hp)
      have hx' : x ∈ as := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h hxne
        · exact h
      exact ih hx' fun y hy hpy => huniq y (by simp [hy]) hpy

private theorem query_point_eq_of_idxOf_eq (Q : List (VerifierQuery (Fr p) G₁))
    (hnd : (names slotOf Q).Nodup)
    {q1 q2 : VerifierQuery (Fr p) G₁} (hq1 : q1 ∈ Q) (hq2 : q2 ∈ Q)
    (h : (Proofs.Grouping.points (names slotOf Q)).idxOf q1.point =
        (Proofs.Grouping.points (names slotOf Q)).idxOf q2.point) :
    q1.point = q2.point := by
  have hm1 : (slotOf q1.commitment, q1.point) ∈ names slotOf Q :=
    List.mem_map_of_mem hq1
  have hm2 : (slotOf q2.commitment, q2.point) ∈ names slotOf Q :=
    List.mem_map_of_mem hq2
  exact (List.idxOf_inj (Proofs.Grouping.mem_points hm1)).mp h

private theorem query_eq_of_slot_point (Q : List (VerifierQuery (Fr p) G₁))
    (hnd : (names slotOf Q).Nodup)
    {q1 q2 : VerifierQuery (Fr p) G₁} (hq1 : q1 ∈ Q) (hq2 : q2 ∈ Q)
    (hs : slotOf q1.commitment = slotOf q2.commitment) (hp : q1.point = q2.point) :
    q1 = q2 := by
  have hnd' : (Q.map fun q => (slotOf q.commitment, q.point)).Nodup := by
    simpa [Proofs.Grouping.names] using hnd
  have hQnd : Q.Nodup :=
    List.Nodup.of_map (fun q => (slotOf q.commitment, q.point)) hnd'
  have hinj := (List.nodup_map_iff_inj_on hQnd).mp hnd'
  exact hinj q1 hq1 q2 hq2 (Prod.ext hs hp)

private theorem slotGroup_payload [One G₁]
    (Q : List (VerifierQuery (Fr p) G₁))
    (cm : Array (CD (Fr p) G₁)) (ps : Array (Array (Fr p)))
    (hG : Proofs.Grouping.IsGrouping slotOf Q cm ps)
    (hnd : (names slotOf Q).Nodup)
    (hcom : ∀ q1 ∈ Q, ∀ q2 ∈ Q, slotOf q1.commitment = slotOf q2.commitment →
      refVal q1.commitment = refVal q2.commitment)
    (cd : CD (Fr p) G₁) (hcd : cd ∈ cm.toList) :
    slotItems Q (slotOf cd.commitment) ≠ [] ∧
      (match slotItems Q (slotOf cd.commitment) with
        | t :: _ => t.2.1 | [] => 1) = refVal cd.commitment ∧
      valsOfItems (slotItems Q (slotOf cd.commitment)) = cd.evals.toList := by
  classical
  set s := slotOf cd.commitment with hs_def
  -- cd's slot is a key, hence a slot first occurrence
  have hcd_slot_mem : s ∈ Proofs.Grouping.keys (names slotOf Q) := by
    have hmem := List.mem_map_of_mem (f := fun cd : CD (Fr p) G₁ => slotOf cd.commitment) hcd
    rw [hG.keys] at hmem
    exact hmem
  have hsFirst : s ∈ slotFirsts (Q.map fun q => slotOf q.commitment) := by
    rw [← keys_names_slots Q]
    exact hcd_slot_mem
  -- nonempty
  have hsSlots : s ∈ Q.map fun q => slotOf q.commitment := slotMem_firsts.mp hsFirst
  obtain ⟨q0, hq0Q, hq0s⟩ := List.mem_map.mp hsSlots
  have hq0f : q0 ∈ Q.filter fun q => slotOf q.commitment == s := by
    rw [List.mem_filter]
    exact ⟨hq0Q, beq_iff_eq.mpr hq0s⟩
  have hmem0 : (slotPts Q).idxOf q0.point ∈ (slotItems Q s).map (·.1) := by
    unfold slotItems
    exact List.mem_map_of_mem (List.mem_map_of_mem hq0f)
  have hne : slotItems Q s ≠ [] := by
    intro h
    rw [h] at hmem0
    cases hmem0
  -- com of every item
  have hcom_item : ∀ t ∈ slotItems Q s, t.2.1 = refVal cd.commitment := by
    intro t ht
    unfold slotItems at ht
    obtain ⟨q, hqf, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hqQ, hqcond⟩ := List.mem_filter.mp hqf
    change refVal q.commitment = refVal cd.commitment
    have hqs : slotOf q.commitment = s := beq_iff_eq.mp hqcond
    obtain ⟨q', hq'Q, hq'c⟩ := hG.src cd hcd
    have hq's : slotOf q'.commitment = s := by
      rw [← hq'c]
    have hval := hcom q' hq'Q q hqQ (hq's.trans hqs.symm)
    rw [hq'c]
    exact hval.symm
  have hcom_head : (match slotItems Q s with | t :: _ => t.2.1 | [] => (1 : G₁)) =
      refVal cd.commitment := by
    obtain ⟨t, ts, hitems⟩ := List.exists_cons_of_ne_nil hne
    rw [hitems]
    exact hcom_item t (by rw [hitems]; simp)
  refine ⟨hne, hcom_head, ?_⟩
  -- values
  have hset_eq : setOfItems (slotItems Q s) = Proofs.Grouping.numbers (names slotOf Q) s :=
    slotGroup_set_eq Q s
  have hnums_nodup : (Proofs.Grouping.numbers (names slotOf Q) s).Nodup :=
    Proofs.Grouping.numbers_nodup hnd s
  have hlen_val : (valsOfItems (slotItems Q s)).length = cd.evals.toList.length := by
    unfold valsOfItems
    rw [List.length_map, hset_eq]
    have hsz := hG.size cd hcd
    have hsz' : cd.evals.toList.length =
        (Proofs.Grouping.numbers (names slotOf Q) s).length := by
      simpa [hs_def] using hsz
    rw [hsz']
  refine List.ext_getElem hlen_val fun j hjv hjc => ?_
  have hj_set : j < (setOfItems (slotItems Q s)).length := by
    unfold valsOfItems at hjv
    simpa using hjv
  have hnums_j : j < (Proofs.Grouping.numbers (names slotOf Q) s).length := by
    simpa [hset_eq] using hj_set
  set pid := (Proofs.Grouping.numbers (names slotOf Q) s)[j]'hnums_j with hpid_def
  have hset_j : (setOfItems (slotItems Q s))[j]'hj_set = pid := by
    rw [hpid_def]
    exact List.getElem_of_eq hset_eq hj_set
  simp only [valsOfItems, List.getElem_map]
  rw [hset_j]
  have hmem_num : pid ∈ Proofs.Grouping.numbers (names slotOf Q) s := by
    exact List.mem_iff_getElem.mpr ⟨j, hnums_j, rfl⟩
  have hmem_row : pid ∈ Proofs.Grouping.rowOf (names slotOf Q) s :=
    (Proofs.Grouping.mem_numbers).mp hmem_num
  rw [rowOf_names Q s] at hmem_row
  obtain ⟨q, hqf, hgq⟩ := List.mem_map.mp hmem_row
  obtain ⟨hqQ, hqcond⟩ := List.mem_filter.mp hqf
  have hqs : slotOf q.commitment = s := beq_iff_eq.mp hqcond
  have hFq_mem : (slotPts Q).idxOf q.point ∈ (slotItems Q s).map (·.1) := by
    unfold slotItems slotPts
    exact List.mem_map_of_mem (List.mem_map_of_mem hqf)
  have hFq_mem' : ((slotPts Q).idxOf q.point, refVal q.commitment, q.eval) ∈ slotItems Q s := by
    unfold slotItems slotPts
    exact List.mem_map_of_mem hqf
  have hpq : (fun t : ℕ × G₁ × Fr p => t.1 == pid)
      ((slotPts Q).idxOf q.point, refVal q.commitment, q.eval) = true :=
    beq_iff_eq.mpr hgq
  have huniq : ∀ y ∈ slotItems Q s, (fun t : ℕ × G₁ × Fr p => t.1 == pid) y = true →
      y = ((slotPts Q).idxOf q.point, refVal q.commitment, q.eval) := by
    intro y hy hpy
    unfold slotItems at hy
    obtain ⟨q2, hq2f, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hq2Q, hq2cond⟩ := List.mem_filter.mp hq2f
    have hq2s : slotOf q2.commitment = s := beq_iff_eq.mp hq2cond
    have hg2 : (slotPts Q).idxOf q2.point = (slotPts Q).idxOf q.point := by
      have h2 : (slotPts Q).idxOf q2.point = pid := beq_iff_eq.mp hpy
      exact h2.trans hgq.symm
    have hp2 : q2.point = q.point :=
      query_point_eq_of_idxOf_eq Q hnd hq2Q hqQ hg2
    have hq_eq : q2 = q :=
      query_eq_of_slot_point Q hnd hq2Q hqQ (hq2s.trans hqs.symm) hp2
    rw [hq_eq]
  have hfind := find?_eq_some_of_mem_unique hFq_mem' hpq huniq
  rw [hfind]
  simp only [Option.map_some, Option.getD_some]
  have hEv := hG.evals cd hcd q hqQ (hqs.trans hs_def)
  have hidx1 : (Proofs.Grouping.numbers (names slotOf Q) (slotOf q.commitment)).idxOf
      ((Proofs.Grouping.points (names slotOf Q)).idxOf q.point) = j := by
    rw [hqs]
    change (Proofs.Grouping.numbers (names slotOf Q) s).idxOf
      ((slotPts Q).idxOf q.point) = j
    rw [show (slotPts Q).idxOf q.point = pid from hgq, hpid_def]
    exact List.Nodup.idxOf_getElem hnums_nodup j hnums_j
  have hjc' : j < cd.evals.size := by
    simpa [Array.length_toList] using hjc
  have hEv' : cd.evals[j]? = some q.eval := by
    simpa only [hidx1] using hEv
  rw [Array.getElem?_eq_getElem hjc'] at hEv'
  exact (Option.some.inj hEv').symm

private theorem foldl_congr_of_pointwise {α β : Type} (l : List α)
    (f g : β → α → β) (init : β)
    (h : ∀ a ∈ l, ∀ b, f b a = g b a) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih =>
    rw [List.foldl_cons, List.foldl_cons, h a (by simp) init]
    exact ih _ fun x hx b => h x (by simp [hx]) b

private theorem tableOfGroups_eq_entries [One G₁]
    (Q : List (VerifierQuery (Fr p) G₁))
    (cm : Array (CD (Fr p) G₁)) (ps : Array (Array (Fr p)))
    (hG : Proofs.Grouping.IsGrouping slotOf Q cm ps)
    (hnd : (names slotOf Q).Nodup)
    (hcom : ∀ q1 ∈ Q, ∀ q2 ∈ Q, slotOf q1.commitment = slotOf q2.commitment →
      refVal q1.commitment = refVal q2.commitment) :
    tableOfGroups (slotGroupsSpec (Q.map fun q => slotOf q.commitment) (Q.map queryClaim)
        (pidsOf (Q.map queryClaim))) =
      tableSpec (cm.toList.map fun cd =>
        (Proofs.Grouping.numbers (names slotOf Q) (slotOf cd.commitment),
          refVal cd.commitment, cd.evals.toList)) := by
  classical
  have hstep : ∀ cd ∈ cm.toList, ∀ tab,
      (fun (tab : List (List ℕ × List (G₁ × List (Fr p))))
            (s : Option CommitSlot) =>
          let items := slotItems Q s
          let set := setOfItems items
          let vals := valsOfItems items
          let com := match items with | t :: _ => t.2.1 | [] => 1
          setTableInsert set vals com tab)
        tab (slotOf cd.commitment) =
      let e := (Proofs.Grouping.numbers (names slotOf Q) (slotOf cd.commitment),
        refVal cd.commitment, cd.evals.toList)
      setTableInsert e.1 e.2.2 e.2.1 tab := by
    intro cd hcd tab
    obtain ⟨hne, hcom_head, hvals⟩ := slotGroup_payload Q cm ps hG hnd hcom cd hcd
    dsimp only
    rw [slotGroup_set_eq Q (slotOf cd.commitment), hvals, hcom_head]
  unfold tableOfGroups
  rw [slotGroupsSpec_queries, List.foldl_map]
  rw [← keys_names_slots Q]
  rw [← hG.keys]
  rw [List.foldl_map]
  rw [← foldl_setTableInsert_eq_tableSpec]
  rw [List.foldl_map]
  apply foldl_congr_of_pointwise _ _ _ []
  intro cd hcd tab
  exact hstep cd hcd tab

private theorem tableSpec_cm_entries (Q : List (VerifierQuery (Fr p) G₁))
    (cm : Array (CD (Fr p) G₁)) (ps : Array (Array (Fr p)))
    (hG : Proofs.Grouping.IsGrouping slotOf Q cm ps) :
    tableSpec (cm.toList.map fun cd =>
        (Proofs.Grouping.numbers (names slotOf Q) (slotOf cd.commitment),
          refVal cd.commitment, cd.evals.toList)) =
      (List.range (Proofs.Grouping.sets (names slotOf Q)).length).map fun s =>
        ((Proofs.Grouping.sets (names slotOf Q)).getD s [],
          (members cm s).map fun cd => (refVal cd.commitment, cd.evals.toList)) := by
  classical
  set L := names slotOf Q with hL
  set setsL := Proofs.Grouping.sets L with hsets
  set entries := cm.toList.map fun cd =>
    (Proofs.Grouping.numbers L (slotOf cd.commitment),
      refVal cd.commitment, cd.evals.toList) with hentries
  have hkeys : cm.toList.map (fun cd => slotOf cd.commitment) = Proofs.Grouping.keys L := hG.keys
  have hentries_fst : entries.map (fun e => e.1) =
      (Proofs.Grouping.keys L).map (Proofs.Grouping.numbers L) := by
    simp only [hentries, List.map_map, Function.comp_def]
    change List.map ((Proofs.Grouping.numbers L) ∘ (fun cd => slotOf cd.commitment)) cm.toList =
      List.map (Proofs.Grouping.numbers L) (Proofs.Grouping.keys L)
    rw [← List.map_map, hkeys]
  have hfirsts : firsts (entries.map fun e => e.1) = setsL := by
    rw [hentries_fst]
    rfl
  have hsets_nodup : setsL.Nodup := Proofs.Grouping.firsts_nodup _
  have hfilter : ∀ s < setsL.length,
      (entries.filter fun e => e.1 == setsL.getD s []).map
          (fun e => (e.2.1, e.2.2)) =
        (members cm s).map fun cd => (refVal cd.commitment, cd.evals.toList) := by
    intro s hs
    set key := setsL.getD s [] with hkey
    have hkey_mem : key ∈ setsL := by
      rw [hkey, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
      exact List.getElem_mem hs
    have hkey_idx : setsL.idxOf key = s := by
      rw [hkey, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
      exact List.Nodup.idxOf_getElem hsets_nodup s hs
    have h1 : entries.filter (fun e => e.1 == key) =
        (cm.toList.filter fun cd =>
            Proofs.Grouping.numbers L (slotOf cd.commitment) == key).map
          (fun cd => (Proofs.Grouping.numbers L (slotOf cd.commitment),
            refVal cd.commitment, cd.evals.toList)) := by
      simp only [entries, List.filter_map]
      rfl
    have h2 : cm.toList.filter (fun cd =>
            Proofs.Grouping.numbers L (slotOf cd.commitment) == key) =
        members cm s := by
      unfold members
      refine List.filter_congr fun cd hcd => ?_
      have hnum_mem : Proofs.Grouping.numbers L (slotOf cd.commitment) ∈ setsL := by
        apply Proofs.Grouping.numbers_mem_sets
        have hm := List.mem_map_of_mem
          (f := fun cd : CD (Fr p) G₁ => slotOf cd.commitment) hcd
        rw [hkeys] at hm
        exact hm
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, beq_iff_eq]
      constructor
      · intro h
        rw [hG.index cd hcd, h, hkey_idx]
      · intro h
        apply (List.idxOf_inj hnum_mem).mp
        have hidx : setsL.idxOf (Proofs.Grouping.numbers L (slotOf cd.commitment)) = s :=
          (hG.index cd hcd).symm.trans h
        rw [hidx, ← hkey_idx]
    rw [h1, h2, List.map_map, Function.comp_def]
  unfold tableSpec
  rw [hfirsts]
  have hrange : (List.range setsL.length).map (fun s => setsL.getD s []) = setsL :=
    map_range_getD setsL []
  conv_lhs =>
    rw [show setsL = (List.range setsL.length).map (fun s => setsL.getD s []) from hrange.symm]
  rw [List.map_map]
  refine List.map_congr_left fun s hs => ?_
  have hs' : s < setsL.length := List.mem_range.mp hs
  change (setsL.getD s [],
      (entries.filter fun e => e.1 == setsL.getD s []).map (fun e => (e.2.1, e.2.2))) =
    (setsL.getD s [], (members cm s).map fun cd => (refVal cd.commitment, cd.evals.toList))
  rw [hfilter s hs']

private theorem slots_zip_pids_nodup (Q : List (VerifierQuery (Fr p) G₁))
    (hnd : (names slotOf Q).Nodup) :
    ((Q.map fun q => slotOf q.commitment).zip
      (pidsOf (Q.map queryClaim))).Nodup := by
  classical
  set L := names slotOf Q with hL
  set pts := Proofs.Grouping.points L with hpts
  rw [pidsOf_queryClaims]
  set z := (Q.map fun q => slotOf q.commitment).zip
    (Q.map fun q => pts.idxOf q.point) with hz
  have hmap : z.map (fun p : Option CommitSlot × ℕ => (p.1, pts.getD p.2 0)) =
      names slotOf Q := by
    apply List.ext_getElem
    · simp [hz, Proofs.Grouping.names]
    · intro i hi1 hi2
      have hlenQ : i < Q.length := by simpa [Proofs.Grouping.names] using hi2
      have hlen_s : i < (Q.map fun q => slotOf q.commitment).length := by
        simpa using hlenQ
      have hlen_p : i < (Q.map fun q => pts.idxOf q.point).length := by
        simpa using hlenQ
      have hlen_z : i < ((Q.map fun q => slotOf q.commitment).zip
          (Q.map fun q => pts.idxOf q.point)).length := by
        rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hlen_s, hlen_p⟩
      have hi1' : i < z.length := by simpa [hz] using hlen_z
      have hzget : z[i]'hi1' = (slotOf (Q[i]'hlenQ).commitment, pts.idxOf (Q[i]'hlenQ).point) := by
        rw [List.getElem_of_eq hz hi1']
        rw [List.getElem_zip]
        simp [List.getElem_map, hlenQ]
      have hnamesget : (names slotOf Q)[i]'hi2 =
          (slotOf (Q[i]'hlenQ).commitment, (Q[i]'hlenQ).point) := by
        unfold Proofs.Grouping.names
        exact List.getElem_map (f := fun q : VerifierQuery (Fr p) G₁ =>
          (slotOf q.commitment, q.point)) (l := Q) (i := i)
      rw [List.getElem_map, hzget, hnamesget]
      have hmem : (Q[i]'hlenQ).point ∈ pts := by
        have hm : (slotOf (Q[i]'hlenQ).commitment, (Q[i]'hlenQ).point) ∈ L := by
          rw [hL]
          exact List.mem_map_of_mem (List.getElem_mem hlenQ)
        exact Proofs.Grouping.mem_points hm
      rw [getD_idxOf hmem]
  have hnodup_map : (z.map (fun p : Option CommitSlot × ℕ => (p.1, pts.getD p.2 0))).Nodup := by
    rw [hmap]; exact hnd
  exact List.Nodup.of_map _ hnodup_map

private theorem filterMap_getElem?_eq_map_getD {A : Type} (l : List ℕ) (xs : List A) (d : A)
    (h : ∀ i ∈ l, i < xs.length) :
    l.filterMap (fun i => xs[i]?) = l.map fun i => xs.getD i d := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    have hi : i < xs.length := h i (by simp)
    have htail : ∀ j ∈ is, j < xs.length := fun j hj => h j (by simp [hj])
    rw [List.filterMap_cons, List.getElem?_eq_getElem hi, List.map_cons,
      ih htail]
    have hgd : xs.getD i d = xs[i]'hi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hgd]

private theorem tableToSets_eq_groupingSets (Q : List (VerifierQuery (Fr p) G₁))
    (cm : Array (CD (Fr p) G₁)) (ps : Array (Array (Fr p)))
    (hG : Proofs.Grouping.IsGrouping slotOf Q cm ps) :
    tableToSets (Proofs.Grouping.points (names slotOf Q))
      ((List.range (Proofs.Grouping.sets (names slotOf Q)).length).map fun s =>
        ((Proofs.Grouping.sets (names slotOf Q)).getD s [],
          (members cm s).map fun cd => (refVal cd.commitment, cd.evals.toList)))
    = groupingSets cm ps := by
  classical
  set L := names slotOf Q with hL
  set pts := Proofs.Grouping.points L with hpts
  set setsL := Proofs.Grouping.sets L with hsets
  set innerTab := (List.range setsL.length).map fun s =>
    (setsL.getD s [], (members cm s).map fun cd => (refVal cd.commitment, cd.evals.toList))
    with htab
  have htab_len : innerTab.length = setsL.length := by simp [innerTab]
  have hps_len : ps.size = setsL.length := hG.size_eq
  have hget_tab : ∀ i < setsL.length,
      innerTab.getD i ([], []) =
        (setsL.getD i [], (members cm i).map fun cd => (refVal cd.commitment, cd.evals.toList)) := by
    intro i hi
    unfold innerTab
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simpa using hi), Option.map_some, Option.getD_some]
    simp [List.getElem_range]
  have horder : MultiPrepare.sortById (fun i => ((innerTab.getD i ([], [])).1.length, i))
        (List.range innerTab.length) = setOrder ps := by
    rw [htab_len]
    rw [show MultiPrepare.sortById (fun i => ((innerTab.getD i ([], [])).1.length, i))
        (List.range setsL.length) =
        MultiPrepare.sortById (fun i => ((setsL.getD i []).length, i))
          (List.range setsL.length) from by
      congr 1
      funext i
      by_cases hi : i < setsL.length
      · simp only [hget_tab i hi]
      · have h1 : innerTab.length ≤ i := by simp [htab_len, Nat.le_of_not_lt hi]
        have h2 : setsL.length ≤ i := Nat.le_of_not_lt hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, Option.getD_none,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none h2, Option.getD_none]]
    have hso : setOrder ps = Proofs.Grouping.order L := hG.order_eq
    rw [hso]
    unfold Proofs.Grouping.order
    rfl
  unfold tableToSets groupingSets
  dsimp only
  rw [horder]
  -- filtered map with innerTab, order is setOrder ps
  have hfilt : (setOrder ps).filterMap (fun i => innerTab[i]?) =
      (setOrder ps).map fun i => innerTab.getD i ([], []) := by
    apply filterMap_getElem?_eq_map_getD
    intro i hi
    rw [htab_len]
    exact hps_len ▸ BuildQAux.setOrder_lt ps hi
  rw [hfilt]
  have horder_len : (setOrder ps).length = ps.size := BuildQAux.setOrder_length ps
  have hmap_order : ((setOrder ps).map fun i => innerTab.getD i ([], [])) =
      (List.range ps.size).map fun k => innerTab.getD ((setOrder ps).getD k 0) ([], []) := by
    calc ((setOrder ps).map fun i => innerTab.getD i ([], []))
        = (((List.range (setOrder ps).length).map fun i => (setOrder ps).getD i 0).map
            fun i => innerTab.getD i ([], [])) := by
          rw [map_range_getD (setOrder ps) 0]
      _ = (List.range ps.size).map fun k =>
            innerTab.getD ((setOrder ps).getD k 0) ([], []) := by
          rw [List.map_map, horder_len]
          rfl
  rw [hmap_order, List.map_map]
  apply List.map_congr_left
  intro k hk
  have hk' : k < ps.size := List.mem_range.mp hk
  set s := (setOrder ps).getD k 0 with hs_def
  have hs_lt : s < ps.size := BuildQAux.setOrder_getD_lt ps hk'
  have hs_sets : s < setsL.length := by rw [← hps_len]; exact hs_lt
  have htab_s := hget_tab s hs_sets
  simp only [Function.comp_def]
  rw [← hs_def, htab_s]
  have hgroup : (setsL.getD s []).filterMap (fun i => pts[i]?) =
      (ps.getD s #[]).toList := by
    have hg : Proofs.Grouping.groupPoints L s = (ps.getD s #[]).toList := by
      rw [hG.getD s, List.toList_toArray]
    rw [← hg]
    unfold Proofs.Grouping.groupPoints
    rw [hpts, hL, hsets]
  simp only
  rw [hgroup]

end GroupingSetAux


/-- **Code lemma 1 (grouping), in the `Formulas.setsOf` form (proposal C12).**

    * In words: if `constructIntermediateSets` with `kzgCommitBeq` succeeds on `queries` giving
      `(cm, ps)`, and the comparison on these queries is equality of their commitment slots (with
      the same value per slot), then `Formulas.setsOf` on the slots and claim triples of `queries`
      is `groupingSets cm ps`: the sets in `buildQ`'s order (`setOrder ps`), with each set's point
      list and its members `(refVal, evaluations)`.
    * Hypotheses: `h` (the grouping run), `hbeq` (comparison = equality of `slotOf`), `hcom` (the
      commitment value is determined by the slot).
    * Does not say: anything about `x1` or the batch weights (`buildQ_sound`).
    * Proof: `grouping_ok` gives `IsGrouping slotOf`; `setsOf_eq_table` computes `setsOf` as
      `tableToSets` of `slotGroupsSpec`; `tableOfGroups_eq_entries` and `tableSpec_cm_entries`
      identify the table with the grouping's members; `tableToSets_eq_groupingSets` matches the
      order with `setOrder ps`. -/
theorem grouping_setsOf (queries : Array (VerifierQuery (Fr p) G₁))
    (cm : Array (CD (Fr p) G₁)) (ps : Array (Array (Fr p)))
    (h : constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) queries = .ok (cm, ps))
    (hbeq : ∀ a ∈ queries.toList, ∀ b ∈ queries.toList,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) a.commitment b.commitment =
        decide (slotOf a.commitment = slotOf b.commitment))
    (hcom : ∀ q1 ∈ queries.toList, ∀ q2 ∈ queries.toList,
      slotOf q1.commitment = slotOf q2.commitment →
      refVal q1.commitment = refVal q2.commitment) :
    Midfall.Security.Abstract.Formulas.setsOf
      (queries.toList.map fun q => slotOf q.commitment)
      (queries.toList.map fun q => (q.point, refVal q.commitment, q.eval)) =
      some (groupingSets cm ps) := by
  classical
  have hn : (Proofs.Grouping.names slotOf queries.toList).Nodup := by
    by_contra hn
    obtain ⟨e, he⟩ := Proofs.Grouping.grouping_err hbeq hn
    rw [h] at he
    cases he
  obtain ⟨cm', ps', h', hG⟩ := Proofs.Grouping.grouping_ok hbeq hn
  rw [h] at h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h')
  have h1 : (queries.toList.map fun q => slotOf q.commitment).length =
      (queries.toList.map fun q => (q.point, refVal q.commitment, q.eval)).length := by simp
  have hndp := GroupingSetAux.slots_zip_pids_nodup queries.toList hn
  have hndp' : ((queries.toList.map fun q => slotOf q.commitment).zip
      (GroupingSetAux.pidsOf
        (queries.toList.map fun q => (q.point, refVal q.commitment, q.eval)))).Nodup := hndp
  have hsets := GroupingSetAux.setsOf_eq_table
    (queries.toList.map fun q => slotOf q.commitment)
    (queries.toList.map fun q => (q.point, refVal q.commitment, q.eval)) h1 hndp'
  have hpts : Proofs.Grouping.firsts
      ((queries.toList.map fun q => (q.point, refVal q.commitment, q.eval)).map
        fun c => c.1) =
      Proofs.Grouping.points (Proofs.Grouping.names slotOf queries.toList) := by
    have hmap : (queries.toList.map fun q => (q.point, refVal q.commitment, q.eval)).map
          (fun c => c.1) = queries.toList.map fun q => q.point := by
      simp only [List.map_map, Function.comp_def]
    rw [hmap, ← GroupingSetAux.points_names]
  rw [hpts] at hsets
  have htab := GroupingSetAux.tableOfGroups_eq_entries queries.toList cm ps hG hn hcom
  have htab' : GroupingSetAux.tableOfGroups
      (GroupingSetAux.slotGroupsSpec (queries.toList.map fun q => slotOf q.commitment)
        (queries.toList.map fun q => (q.point, refVal q.commitment, q.eval))
        (GroupingSetAux.pidsOf
          (queries.toList.map fun q => (q.point, refVal q.commitment, q.eval)))) =
      GroupingSetAux.tableSpec (cm.toList.map fun cd =>
        (Proofs.Grouping.numbers (Proofs.Grouping.names slotOf queries.toList)
            (slotOf cd.commitment),
          refVal cd.commitment, cd.evals.toList)) := htab
  rw [htab'] at hsets
  rw [GroupingSetAux.tableSpec_cm_entries queries.toList cm ps hG] at hsets
  rw [GroupingSetAux.tableToSets_eq_groupingSets queries.toList cm ps hG] at hsets
  exact hsets

end Midfall.Security.Opening
