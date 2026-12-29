import MidfallSecurity.Abstract.Accepts
import MidfallSecurity.Opening.Rounds

/-!
# Opening.Abs: the multi-point opening on the abstract verifier's point sets

* What this file is: the grouped opening statement `Grouped.ofAbs` built from the point sets
  `V.sets` of the abstract verifier (`Abstract/Accepts.lean`, proposal C12), the algebraic model
  `ExplainedAbs` for the claims at arbitrary commitment values, and `opening_abs`: under the
  opening rows of `Abs.AcceptsZS`, the pairing equation, and polynomials explaining the proof's
  commitments, either every claim of the grouping is true, or `x1`, `x2`, `x3raw` or `x4` lies in
  the bad set of `Opening/Rounds`, or the residual polynomial is non-zero and vanishes at `τ`.
* Where it sits: imports `Abstract/Accepts` (the abstract verifier and its formulas) and
  `Opening/Rounds` (the grouped formulas and the opening core); consumed by the assembly
  (`abs_sound`).
* Main declarations: `ExplainedAbs`, `absSet`, `Grouped.ofAbs`, `setsOf_points_nodup`,
  `setsOf_member_comm`, `interp_eq_of_list`, `msm_eq_commit`, `opening_abs`.
* How to read it: `Grouped.ofAbs V polyOf` reads set `i` of `Grouped` as `V.sets[i]`: its points
  are the set's point list as a finset, its `n i` members are the entries of the member list, and
  member `j` has the polynomial `polyOf` of its commitment and the member's evaluations in the
  order of the set's points. Its `ClaimsTrue` therefore says: at every point of a set, the
  polynomial attached to each member commitment takes the value the member claims there.
* What it does not do: prove the bad-set counts (that is `Opening/Rounds`); construct `V`,
  `polyOf`, `fp` or `wp` (those come from the rows of T1 and `rep`); supply the membership of
  `pr.qEvals` in the sets (the opening rows need `pr.qEvals.length = V.sets.length`, assumed as
  `hqlen` because `Abs.AcceptsZS` does not fix that length).
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2 Midfall.Security.Abstract

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ## The algebraic model of the abstract opening claims -/

/-- **Explained claims of the abstract verifier**: a polynomial of degree `< N` for every
    commitment value occurring in `V.queries`, which the commitment denotes under `τ`
    (`c = [p(τ)]₁`). This is the abstract analogue of `ExplainedQueries`: the claims are the
    triples `(point, commitment value, claimed value)` of rows M8, so a function of the
    commitment value gives one polynomial to all claims with that value. Used by
    `Grouped.ofAbs` and `opening_abs`. -/
structure ExplainedAbs (τ : Fr p) (N : ℕ) (queries : List (Fr p × G₁ × Fr p))
    (poly : G₁ → (Fr p)[X]) : Prop where
  /-- Every explaining polynomial has degree `< N`. -/
  deg : ∀ q ∈ queries, (poly q.2.1).natDegree < N
  /-- The commitment of every claim is the commitment of its explaining polynomial. -/
  eq : ∀ q ∈ queries, q.2.1 = commit (P := P) τ (poly q.2.1)

/-- The set of `V.sets` at position `i` (the list element, not a defaulted `getD`). -/
def absSet (V : Abs.Values (Fr p) G₁) (i : Fin V.sets.length) :
    List (Fr p) × List (G₁ × List (Fr p)) :=
  V.sets[i.1]

/-- **The grouped statement of the abstract verifier** (the `Grouped` of `V.sets`). Set `i` has
    the points of `V.sets[i].1` as a finset, one member per entry of `V.sets[i].2`, member `j`
    has polynomial `polyOf` of its commitment and values the member's evaluation list read at the
    index of the point in the set's point list. Used by `opening_abs`; `ClaimsTrue` is that at
    every point of the set each member's polynomial takes the member's claimed value there. -/
noncomputable abbrev Grouped.ofAbs (V : Abs.Values (Fr p) G₁) (polyOf : G₁ → (Fr p)[X]) :
    Grouped p where
  m := V.sets.length
  pts i := (absSet V i).1.toFinset
  n i := (absSet V i).2.length
  poly i j := polyOf ((absSet V i).2[j.1]'j.2).1
  val i j z := ((absSet V i).2[j.1]'j.2).2.getD ((absSet V i).1.idxOf z) 0

@[simp] theorem Grouped.ofAbs_m (V : Abs.Values (Fr p) G₁) (polyOf : G₁ → (Fr p)[X]) :
    (Grouped.ofAbs V polyOf).m = V.sets.length := rfl

@[simp] theorem Grouped.ofAbs_pts (V : Abs.Values (Fr p) G₁) (polyOf : G₁ → (Fr p)[X])
    (i : Fin V.sets.length) :
    (Grouped.ofAbs V polyOf).pts i = (absSet V i).1.toFinset := rfl

@[simp] theorem Grouped.ofAbs_n (V : Abs.Values (Fr p) G₁) (polyOf : G₁ → (Fr p)[X])
    (i : Fin V.sets.length) :
    (Grouped.ofAbs V polyOf).n i = (absSet V i).2.length := rfl

@[simp] theorem Grouped.ofAbs_poly (V : Abs.Values (Fr p) G₁) (polyOf : G₁ → (Fr p)[X])
    (i : Fin V.sets.length) (j : Fin (absSet V i).2.length) :
    (Grouped.ofAbs V polyOf).poly i j = polyOf ((absSet V i).2[j.1]'j.2).1 := rfl

@[simp] theorem Grouped.ofAbs_val (V : Abs.Values (Fr p) G₁) (polyOf : G₁ → (Fr p)[X])
    (i : Fin V.sets.length) (j : Fin (absSet V i).2.length) (z : Fr p) :
    (Grouped.ofAbs V polyOf).val i j z =
      ((absSet V i).2[j.1]'j.2).2.getD ((absSet V i).1.idxOf z) 0 := rfl

/-- **What `val` is at a point of the set** when the set's point list has no duplicates: at the
    point at position `ℓ`, the member's evaluation at position `ℓ`. This is the reading of
    `ClaimsTrue` of `Grouped.ofAbs` as "at every point of the set, each member's polynomial takes
    the member's claimed evaluation at that point". Used to read `opening_abs`. -/
theorem Grouped.ofAbs_val_of_getElem (V : Abs.Values (Fr p) G₁) (polyOf : G₁ → (Fr p)[X])
    (i : Fin V.sets.length) (hnd : (absSet V i).1.Nodup)
    (j : Fin (absSet V i).2.length) (ℓ : ℕ) (hℓ : ℓ < (absSet V i).1.length) :
    (Grouped.ofAbs V polyOf).val i j ((absSet V i).1[ℓ]'hℓ) =
      ((absSet V i).2[j.1]'j.2).2.getD ℓ 0 := by
  simp only [Grouped.ofAbs_val]
  rw [List.Nodup.idxOf_getElem hnd ℓ hℓ]


/-! ## Facts about `Formulas.setsOf` used by the opening -/

/-- A slot group is good for the slot-group invariants: its point indices have no duplicate, and
    every item's commitment and point index come from the given lists `C0` and `P0`. Used by
    `slotGroups_go_good` and `setsOf_good`. -/
private def SlotGroupGood (C0 : List G₁) (P0 : List ℕ)
    (g : Formulas.SlotGroup (Fr p) G₁) : Prop :=
  (g.2.map (·.1)).Nodup ∧ ∀ t ∈ g.2, t.2.1 ∈ C0 ∧ t.1 ∈ P0

/-- An entry of the set table is good: its sorted point-index list has no duplicate, all its
    indices are in `P0`, and all its member commitments are in `C0`. Used by `foldlM_table_good`
    and `setsOf_good`. -/
private def SetEntryGood (C0 : List G₁) (P0 : List ℕ)
    (t : List ℕ × List (G₁ × List (Fr p))) : Prop :=
  t.1.Nodup ∧ (∀ i ∈ t.1, i ∈ P0) ∧ (∀ m ∈ t.2, m.1 ∈ C0)

/-- A property `P` of every element of a list survives replacing an entry by `a`, if it holds of
    `a`. Used by `slotGroupInsert_good` and `setTableInsert_good`. -/
private theorem all_mem_set {α : Type} {l : List α} {i : ℕ} {a : α} {P : α → Prop}
    (h : ∀ x ∈ l, P x) (ha : P a) : ∀ x ∈ l.set i a, P x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_set] at hk
  have hset : (l.set i a)[k] = if i = k then a else l[k] := List.getElem_set (by rw [List.length_set]; exact hk)
  rw [hset]
  by_cases hik : i = k
  · simp only [hik, if_true]; exact ha
  · simp only [hik, if_false]; exact h l[k] (List.getElem_mem hk)

/-- The point list built by `setsOf` has no duplicates. Used by `setsOf_good`. -/
private theorem foldl_pts_nodup (claims : List (Fr p × G₁ × Fr p)) :
    (claims.foldl (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) []).Nodup := by
  have h : ∀ (l : List (Fr p × G₁ × Fr p)) (acc : List (Fr p)), acc.Nodup →
      (l.foldl (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) acc).Nodup := by
    intro l
    induction l with
    | nil => intro acc hacc; simpa using hacc
    | cons c cs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      by_cases hc : c.1 ∈ acc
      · rw [if_pos hc]; exact ih acc hacc
      · rw [if_neg hc]
        refine ih (acc ++ [c.1]) (List.nodup_append.mpr ⟨hacc, by simp,
          fun a ha b hb => by
            rw [List.mem_singleton] at hb
            subst hb
            exact fun e => hc (e ▸ ha)⟩)
  exact h claims [] List.nodup_nil

/-- A point index found by `findIdx?` over `pts` is in range. Used by `setsOf_good`. -/
private theorem findIdx?_lt {pts : List (Fr p)} {p : Fr p → Bool} {i : ℕ}
    (h : pts.findIdx? p = some i) : i < pts.length :=
  (List.findIdx?_eq_some_iff_getElem.mp h).1

/-- `mapM` over `findIdx?` returns one index per claim, each in range of `pts`. Used by
    `setsOf_good`. -/
private theorem mapM_findIdx?_spec (pts : List (Fr p)) :
    ∀ (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ),
      claims.mapM (fun c => pts.findIdx? (fun q => q == c.1)) = some pids →
      pids.length = claims.length ∧ ∀ i ∈ pids, i < pts.length := by
  intro claims
  induction claims with
  | nil =>
    intro pids h
    rw [List.mapM_nil] at h
    simp only [pure, Option.some.injEq] at h
    subst h
    simp
  | cons c cs ih =>
    intro pids h
    rw [List.mapM_cons] at h
    cases hf : pts.findIdx? (fun q => q == c.1) with
    | none => simp [hf] at h
    | some i =>
      simp only [hf] at h
      cases hrest : cs.mapM (fun c => pts.findIdx? (fun q => q == c.1)) with
      | none => simp [hrest] at h
      | some pids' =>
        simp [hrest] at h
        have hpids : pids = i :: pids' := h.symm
        subst hpids
        obtain ⟨hlen', hlt'⟩ := ih pids' hrest
        refine ⟨by simp [hlen'], ?_⟩
        intro j hj
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact findIdx?_lt hf
        · exact hlt' j hj

/-- Inserting a claim into the slot groups preserves `SlotGroupGood`. Used by
    `slotGroups_go_good`. -/
private theorem slotGroupInsert_good (s : Option CommitSlot) (item : Formulas.SlotItem (Fr p) G₁)
    (gs gs' : List (Formulas.SlotGroup (Fr p) G₁)) (C0 : List G₁) (P0 : List ℕ)
    (hins : Formulas.slotGroupInsert s item gs = some gs')
    (hgs : ∀ g ∈ gs, SlotGroupGood C0 P0 g)
    (hcom : item.2.1 ∈ C0) (hpid : item.1 ∈ P0) :
    ∀ g ∈ gs', SlotGroupGood C0 P0 g := by
  unfold Formulas.slotGroupInsert at hins
  cases hf : gs.findIdx? (fun g => g.1 == s) with
  | none =>
    simp only [hf] at hins
    have hgs' : gs' = gs ++ [(s, [item])] := (Option.some.inj hins).symm
    subst hgs'
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hgs g hg
    · rw [List.mem_singleton] at hg
      subst hg
      refine ⟨by simp, ?_⟩
      intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      exact ⟨hcom, hpid⟩
  | some i =>
    have hi : i < gs.length := (List.findIdx?_eq_some_iff_getElem.mp hf).1
    rw [hf] at hins
    dsimp only at hins
    cases hany : (gs.getD i (none, [])).2.any (fun t => t.1 == item.1) with
    | true =>
      rw [hany] at hins
      cases hins
    | false =>
      rw [hany] at hins
      simp only [Bool.false_eq_true, ite_false] at hins
      have hgs' : gs' = gs.set i (s, (gs.getD i (none, [])).2 ++ [item]) :=
        (Option.some.inj hins).symm
      subst hgs'
      have hget : gs.getD i (none, []) = gs[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      have hgood_i : SlotGroupGood C0 P0 (gs.getD i (none, [])) := by
        rw [hget]; exact hgs gs[i] (List.getElem_mem hi)
      have hnot : ∀ t ∈ (gs.getD i (none, [])).2, t.1 ≠ item.1 := by
        have hf := List.any_eq_false.mp hany
        intro t ht e
        exact hf t ht (beq_iff_eq.mpr e)
      have hnew : SlotGroupGood C0 P0 (s, (gs.getD i (none, [])).2 ++ [item]) := by
        refine ⟨?_, ?_⟩
        · rw [List.map_append, List.nodup_append]
          refine ⟨hgood_i.1, by simp, ?_⟩
          intro a ha b hb
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
          subst hb
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
          exact hnot t ht
        · intro t ht
          rcases List.mem_append.mp ht with ht | ht
          · exact hgood_i.2 t ht
          · rw [List.mem_singleton] at ht
            subst ht
            exact ⟨hcom, hpid⟩
      -- The old entry at `i` is replaced; all other entries keep their property.
      exact all_mem_set hgs hnew

/-- The slot groups returned by `slotGroups` carry the invariants of `SlotGroupGood`. Used by
    `setsOf_good`. -/
private theorem slotGroups_go_good {C0 : List G₁} {P0 : List ℕ} :
    ∀ (slots : List (Option CommitSlot)) (claims : List (Fr p × G₁ × Fr p))
      (pids : List ℕ) (gs res : List (Formulas.SlotGroup (Fr p) G₁)),
      Formulas.slotGroups.go slots claims pids gs = some res →
      (∀ g ∈ gs, SlotGroupGood C0 P0 g) →
      (∀ c ∈ claims, c.2.1 ∈ C0) →
      (∀ i ∈ pids, i ∈ P0) →
      ∀ g ∈ res, SlotGroupGood C0 P0 g := by
  intro slots
  induction slots with
  | nil =>
    intro claims pids gs res h hgs hc hp
    match claims, pids with
    | [], [] =>
      simp only [Formulas.slotGroups.go] at h
      rw [Option.some.injEq] at h
      subst h
      exact hgs
    | [], _ :: _ => simp [Formulas.slotGroups.go] at h
    | _ :: _, [] => simp [Formulas.slotGroups.go] at h
    | _ :: _, _ :: _ => simp [Formulas.slotGroups.go] at h
  | cons s ss ih =>
    intro claims pids gs res h hgs hc hp
    match claims, pids with
    | [], _ => simp [Formulas.slotGroups.go] at h
    | _ :: _, [] => simp [Formulas.slotGroups.go] at h
    | c :: cs, i :: is =>
      simp only [Formulas.slotGroups.go] at h
      cases hins : Formulas.slotGroupInsert s (i, c.2.1, c.2.2) gs with
      | none =>
        rw [hins] at h
        cases h
      | some gs' =>
        rw [hins] at h
        simp only [bind, Option.bind, pure] at h
        have hgood' : ∀ g ∈ gs', SlotGroupGood C0 P0 g :=
          slotGroupInsert_good s (i, c.2.1, c.2.2) gs gs' C0 P0 hins hgs
            (hc c (by simp)) (hp i (by simp))
        exact ih cs is gs' res h hgood' (fun c' hc' => hc c' (by simp [hc']))
          (fun i' hi' => hp i' (by simp [hi']))

/-- Inserting a member into the set table preserves `SetEntryGood`. Used by `setsOf_good`. -/
private theorem setTableInsert_good (set : List ℕ) (vals : List (Fr p)) (com : G₁)
    (tab : List (List ℕ × List (G₁ × List (Fr p)))) (C0 : List G₁) (P0 : List ℕ)
    (hsetnd : set.Nodup) (hsetP : ∀ i ∈ set, i ∈ P0) (hcom : com ∈ C0)
    (htab : ∀ t ∈ tab, SetEntryGood C0 P0 t) :
    ∀ t ∈ Formulas.setTableInsert set vals com tab, SetEntryGood C0 P0 t := by
  unfold Formulas.setTableInsert
  cases hf : tab.findIdx? (fun t => t.1 == set) with
  | none =>
    simp only [hf]
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact htab t ht
    · rw [List.mem_singleton] at ht
      subst ht
      refine ⟨hsetnd, hsetP, ?_⟩
      intro m hm
      rw [List.mem_singleton] at hm
      subst hm
      exact hcom
  | some i =>
    have hi : i < tab.length := (List.findIdx?_eq_some_iff_getElem.mp hf).1
    simp only [hf]
    have hget : tab.getD i ([], []) = tab[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    have hold := htab tab[i] (List.getElem_mem hi)
    have hnew : SetEntryGood C0 P0 (set, (tab.getD i ([], [])).2 ++ [(com, vals)]) := by
      refine ⟨hsetnd, hsetP, ?_⟩
      intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · rw [hget] at hm
        exact hold.2.2 m hm
      · rw [List.mem_singleton] at hm
        subst hm
        exact hcom
    exact all_mem_set htab hnew

/-- A `foldlM` step on the set table preserves `SetEntryGood`, when each group inserted is good.
    Used by `setsOf_good`. -/
private theorem foldlM_table_good {β α : Type} (step : β → α → Option β) (Inv : β → Prop)
    (InvA : α → Prop)
    (hstep : ∀ b a b', step b a = some b' → Inv b → InvA a → Inv b')
    (l : List α) : ∀ (b b' : β), l.foldlM step b = some b' → Inv b →
      (∀ a ∈ l, InvA a) → Inv b' := by
  induction l with
  | nil =>
    intro b b' h hb _
    rw [List.foldlM_nil] at h
    simp only [pure, Option.some.injEq] at h
    subst h
    exact hb
  | cons a l ih =>
    intro b b' h hb hall
    have ha : InvA a := hall a List.mem_cons_self
    have htail : ∀ x ∈ l, InvA x := fun x hx => hall x (List.mem_cons_of_mem a hx)
    rw [List.foldlM_cons] at h
    cases hs : step b a with
    | none => simp [hs] at h
    | some b1 =>
      simp only [hs] at h
      exact ih b1 b' h (hstep b a b1 hs hb ha) htail

/-- **A `filterMap` of a no-duplicate list is no-duplicate** when two entries with the same image
    are equal (for entries where the map is defined). Used by `setsOf_good`. -/
private theorem nodup_filterMap {α β : Type} (f : α → Option β) {l : List α} (hl : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, ∀ x : β, f a = some x → f b = some x → a = b) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, has⟩ := hl
    have hsub : ∀ x ∈ as, ∀ y ∈ as, ∀ z : β, f x = some z → f y = some z → x = y :=
      fun x hx y hy z hx' hy' =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) z hx' hy'
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih has hsub
    | some b =>
      rw [List.nodup_cons]
      refine ⟨?_, ih has hsub⟩
      intro hb
      obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.mp hb
      have hxa : x = a := hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self b hfx hfa
      subst hxa
      exact ha hx

/-- **Facts about `Formulas.setsOf`**: every point set it returns has distinct points, and every
    member commitment it returns occurs in the claim list. Used by `opening_abs`. -/
theorem setsOf_good (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p))
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (h : Formulas.setsOf slots claims = some sets) :
    ∀ S ∈ sets, S.1.Nodup ∧ ∀ m ∈ S.2, m.1 ∈ claims.map (fun c => c.2.1) := by
  let pts : List (Fr p) := claims.foldl
    (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) []
  let C0 : List G₁ := claims.map (fun c => c.2.1)
  let P0 : List ℕ := List.range pts.length
  unfold Formulas.setsOf at h
  dsimp only at h
  simp only [List.contains_iff_mem] at h
  by_cases hlen : slots.length = claims.length
  swap
  · rw [if_neg hlen] at h
    simp at h
  rw [if_pos hlen] at h
  have hpts_nd : pts.Nodup := foldl_pts_nodup claims
  cases hpids : List.mapM (fun c => List.findIdx? (fun q => q == c.1) pts) claims with
  | none =>
    rw [hpids] at h
    simp only [bind, Option.bind, pure] at h
    simp at h
  | some pids =>
    rw [hpids] at h
    simp only [bind, Option.bind, pure] at h
    obtain ⟨hpids_len, hpids_lt⟩ := mapM_findIdx?_spec pts claims pids hpids
    cases hgs : Formulas.slotGroups slots claims pids with
    | none =>
      rw [hgs] at h
      simp only [bind, Option.bind, pure] at h
      simp at h
    | some gs =>
      rw [hgs] at h
      simp only [bind, Option.bind, pure] at h
      simp only [List.getD_eq_getElem?_getD] at h
      -- Define the table step and read `h` as the `Option.bind` of the table fold.
      let step : List (List ℕ × List (G₁ × List (Fr p))) →
          Formulas.SlotGroup (Fr p) G₁ → Option (List (List ℕ × List (G₁ × List (Fr p)))) :=
        fun tab g =>
          match Formulas.groupValues g.2 (natSort (List.map (fun x => x.1) g.2)),
              fun vals =>
                match g.2 with
                | t :: tail => some (Formulas.setTableInsert
                    (natSort (List.map (fun x => x.1) g.2)) vals t.2.1 tab)
                | [] => none with
          | none, x => none
          | some a, f => f a
      split at h
      · cases h
      · rename_i tabval htab
        have hsets_eq : sets = List.map (fun t =>
            (List.filterMap (fun i =>
              (List.foldl (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) [] claims)[i]?)
              t.1, t.2))
            (List.filterMap (fun i => tabval[i]?)
              (MultiPrepare.sortById (fun i => ((tabval.getD i ([], [])).1.length, i))
                (List.range tabval.length))) := by
          have h' := h
          simp only at h'
          exact (Option.some.inj h').symm
        -- Invariants of the groups and of the table.
        have hgsgood : ∀ g ∈ gs, SlotGroupGood C0 P0 g :=
          slotGroups_go_good slots claims pids [] gs hgs (by simp)
            (fun c hc => List.mem_map_of_mem hc)
            (fun i hi => List.mem_range.mpr (hpids_lt i hi))
        have htab_step : List.foldlM step [] gs = some tabval := by
          convert htab using 3
          funext g
          unfold step
          cases hv : Formulas.groupValues g.2 (natSort (List.map (fun x => x.1) g.2)) with
          | none => rfl
          | some vals =>
            cases hg2 : g.2 with
            | nil => rfl
            | cons item rest => rfl
        have hstep_good : ∀ (b : List (List ℕ × List (G₁ × List (Fr p))))
            (g : Formulas.SlotGroup (Fr p) G₁)
            (b' : List (List ℕ × List (G₁ × List (Fr p)))),
            step b g = some b' →
            (∀ t ∈ b, SetEntryGood C0 P0 t) → SlotGroupGood C0 P0 g →
            ∀ t ∈ b', SetEntryGood C0 P0 t := by
          intro b g b' hstep hbb hg
          unfold step at hstep
          cases hvals : Formulas.groupValues g.2 (natSort (List.map (fun x => x.1) g.2)) with
          | none => simp [hvals, Option.bind] at hstep
          | some vals =>
            rw [hvals] at hstep
            simp only [bind, Option.bind, pure] at hstep
            cases hg2 : g.2 with
            | nil => simp [hg2] at hstep
            | cons item rest =>
              simp only [hg2, Option.bind, pure, Option.some.injEq] at hstep
              have hsetnd : (natSort (List.map (fun x => x.1) (item :: rest))).Nodup :=
                (Midfall.Proofs.natSort_perm _).nodup_iff.mpr (by simpa [hg2] using hg.1)
              have hsetP : ∀ i ∈ natSort (List.map (fun x => x.1) (item :: rest)), i ∈ P0 := by
                intro i hi
                have hmem := (Midfall.Proofs.natSort_perm
                  (List.map (fun x => x.1) (item :: rest))).mem_iff.mp hi
                obtain ⟨t, ht, hti⟩ := List.mem_map.mp hmem
                rw [← hti]
                exact (hg.2 t (by simpa [hg2] using ht)).2
              have hcom : item.2.1 ∈ C0 := (hg.2 item (by simp [hg2])).1
              subst hstep
              exact setTableInsert_good (natSort (List.map (fun x => x.1) (item :: rest)))
                vals item.2.1 b C0 P0 hsetnd hsetP hcom hbb
        have htabgood : ∀ t ∈ tabval, SetEntryGood C0 P0 t :=
          foldlM_table_good step (fun b => ∀ t ∈ b, SetEntryGood C0 P0 t)
            (SlotGroupGood C0 P0) hstep_good gs [] tabval htab_step (by simp) hgsgood
        -- Read the final list and conclude.
        intro S hS
        rw [hsets_eq] at hS
        obtain ⟨t, ht_ord, rfl⟩ := List.mem_map.mp hS
        have ht_tab : t ∈ tabval := by
          obtain ⟨i, -, hti⟩ := List.mem_filterMap.mp ht_ord
          obtain ⟨hlt, htabi⟩ := List.getElem?_eq_some_iff.mp hti
          rw [← htabi]
          exact List.getElem_mem hlt
        have htgood := htabgood t ht_tab
        refine ⟨?_, htgood.2.2⟩
        refine nodup_filterMap (fun i : ℕ => pts[i]?) htgood.1 ?_
        intro a ha b hb x hax hbx
        obtain ⟨hla, hpa⟩ := List.getElem?_eq_some_iff.mp hax
        obtain ⟨hlb, hpb⟩ := List.getElem?_eq_some_iff.mp hbx
        apply (List.Nodup.getElem_inj_iff hpts_nd).mp
        rw [hpa, hpb]

/-- **Point sets of `setsOf` are listed without duplicates.** Used by `opening_abs` to identify
    `Formulas.interp` with the grouped interpolant `Grouped.r`. -/
theorem setsOf_points_nodup (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p))
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (h : Formulas.setsOf slots claims = some sets) :
    ∀ S ∈ sets, S.1.Nodup :=
  fun S hS => (setsOf_good slots claims sets h S hS).1

/-- **Member commitments of `setsOf` come from claims.** Used by `opening_abs` to transfer
    `ExplainedAbs` from `V.queries` to the members of `V.sets`. -/
theorem setsOf_member_comm (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p))
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (h : Formulas.setsOf slots claims = some sets) :
    ∀ S ∈ sets, ∀ m ∈ S.2, ∃ q ∈ claims, q.2.1 = m.1 := by
  intro S hS m hm
  obtain ⟨q, hq, he⟩ := List.mem_map.mp ((setsOf_good slots claims sets h S hS).2 m hm)
  exact ⟨q, hq, he⟩


/-! ## Cardinal bounds for `Formulas.setsOf` (opening guards) -/

private theorem foldl_pts_len_le (claims : List (Fr p × G₁ × Fr p)) :
    (claims.foldl (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) []).length ≤
      claims.length := by
  have h : ∀ (l : List (Fr p × G₁ × Fr p)) (acc : List (Fr p)),
      (l.foldl (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) acc).length ≤
        acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons c cs ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hc : c.1 ∈ acc
      · rw [if_pos hc]
        have := ih acc
        simp only [List.length_cons]
        omega
      · rw [if_neg hc]
        have := ih (acc ++ [c.1])
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega
  simpa using h claims []

private theorem foldl_pts_mem_claims (claims : List (Fr p × G₁ × Fr p)) :
    ∀ (l : List (Fr p × G₁ × Fr p)) (acc : List (Fr p)) (q : Fr p),
      q ∈ l.foldl (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) acc →
        q ∈ acc ∨ q ∈ l.map (fun c => c.1) := by
  intro l
  induction l with
  | nil => intro acc q hq; exact Or.inl hq
  | cons c cs ih =>
    intro acc q hq
    simp only [List.foldl_cons] at hq
    have hmemmap : c.1 ∈ (c :: cs).map (fun c => c.1) :=
      List.mem_map_of_mem List.mem_cons_self
    by_cases hc : c.1 ∈ acc
    · rw [if_pos hc] at hq
      rcases ih acc q hq with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rw [if_neg hc] at hq
      rcases ih (acc ++ [c.1]) q hq with h | h
      · rw [List.mem_append] at h
        rcases h with h | h
        · exact Or.inl h
        · rw [List.mem_singleton] at h
          subst h
          exact Or.inr hmemmap
      · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem soc_slotGroupInsert_len_le (s : Option CommitSlot)
    (item : Formulas.SlotItem (Fr p) G₁)
    (gs gs' : List (Formulas.SlotGroup (Fr p) G₁))
    (hins : Formulas.slotGroupInsert s item gs = some gs') :
    gs'.length ≤ gs.length + 1 := by
  unfold Formulas.slotGroupInsert at hins
  cases hf : gs.findIdx? (fun g => g.1 == s) with
  | none =>
    rw [hf] at hins
    simp only [Option.some.injEq] at hins
    subst hins
    simp
  | some i =>
    rw [hf] at hins
    dsimp only at hins
    cases hany : (gs.getD i (none, [])).2.any (fun t => t.1 == item.1) with
    | true =>
      rw [hany] at hins
      cases hins
    | false =>
      rw [hany] at hins
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hins
      subst hins
      simp

private theorem slotGroups_go_len_le (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ)
    (gs res : List (Formulas.SlotGroup (Fr p) G₁))
    (h : Formulas.slotGroups.go slots claims pids gs = some res) :
    res.length ≤ gs.length + claims.length := by
  induction slots generalizing claims pids gs res with
  | nil =>
    match claims, pids with
    | [], [] =>
      simp only [Formulas.slotGroups.go] at h
      rw [Option.some.injEq] at h
      subst h
      simp
    | [], _ :: _ => simp [Formulas.slotGroups.go] at h
    | _ :: _, [] => simp [Formulas.slotGroups.go] at h
    | _ :: _, _ :: _ => simp [Formulas.slotGroups.go] at h
  | cons s ss ih =>
    match claims, pids with
    | [], _ => simp [Formulas.slotGroups.go] at h
    | _ :: _, [] => simp [Formulas.slotGroups.go] at h
    | c :: cs, i :: is =>
      simp only [Formulas.slotGroups.go] at h
      cases hins : Formulas.slotGroupInsert s (i, c.2.1, c.2.2) gs with
      | none => rw [hins] at h; cases h
      | some gs' =>
        rw [hins] at h
        simp only [bind, Option.bind, pure] at h
        have hlen := ih cs is gs' res h
        have hinslen := soc_slotGroupInsert_len_le s (i, c.2.1, c.2.2) gs gs' hins
        simp only [List.length_cons]
        omega

private theorem soc_GroupGood_len {C0 : List G₁} {P0 : List ℕ} {pts : List (Fr p)}
    (g : Formulas.SlotGroup (Fr p) G₁)
    (hgood : SlotGroupGood C0 P0 g) (hP0 : P0 = List.range pts.length) :
    g.2.length ≤ pts.length := by
  have hsub : (g.2.map (·.1)).toFinset ⊆ Finset.range pts.length := by
    intro i hi
    rw [List.mem_toFinset] at hi
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
    have hadn := (hgood.2 t ht).2
    rw [hP0, List.mem_range] at hadn
    exact Finset.mem_range.mpr hadn
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hgood.1, Finset.card_range] at hcard
  simpa using hcard

private theorem soc_setTableInsert_len_le (set : List ℕ) (vals : List (Fr p)) (com : G₁)
    (tab : List (List ℕ × List (G₁ × List (Fr p)))) :
    (Formulas.setTableInsert set vals com tab).length ≤ tab.length + 1 := by
  unfold Formulas.setTableInsert
  cases hf : tab.findIdx? (fun t => t.1 == set) with
  | none => simp
  | some i => simp

private theorem soc_setTableInsert_memlen_le (set : List ℕ) (vals : List (Fr p)) (com : G₁)
    (tab : List (List ℕ × List (G₁ × List (Fr p)))) (k : ℕ)
    (h : ∀ t ∈ tab, t.2.length ≤ k) :
    ∀ t ∈ Formulas.setTableInsert set vals com tab, t.2.length ≤ k + 1 := by
  unfold Formulas.setTableInsert at *
  cases hf : tab.findIdx? (fun t => t.1 == set) with
  | none =>
    simp only [hf]
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact le_trans (h t ht) (Nat.le_succ k)
    · rw [List.mem_singleton] at ht
      subst ht
      simp
  | some i =>
    have hi : i < tab.length := (List.findIdx?_eq_some_iff_getElem.mp hf).1
    simp only [hf]
    have hget : tab.getD i ([], []) = tab[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    have hnew : (tab.getD i ([], [])).2.length ≤ k := by
      rw [hget]; exact h _ (List.getElem_mem hi)
    have hpropnew : ((tab.getD i ([], [])).2 ++ [(com, vals)]).length ≤ k + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    exact all_mem_set (fun t ht => Nat.le_succ_of_le (h t ht)) hpropnew

/-- **Cardinality facts about `Formulas.setsOf`**: the number of sets, the number of points per
    set, the number of members per set, and the membership of points in the claim list are all
    bounded by the number of claims. -/
theorem setsOf_card_bounds (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p))
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (h : Formulas.setsOf slots claims = some sets) :
    sets.length ≤ claims.length ∧
      ∀ S ∈ sets, S.1.length ≤ claims.length ∧ S.2.length ≤ claims.length ∧
        ∀ q ∈ S.1, q ∈ claims.map (fun c => c.1) := by
  let pts : List (Fr p) := claims.foldl
    (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) []
  let C0 : List G₁ := claims.map (fun c => c.2.1)
  let P0 : List ℕ := List.range pts.length
  unfold Formulas.setsOf at h
  dsimp only at h
  simp only [List.contains_iff_mem] at h
  by_cases hlen : slots.length = claims.length
  swap
  · rw [if_neg hlen] at h
    simp at h
  rw [if_pos hlen] at h
  have hpts_nd : pts.Nodup := foldl_pts_nodup claims
  have hpts_len : pts.length ≤ claims.length := foldl_pts_len_le claims
  cases hpids : List.mapM (fun c => List.findIdx? (fun q => q == c.1) pts) claims with
  | none =>
    rw [hpids] at h; simp only [bind, Option.bind, pure] at h; simp at h
  | some pids =>
    rw [hpids] at h
    simp only [bind, Option.bind, pure] at h
    obtain ⟨hpids_len, hpids_lt⟩ := mapM_findIdx?_spec pts claims pids hpids
    cases hgs : Formulas.slotGroups slots claims pids with
    | none =>
      rw [hgs] at h; simp only [bind, Option.bind, pure] at h; simp at h
    | some gs =>
      rw [hgs] at h
      simp only [bind, Option.bind, pure] at h
      simp only [List.getD_eq_getElem?_getD] at h
      let step : List (List ℕ × List (G₁ × List (Fr p))) →
          Formulas.SlotGroup (Fr p) G₁ → Option (List (List ℕ × List (G₁ × List (Fr p)))) :=
        fun tab g =>
          match Formulas.groupValues g.2 (natSort (List.map (fun x => x.1) g.2)),
              fun vals =>
                match g.2 with
                | t :: tail => some (Formulas.setTableInsert
                    (natSort (List.map (fun x => x.1) g.2)) vals t.2.1 tab)
                | [] => none with
          | none, x => none
          | some a, f => f a
      split at h
      · cases h
      · rename_i tabval htab
        have hsets_eq : sets = List.map (fun t =>
            (List.filterMap (fun i =>
              (List.foldl (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) [] claims)[i]?)
              t.1, t.2))
            (List.filterMap (fun i => tabval[i]?)
              (MultiPrepare.sortById (fun i => ((tabval.getD i ([], [])).1.length, i))
                (List.range tabval.length))) := by
          have h' := h
          simp only at h'
          exact (Option.some.inj h').symm
        have hgsgood : ∀ g ∈ gs, SlotGroupGood C0 P0 g :=
          slotGroups_go_good slots claims pids [] gs hgs (by simp)
            (fun c hc => List.mem_map_of_mem hc)
            (fun i hi => List.mem_range.mpr (hpids_lt i hi))
        have htab_step : List.foldlM step [] gs = some tabval := by
          convert htab using 3
          funext g
          unfold step
          cases hv : Formulas.groupValues g.2 (natSort (List.map (fun x => x.1) g.2)) with
          | none => rfl
          | some vals => cases g.2 <;> rfl
        have hstep_good : ∀ (b : List (List ℕ × List (G₁ × List (Fr p))))
            (g : Formulas.SlotGroup (Fr p) G₁)
            (b' : List (List ℕ × List (G₁ × List (Fr p)))),
            step b g = some b' →
            (∀ t ∈ b, SetEntryGood C0 P0 t) → SlotGroupGood C0 P0 g →
            ∀ t ∈ b', SetEntryGood C0 P0 t := by
          intro b g b' hstep hbb hg
          unfold step at hstep
          cases hvals : Formulas.groupValues g.2 (natSort (List.map (fun x => x.1) g.2)) with
          | none => simp [hvals, Option.bind] at hstep
          | some vals =>
            rw [hvals] at hstep
            simp only [bind, Option.bind, pure] at hstep
            cases hg2 : g.2 with
            | nil => simp [hg2] at hstep
            | cons item rest =>
              simp only [hg2, Option.bind, pure, Option.some.injEq] at hstep
              have hsetnd : (natSort (List.map (fun x => x.1) (item :: rest))).Nodup :=
                (Midfall.Proofs.natSort_perm _).nodup_iff.mpr (by simpa [hg2] using hg.1)
              have hsetP : ∀ i ∈ natSort (List.map (fun x => x.1) (item :: rest)), i ∈ P0 := by
                intro i hi
                have hmem := (Midfall.Proofs.natSort_perm
                  (List.map (fun x => x.1) (item :: rest))).mem_iff.mp hi
                obtain ⟨t, ht, hti⟩ := List.mem_map.mp hmem
                rw [← hti]
                exact (hg.2 t (by simpa [hg2] using ht)).2
              have hcom : item.2.1 ∈ C0 := (hg.2 item (by simp [hg2])).1
              subst hstep
              exact setTableInsert_good (natSort (List.map (fun x => x.1) (item :: rest)))
                vals item.2.1 b C0 P0 hsetnd hsetP hcom hbb
        have htabgood : ∀ t ∈ tabval, SetEntryGood C0 P0 t :=
          foldlM_table_good step (fun b => ∀ t ∈ b, SetEntryGood C0 P0 t)
            (SlotGroupGood C0 P0) hstep_good gs [] tabval htab_step (by simp) hgsgood
        have hgs_len : gs.length ≤ claims.length := by
          have := slotGroups_go_len_le slots claims pids [] gs hgs
          simpa using this
        -- helper induction for table length and member-count bounds
        have hstep_memlen : ∀ (b : List (List ℕ × List (G₁ × List (Fr p))))
            (g : Formulas.SlotGroup (Fr p) G₁) (b' : List (List ℕ × List (G₁ × List (Fr p))))
            (k : ℕ), step b g = some b' → (∀ t ∈ b, t.2.length ≤ k) →
              ∀ t ∈ b', t.2.length ≤ k + 1 := by
          intro b g b' k hstep hb
          unfold step at hstep
          cases hvals : Formulas.groupValues g.2 (natSort (List.map (fun x => x.1) g.2)) with
          | none => simp [hvals, Option.bind] at hstep
          | some vals =>
            rw [hvals] at hstep
            simp only [bind, Option.bind, pure] at hstep
            cases hg2 : g.2 with
            | nil => simp [hg2] at hstep
            | cons item rest =>
              simp only [hg2, Option.bind, pure, Option.some.injEq] at hstep
              subst hstep
              exact soc_setTableInsert_memlen_le (natSort (List.map (fun x => x.1) (item :: rest))) vals item.2.1 b k hb
        have htab_memlen_aux : ∀ (rest : List (Formulas.SlotGroup (Fr p) G₁))
            (tab : List (List ℕ × List (G₁ × List (Fr p)))) (k : ℕ),
            gs.length = k + rest.length →
            (∀ t ∈ tab, t.2.length ≤ k) →
            ∀ tab', rest.foldlM step tab = some tab' →
              ∀ t ∈ tab', t.2.length ≤ k + rest.length := by
          intro rest
          induction rest with
          | nil =>
            intro tab k hk hb tab' hfold
            simp only [List.foldlM_nil, pure, Option.some.injEq] at hfold
            subst hfold
            simpa using hb
          | cons g rest ih =>
            intro tab k hk hb tab' hfold
            rw [List.foldlM_cons] at hfold
            cases hs : step tab g with
            | none => simp [hs] at hfold
            | some tab1 =>
              simp only [hs] at hfold
              have hb1 : ∀ t ∈ tab1, t.2.length ≤ k + 1 :=
                hstep_memlen tab g tab1 k hs hb
              have hk' : gs.length = (k + 1) + rest.length := by
                simp only [List.length_cons] at hk; omega
              have h := ih tab1 (k + 1) hk' hb1 tab' hfold
              intro t ht
              have := h t ht
              simp only [List.length_cons] at this ⊢
              omega
        have htab_memlen : ∀ t ∈ tabval, t.2.length ≤ gs.length := by
          intro t ht
          have := htab_memlen_aux gs [] 0 (by simp) (by simp) tabval htab_step t ht
          simpa using this
        have hstep_len : ∀ (b : List (List ℕ × List (G₁ × List (Fr p))))
            (g : Formulas.SlotGroup (Fr p) G₁) (b' : List (List ℕ × List (G₁ × List (Fr p))))
            (k : ℕ), step b g = some b' → b.length ≤ k → b'.length ≤ k + 1 := by
          intro b g b' k hstep hb
          unfold step at hstep
          cases hvals : Formulas.groupValues g.2 (natSort (List.map (fun x => x.1) g.2)) with
          | none => simp [hvals, Option.bind] at hstep
          | some vals =>
            rw [hvals] at hstep
            simp only [bind, Option.bind, pure] at hstep
            cases hg2 : g.2 with
            | nil => simp [hg2] at hstep
            | cons item rest =>
              simp only [hg2, Option.bind, pure, Option.some.injEq] at hstep
              subst hstep
              have := soc_setTableInsert_len_le (natSort (List.map (fun x => x.1) (item :: rest))) vals item.2.1 b
              omega
        have htab_len_aux : ∀ (rest : List (Formulas.SlotGroup (Fr p) G₁))
            (tab : List (List ℕ × List (G₁ × List (Fr p)))) (k : ℕ),
            gs.length = k + rest.length → tab.length ≤ k →
            ∀ tab', rest.foldlM step tab = some tab' → tab'.length ≤ k + rest.length := by
          intro rest
          induction rest with
          | nil =>
            intro tab k hk hb tab' hfold
            simp only [List.foldlM_nil, pure, Option.some.injEq] at hfold
            subst hfold
            simpa using hb
          | cons g rest ih =>
            intro tab k hk hb tab' hfold
            rw [List.foldlM_cons] at hfold
            cases hs : step tab g with
            | none => simp [hs] at hfold
            | some tab1 =>
              simp only [hs] at hfold
              have hb1 : tab1.length ≤ k + 1 := hstep_len tab g tab1 k hs hb
              have hk' : gs.length = (k + 1) + rest.length := by
                simp only [List.length_cons] at hk; omega
              have h := ih tab1 (k + 1) hk' hb1 tab' hfold
              simp only [List.length_cons] at h ⊢
              omega
        have htab_len : tabval.length ≤ gs.length := by
          have := htab_len_aux gs [] 0 (by simp) (by simp) tabval htab_step
          simpa using this
        -- final bounds for each S
        constructor
        · rw [hsets_eq]
          have hfilter := List.length_filterMap_le
            (fun i => tabval[i]?) (MultiPrepare.sortById
              (fun i => ((tabval.getD i ([], [])).1.length, i)) (List.range tabval.length))
          have hmap : (List.map (fun t =>
              (List.filterMap (fun i =>
                (List.foldl (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) [] claims)[i]?)
                t.1, t.2))
              (List.filterMap (fun i => tabval[i]?)
                (MultiPrepare.sortById (fun i => ((tabval.getD i ([], [])).1.length, i))
                  (List.range tabval.length)))).length =
              (List.filterMap (fun i => tabval[i]?)
                (MultiPrepare.sortById (fun i => ((tabval.getD i ([], [])).1.length, i))
                  (List.range tabval.length))).length := by simp
          rw [hmap]
          have hordlen : (MultiPrepare.sortById
              (fun i => ((tabval.getD i ([], [])).1.length, i))
              (List.range tabval.length)).length = tabval.length := by
            rw [(Midfall.Proofs.sortById_perm _ _).length_eq, List.length_range]
          exact le_trans hfilter (le_trans (le_of_eq hordlen) (le_trans htab_len hgs_len))
        · intro S hS
          rw [hsets_eq] at hS
          obtain ⟨t, ht_ord, rfl⟩ := List.mem_map.mp hS
          have ht_tab : t ∈ tabval := by
            obtain ⟨i, -, hti⟩ := List.mem_filterMap.mp ht_ord
            obtain ⟨hlt, htabi⟩ := List.getElem?_eq_some_iff.mp hti
            rw [← htabi]
            exact List.getElem_mem hlt
          have htgood := htabgood t ht_tab
          have ht1 : t.1.length ≤ claims.length := by
            have hsub : t.1.toFinset ⊆ Finset.range pts.length := by
              intro i hi
              rw [List.mem_toFinset] at hi
              exact Finset.mem_range.mpr (List.mem_range.mp (htgood.2.1 i hi))
            have hcard := Finset.card_le_card hsub
            rw [List.toFinset_card_of_nodup htgood.1, Finset.card_range] at hcard
            exact le_trans hcard hpts_len
          have ht2 : t.2.length ≤ claims.length :=
            le_trans (htab_memlen t ht_tab) hgs_len
          refine ⟨?_, ?_, ?_⟩
          · exact le_trans (List.length_filterMap_le _ t.1) ht1
          · exact ht2
          · intro q hq
            obtain ⟨i, hi, hqi⟩ := List.mem_filterMap.mp hq
            obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hqi
            have hqpt : q ∈ pts := by
              rw [← hget]
              exact List.getElem_mem hlt
            rcases foldl_pts_mem_claims claims claims [] q hqpt with h | h
            · simp at h
            · exact h

/-! ## Small helpers of the abstract weights and MSMs (not imported from `OpeningWalk`) -/

/-- The batching weights of `Abs.AcceptsZS` are `weight` on `List.range`. Used by `opening_abs`. -/
private theorem abs_weights_eq (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (c : Fr p) (n : ℕ) :
    weights E F c n = (List.range n).map (Opening.weight F E.field c) := by
  have hpow : powers c n = (List.range n).map fun i => c ^ i := by
    rw [powers, powers_go_eq]
    simp
  unfold weights weight truncatedPowers
  cases F.truncatedChallenges <;> simp [hpow, Function.comp_def]

/-- `weights` of `n + 1` split off the last weight. Used by `opening_abs`. -/
private theorem abs_weights_succ (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (c : Fr p) (n : ℕ) :
    weights E F c (n + 1) =
      (List.range n).map (Opening.weight F E.field c) ++ [Opening.weight F E.field c n] := by
  rw [abs_weights_eq, List.range_succ, List.map_append]
  simp

/-- A sum over `List.range` is a finset sum. Used by `interp_eq_of_list`. -/
private theorem abs_list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, abs_list_sum_range f n,
        Finset.sum_range_succ]
      simp

/-- A fold of `a + e.1 * e.2` over a list is the sum. Used by `v_eq_ofAbs`. -/
private theorem abs_foldl_dot (a : Fr p) : ∀ l : List (Fr p × Fr p),
    l.foldl (fun acc e => acc + e.1 * e.2) a = a + (l.map fun e => e.1 * e.2).sum
  | [] => by simp
  | e :: l => by
      rw [List.foldl_cons, abs_foldl_dot _ l, List.map_cons, List.sum_cons]
      ring

/-- The MSM of two lists followed by a scalar and a point is their product with the last term.
    Used by `finalCom_eq_ofAbs`. -/
private theorem abs_msm_append_single {ws : List (Fr p)} {gs : List G₁}
    (h : ws.length = gs.length) (w : Fr p) (g : G₁) :
    msm (ws ++ [w]) (gs ++ [g]) = msm ws gs * gsmul w g := by
  unfold msm
  rw [List.zip_append h, List.map_append, List.prod_append]
  simp

/-! ## The interpolant of the abstract formula is the grouped interpolant -/

/-- **The interpolation formula of `Formulas.interp` is the grouped interpolant** when the set's
    point list has no duplicate: both interpolate the same values on the same set of nodes (the
    list indices and the points themselves). Used by `interp_ofAbs`. -/
theorem interp_eq_of_list (pts : List (Fr p))
    (members : List (G₁ × List (Fr p))) (hnd : pts.Nodup)
    (ws : List (Fr p)) (w1 : ℕ → Fr p)
    (hws : ∀ k < members.length, ws.getD k 0 = w1 k) :
    Formulas.interp ws (pts, members) =
      Lagrange.interpolate pts.toFinset id
        (fun z => ∑ j : Fin members.length, w1 j *
          (members[j.1]'j.2).2.getD (pts.idxOf z) 0) := by
  unfold Formulas.interp
  let rVal : ℕ → Fr p := fun j =>
    ((List.range members.length).map fun k =>
      ws.getD k 0 * (match members[k]? with | some m => m.2.getD j 0 | none => 0)).sum
  let f : (Fr p)[X] := Lagrange.interpolate pts.toFinset id
    (fun z => ∑ j : Fin members.length, w1 j *
      (members[j.1]'j.2).2.getD (pts.idxOf z) 0)
  have hvs : Set.InjOn (fun j : ℕ => pts.getD j 0) (Finset.range pts.length : Set ℕ) := by
    intro j hj k hk e
    simp only [Finset.coe_range, Set.mem_Iio] at hj hk
    have e' : pts[j]'hj = pts[k]'hk := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem hk] using e
    exact (List.Nodup.getElem_inj_iff hnd).mp e'
  have hdeg : f.degree < (Finset.range pts.length).card := by
    rw [Finset.card_range]
    have hcard : pts.toFinset.card = pts.length := List.toFinset_card_of_nodup hnd
    have := Lagrange.degree_interpolate_lt (s := pts.toFinset) (v := id)
      (r := fun z => ∑ j : Fin members.length, w1 j *
        (members[j.1]'j.2).2.getD (pts.idxOf z) 0) (Set.injOn_id _)
    simpa [f, hcard] using this
  have heval : ∀ j ∈ Finset.range pts.length, f.eval (pts.getD j 0) = rVal j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hgetD : pts.getD j 0 = pts[j]'hj := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have hmem : pts[j]'hj ∈ pts.toFinset := List.mem_toFinset.mpr (List.getElem_mem hj)
    rw [hgetD]
    have hfval : f.eval (pts[j]'hj) =
        ∑ k : Fin members.length, w1 k *
          (members[k.1]'k.2).2.getD (pts.idxOf (pts[j]'hj)) 0 :=
      Lagrange.eval_interpolate_at_node (s := pts.toFinset) (v := id)
        (r := fun z => ∑ k : Fin members.length, w1 k *
          (members[k.1]'k.2).2.getD (pts.idxOf z) 0) (Set.injOn_id _) hmem
    rw [hfval]
    rw [show pts.idxOf (pts[j]'hj) = j from List.Nodup.idxOf_getElem hnd j hj]
    unfold rVal
    rw [abs_list_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.1 < members.length := k.2
    have hm : members[k.1]? = some (members[k.1]'k.2) := List.getElem?_eq_getElem k.2
    rw [hm, hws k.1 hk]
  have heq := Lagrange.eq_interpolate_of_eval_eq (s := Finset.range pts.length)
    (v := fun j : ℕ => pts.getD j 0) rVal hvs hdeg heval
  -- `heq : f = Lagrange.interpolate (range pts.length) (pts.getD · 0) rVal`; both sides are the
  -- two interpolants after unfolding `f` and `Formulas.interp`.
  exact heq.symm

/-- **The interpolant of a set of `V.sets` is `Grouped.r` of `ofAbs`** (for a set with distinct
    points). Used by `fEval_eq_ofAbs`. -/
theorem interp_ofAbs (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (ch : Challenges (Fr p))
    (V : Abs.Values (Fr p) G₁) (polyOf : G₁ → (Fr p)[X])
    (i : Fin V.sets.length) (hnd : (absSet V i).1.Nodup) :
    Formulas.interp (Abstract.weights E F ch.x1 (absSet V i).2.length) (absSet V i) =
      (Grouped.ofAbs V polyOf).r (weight F E.field ch.x1) i := by
  refine interp_eq_of_list (absSet V i).1 (absSet V i).2 hnd
    (Abstract.weights E F ch.x1 (absSet V i).2.length) (weight F E.field ch.x1) ?_
  intro k hk
  rw [abs_weights_eq E F ch.x1 (absSet V i).2.length]
  have hk' : k < ((List.range (absSet V i).2.length).map
      (weight F E.field ch.x1)).length := by
    simpa using hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', List.getElem_map]
  simp

/-! ## Commitment equations for the batches -/

/-- **`msm` over a list of commitments is the commitment of the polynomial sum**: if each element
    `f x` of a list is `commit τ (poly x)` and the weights are `w 0, w 1, …`, the batch equals
    the commitment of `Σ_j w_j · poly(x_j)`. Used by `opening_abs` for `V.finalCom`. -/
theorem msm_eq_commit_list {α : Type} (τ : Fr p) (w : ℕ → Fr p)
    (l : List α) (f : α → G₁) (poly : Fin l.length → (Fr p)[X])
    (h : ∀ j : Fin l.length, f l[j] = commit (P := P) τ (poly j)) :
    Abstract.msm ((List.range l.length).map w) (l.map f) =
      commit (P := P) τ (∑ j : Fin l.length, C (w j) * poly j) := by
  induction l generalizing f w with
  | nil =>
    simp [Abstract.msm, commit, gsmul_zero]
  | cons a as ih =>
    -- The head weight and the shifted polynomial list of the tail.
    let w' : ℕ → Fr p := fun i => w (i + 1)
    let poly' : Fin as.length → (Fr p)[X] := fun j => poly j.succ
    have htail : ∀ j : Fin as.length, f as[j] = commit (P := P) τ (poly' j) := by
      intro j
      exact h j.succ
    have hrec := ih (f := f) (w := w') (poly := poly') htail
    have hrange : (List.range (as.length + 1)).map w =
        w 0 :: (List.range as.length).map w' := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    have hmsm : Abstract.msm (w 0 :: (List.range as.length).map w')
        (f a :: as.map f) =
        gsmul (w 0) (f a) *
          Abstract.msm ((List.range as.length).map w') (as.map f) := by
      simp [Abstract.msm, List.zip_cons_cons, List.prod_cons]
    change msm (List.map w (List.range (as.length + 1))) (List.map f (a :: as)) =
      commit (P := P) τ (∑ j : Fin (a :: as).length, C (w j) * poly j)
    rw [hrange, List.map_cons, hmsm, hrec]
    have hhead : f a = commit (P := P) τ (poly ⟨0, Nat.succ_pos as.length⟩) := by
      simpa using h ⟨0, Nat.succ_pos as.length⟩
    rw [hhead, ← commit_C_mul τ (w 0) (poly ⟨0, Nat.succ_pos as.length⟩)]
    rw [← commit_add]
    congr 1
    have hsum : (∑ j : Fin (a :: as).length, C (w j) * poly j) =
        C (w 0) * poly ⟨0, Nat.succ_pos as.length⟩ +
          ∑ j : Fin as.length, C (w' j) * poly' j := by
      change (∑ j : Fin (as.length + 1), C (w j) * poly j) = _
      rw [Fin.sum_univ_succ]
      simp [w', poly']
    rw [hsum]

/-- **The batch of a set's members is `commit τ` of its `q_i`**: the members of `absSet V i`
    with their `x1` weights sum to `q` of `Grouped.ofAbs`. Used by `opening_abs`. -/
theorem msm_members_eq_q (τ : Fr p) (w1 : ℕ → Fr p)
    (V : Abs.Values (Fr p) G₁) (polyOf : G₁ → (Fr p)[X])
    (hMemEq : ∀ S ∈ V.sets, ∀ m ∈ S.2, m.1 = commit (P := P) τ (polyOf m.1))
    (i : Fin V.sets.length) :
    Abstract.msm ((List.range (absSet V i).2.length).map w1)
      ((absSet V i).2.map (·.1)) =
    commit (P := P) τ ((Grouped.ofAbs V polyOf).q w1 i) := by
  have hmem : absSet V i ∈ V.sets := List.getElem_mem i.2
  have h := msm_eq_commit_list (P := P) τ w1 (absSet V i).2 (fun m => m.1)
    (fun j => polyOf ((absSet V i).2[j.1]'j.2).1) ?_
  · -- Compare the polynomial sum with `q`.
    rw [h]
    congr 1
  · intro j
    exact hMemEq (absSet V i) hmem ((absSet V i).2[j.1]'j.2) (List.getElem_mem j.2)


/-! ## Equality of the abstract opening rows with the grouped formulas -/

/-- **The `fEval` row of `Abs.AcceptsZS` is the grouped `fEval`** of `Grouped.ofAbs`: the
    interpolation formula of `Formulas.interp` is `Grouped.r` on a set with distinct points, and
    the vanishing polynomial is the product over the set's points. Used by `opening_abs`. -/
private theorem fEval_eq_ofAbs (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (ch : Challenges (Fr p)) (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁)
    (polyOf : G₁ → (Fr p)[X]) (x3raw : Fr p)
    (hFEv : V.fEval = ((List.range V.sets.length).map fun i =>
      let S := V.sets.getD i ([], [])
      ch.x2 ^ i * (pr.qEvals.getD i 0 -
          (Formulas.interp (Abstract.weights E F ch.x1 S.2.length) S).eval ch.x3) /
        ((S.1.map fun s => ch.x3 - s).prod)).sum)
    (hndAll : ∀ S ∈ V.sets, S.1.Nodup)
    (hx3 : ch.x3 = x3Of F E.field x3raw) :
    (Grouped.ofAbs V polyOf).fEval (weight F E.field ch.x1) ch.x2
        (x3Of F E.field x3raw) (fun i => pr.qEvals.getD i.1 0) = V.fEval := by
  rw [hFEv, ← hx3]
  unfold Grouped.fEval
  rw [abs_list_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hget : V.sets.getD i.1 ([], []) = absSet V i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]; rfl
  have hnd := hndAll (absSet V i) (List.getElem_mem i.2)
  have hinterp := interp_ofAbs E F ch V polyOf i hnd
  have hden : (Grouped.vanish ((Grouped.ofAbs V polyOf).pts i)).eval ch.x3 =
      ((absSet V i).1.map fun s => ch.x3 - s).prod := by
    rw [Grouped.ofAbs_pts, Grouped.eval_vanish]
    exact List.prod_toFinset (fun s => ch.x3 - s) hnd
  rw [hget]
  dsimp only
  rw [hinterp, hden]

/-- **The `v` row of `Abs.AcceptsZS` is the grouped `v`** of `Grouped.ofAbs`, when
    `pr.qEvals` has one entry per set (`hqlen`, otherwise the zip in the abstract formula
    truncates before the weight of `fEval`). Used by `opening_abs`. -/
private theorem v_eq_ofAbs (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (ch : Challenges (Fr p)) (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁)
    (polyOf : G₁ → (Fr p)[X]) (x3raw : Fr p)
    (hVv : V.v = ((Abstract.weights E F ch.x4 (V.sets.length + 1)).zip
      (pr.qEvals ++ [V.fEval])).foldl (fun a e => a + e.1 * e.2) 0)
    (hFEq : (Grouped.ofAbs V polyOf).fEval (weight F E.field ch.x1) ch.x2
        (x3Of F E.field x3raw) (fun i => pr.qEvals.getD i.1 0) = V.fEval)
    (hqlen : pr.qEvals.length = V.sets.length) :
    V.v = (Grouped.ofAbs V polyOf).v (weight F E.field ch.x1) (weight F E.field ch.x4)
      ch.x2 (x3Of F E.field x3raw) (fun i => pr.qEvals.getD i.1 0) := by
  rw [hVv]
  rw [abs_weights_succ E F ch.x4 (V.sets.length)]
  have hzip : ((List.range V.sets.length).map (weight F E.field ch.x4) ++
        [weight F E.field ch.x4 V.sets.length]).zip (pr.qEvals ++ [V.fEval]) =
      ((List.range V.sets.length).map (weight F E.field ch.x4)).zip pr.qEvals ++
        [(weight F E.field ch.x4 V.sets.length, V.fEval)] := by
    rw [List.zip_append]
    · rfl
    · rw [List.length_map, List.length_range, hqlen]
  rw [hzip, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
  have hdot : ∀ (l : List (Fr p × Fr p)) (a : Fr p),
      l.foldl (fun acc e => acc + e.1 * e.2) a = a + (l.map fun e => e.1 * e.2).sum :=
    fun l a => abs_foldl_dot a l
  rw [hdot, zero_add]
  have hfirst : ((((List.range V.sets.length).map (weight F E.field ch.x4)).zip
      pr.qEvals).map (fun e => e.1 * e.2)).sum =
      ∑ i : Fin V.sets.length, weight F E.field ch.x4 i * pr.qEvals.getD i.1 0 := by
    have hl : (((List.range V.sets.length).map (weight F E.field ch.x4)).zip
        pr.qEvals).map (fun e => e.1 * e.2) =
        (List.range V.sets.length).map (fun i =>
          weight F E.field ch.x4 i * pr.qEvals.getD i 0) := by
      refine List.ext_getElem ?_ fun i h1 h2 => ?_
      · simp [List.length_zip, hqlen]
      · have hi1 : i < V.sets.length := by
          simp at h1
          omega
        have hi2 : i < pr.qEvals.length := by omega
        have hval : (((List.range V.sets.length).map (weight F E.field ch.x4)).zip
            pr.qEvals)[i]'(by
              rw [List.length_zip, List.length_map, List.length_range]
              omega) =
            (weight F E.field ch.x4 i, pr.qEvals[i]'hi2) := by
          have hlen1 : i < ((List.range V.sets.length).map
              (weight F E.field ch.x4)).length := by
            rw [List.length_map, List.length_range]; exact hi1
          simp [List.getElem_zip, hlen1, hi2, List.getElem_range]
        simp [List.getElem_map, hval, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi2]
    rw [hl, abs_list_sum_range, ← Fin.sum_univ_eq_sum_range]
  rw [hfirst, ← hFEq]
  unfold Grouped.v
  -- The remaining sum and the final term are definitionally the grouped `v`.
  rfl

/-- **The `finalCom` row of `Abs.AcceptsZS` is the commitment of `Grouped.fin`** of
    `Grouped.ofAbs`, from the explanation of the claim commitments and of `pr.fCom`. Used by
    `opening_abs`. -/
private theorem finalCom_eq_ofAbs (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (ch : Challenges (Fr p)) (τ : Fr p) (pr : Abs.Proof (Fr p) G₁)
    (V : Abs.Values (Fr p) G₁) (polyOf : G₁ → (Fr p)[X]) (fp : (Fr p)[X])
    (hFin : V.finalCom =
      msm (Abstract.weights E F ch.x4 (V.sets.length + 1))
        ((V.sets.map fun S =>
          msm (Abstract.weights E F ch.x1 S.2.length) (S.2.map (·.1))) ++ [pr.fCom]))
    (hf : pr.fCom = commit (P := P) τ fp)
    (hMemEq : ∀ S ∈ V.sets, ∀ m ∈ S.2, m.1 = commit (P := P) τ (polyOf m.1)) :
    V.finalCom = commit (P := P) τ ((Grouped.ofAbs V polyOf).fin
      (weight F E.field ch.x1) (weight F E.field ch.x4) fp) := by
  rw [hFin]
  let Γ := Grouped.ofAbs V polyOf
  let w1 := weight F E.field ch.x1
  let w4 := weight F E.field ch.x4
  let inner : List G₁ := V.sets.map fun S =>
    msm (Abstract.weights E F ch.x1 S.2.length) (S.2.map (·.1))
  -- Each inner batch is the commitment of the grouped `q` of its set.
  have hinner : ∀ j : Fin V.sets.length,
      msm (Abstract.weights E F ch.x1 V.sets[j.1].2.length)
          (V.sets[j.1].2.map (·.1)) = commit (P := P) τ (Γ.q w1 j) := by
    intro j
    have habs : absSet V j = V.sets[j.1] := rfl
    rw [← habs]
    rw [abs_weights_eq]
    exact msm_members_eq_q (P := P) τ w1 V polyOf hMemEq j
  have hmsm := msm_eq_commit_list (P := P) τ w4 V.sets
    (fun S => msm (Abstract.weights E F ch.x1 S.2.length) (S.2.map (·.1)))
    (fun j => Γ.q w1 j) hinner
  rw [abs_weights_succ E F ch.x4 (V.sets.length)]
  rw [abs_msm_append_single (by simp [inner, List.length_map])]
  change msm ((List.range V.sets.length).map w4) inner * gsmul (w4 V.sets.length) pr.fCom =
    commit (P := P) τ (Γ.fin w1 w4 fp)
  rw [show inner = V.sets.map (fun S =>
      msm (Abstract.weights E F ch.x1 S.2.length) (S.2.map (·.1))) from rfl]
  rw [hmsm, hf, ← commit_C_mul τ (w4 V.sets.length) fp, ← commit_add]
  congr 1


/-! ## The opening on the abstract verifier's point sets -/

/-- The inverse of a multiple of the generator is the multiple by the negated scalar. Used to
    read the pairing equation as a commitment of `Γ.fin + x3·wp − v`. -/
private theorem inv_gsmul_eq (a : Fr p) (Q : G₁) : (gsmul a Q)⁻¹ = gsmul (-a) Q := by
  rw [eq_comm, eq_inv_iff_mul_eq_one, ← gsmul_add, neg_add_cancel, gsmul_zero]

/-- **The residual root equation of an accepted abstract opening.**  This is the pairing part of
    `opening_abs`, exposed separately for the chained-protocol `pairing` law. -/
theorem opening_abs_residual_eval (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (ch : Challenges (Fr p))
    (inst : Array (Fr p)) (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁)
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (x3raw : Fr p) (hx3 : ch.x3 = x3Of F E.field x3raw)
    (N : ℕ) (polyOf : G₁ → (Fr p)[X])
    (hExp : ExplainedAbs (P := P) τ N V.queries polyOf)
    (fp wp : (Fr p)[X])
    (hf : pr.fCom = commit (P := P) τ fp)
    (hpi : pr.pi = commit (P := P) τ wp)
    (hqlen : pr.qEvals.length = V.sets.length) :
    let Γ := Grouped.ofAbs V polyOf
    let w1 := weight F E.field ch.x1
    let w4 := weight F E.field ch.x4
    let x3 := x3Of F E.field x3raw
    let u : Fin Γ.m → Fr p := fun i => pr.qEvals.getD i.1 0
    (Γ.residual w1 w4 ch.x2 x3 u fp wp).eval τ = 0 := by
  classical
  let Γ := Grouped.ofAbs V polyOf
  let w1 := weight F E.field ch.x1
  let w4 := weight F E.field ch.x4
  let x3 := x3Of F E.field x3raw
  let u : Fin Γ.m → Fr p := fun i => pr.qEvals.getD i.1 0
  have hndAll : ∀ S ∈ V.sets, S.1.Nodup :=
    setsOf_points_nodup _ _ _ hA.grouped
  have hMemEq : ∀ S ∈ V.sets, ∀ m ∈ S.2, m.1 = commit (P := P) τ (polyOf m.1) := by
    intro S hS m hm
    obtain ⟨q, hq, hqeq⟩ := setsOf_member_comm _ _ _ hA.grouped S hS m hm
    rw [← hqeq]
    exact hExp.eq q hq
  have hFEq : Γ.fEval w1 ch.x2 x3 u = V.fEval :=
    fEval_eq_ofAbs E F ch pr V polyOf x3raw hA.fEval hndAll hx3
  have hVEq : V.v = Γ.v w1 w4 ch.x2 x3 u :=
    v_eq_ofAbs E F ch pr V polyOf x3raw hA.v hFEq hqlen
  have hFin : V.finalCom = commit (P := P) τ (Γ.fin w1 w4 fp) :=
    finalCom_eq_ofAbs E F ch τ pr V polyOf fp hA.finalCom hf hMemEq
  have hpair := hA.pairing
  rw [hFin, hVEq, hpi, hx3] at hpair
  have hpp : gsmul τ (commit (P := P) τ wp) =
      commit (P := P) τ (Γ.fin w1 w4 fp) *
        gsmul x3 (commit (P := P) τ wp) *
        (gsmul (Γ.v w1 w4 ch.x2 x3 u) P.g₁)⁻¹ := by
    simpa [u, Γ, w1, w4] using hpair
  have hcom : commit (P := P) τ (C τ * wp) =
      commit (P := P) τ
        (Γ.fin w1 w4 fp + C x3 * wp - C (Γ.v w1 w4 ch.x2 x3 u)) := by
    have hleft : gsmul τ (commit (P := P) τ wp) =
        commit (P := P) τ (C τ * wp) := by
      rw [commit_C_mul]
    have hright1 : gsmul x3 (commit (P := P) τ wp) =
        commit (P := P) τ (C x3 * wp) := by
      rw [commit_C_mul]
    have hright2 : (gsmul (Γ.v w1 w4 ch.x2 x3 u) P.g₁)⁻¹ =
        commit (P := P) τ (C (-(Γ.v w1 w4 ch.x2 x3 u))) := by
      rw [inv_gsmul_eq]
      rw [commit]
      simp
    rw [← hleft, hpp, hright1, hright2, ← commit_add, ← commit_add]
    congr 1
    rw [map_neg]
    ring
  have hscalar : τ * wp.eval τ =
      (Γ.fin w1 w4 fp).eval τ + x3 * (wp.eval τ) -
        Γ.v w1 w4 ch.x2 x3 u := by
    have hroot := (commit_eq_iff (P := P) τ _ _).1 hcom
    simpa [eval_mul, eval_C, eval_add, eval_sub] using hroot
  simp only [Grouped.residual, eval_sub, eval_mul, eval_X, eval_C]
  rw [sub_mul, hscalar]
  ring

/-- **The deterministic opening soundness on the abstract verifier's point sets.**

    * In words: let `V` satisfy the opening rows of `Abs.AcceptsZS` (the claims, the grouped sets,
      `x3` fresh, `fEval`, `finalCom`, `v`, and the pairing equation), let `x3raw` be a raw
      challenge with `ch.x3 = x3Of F E.field x3raw`, let every commitment value occurring in
      `V.queries` be explained by a polynomial of degree `< N` (`ExplainedAbs`), and let `fp`,
      `wp` explain `pr.fCom` and `pr.pi`, with `pr.qEvals` one entry per set. Then, for the
      grouped statement `Γ = Grouped.ofAbs V polyOf`, either every claim of `Γ` is true, or
      `ch.x1`, `ch.x2`, `x3raw` or `ch.x4` lies in its bad set (`bad1` … `bad4`, with
      `fc := E.field` and `u i = pr.qEvals.getD i 0`), or the residual
      `Γ.residual w1 w4 ch.x2 x3 u fp wp` is non-zero and vanishes at `τ`.
    * Hypotheses: `hA`, the opening rows (and `grouped`) of `Abs.AcceptsZS`; `hExp`, the
      algebraic model of the claims; `hf`, `hpi`, the explanations of `f_com` and `pi`; `hqlen`,
      the length of `pr.qEvals` (`Abs.AcceptsZS` does not state it, and without it the zip in its
      `v` row truncates before the weight of `V.fEval`).
    * Does not say: the bad-set counts (`Opening/Rounds`); the degree of the residual; that the
      explaining polynomials or the explanations exist (they come from `Reps` and T1).
    * Proof: identify `Formulas.interp` with `Grouped.r` (`interp_eq_of_list`), the `fEval` and
      `v` rows with `Grouped.fEval` and `Grouped.v`, and `V.finalCom` with the commitment of
      `Grouped.fin` (`msm_eq_commit_list`, `finalCom_eq_ofAbs`). The pairing equation and the
      explanations of `pi` and `f_com` give `residual.eval τ = 0` (`commit_eq_iff`); `x3Fresh`
      gives `x3Of … ∉ Γ.allPts`; then `opening_core` reads the rounds backwards. -/
theorem opening_abs (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (ch : Challenges (Fr p))
    (inst : Array (Fr p)) (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁)
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (x3raw : Fr p) (hx3 : ch.x3 = x3Of F E.field x3raw)
    (N : ℕ) (polyOf : G₁ → (Fr p)[X])
    (hExp : ExplainedAbs (P := P) τ N V.queries polyOf)
    (fp wp : (Fr p)[X])
    (hf : pr.fCom = commit (P := P) τ fp)
    (hpi : pr.pi = commit (P := P) τ wp)
    (hqlen : pr.qEvals.length = V.sets.length) :
    let Γ := Grouped.ofAbs V polyOf
    let w1 := weight F E.field ch.x1
    let w4 := weight F E.field ch.x4
    let x3 := x3Of F E.field x3raw
    let u : Fin Γ.m → Fr p := fun i => pr.qEvals.getD i.1 0
    Γ.ClaimsTrue ∨
      ch.x1 ∈ Γ.bad1 F E.field ∨
      ch.x2 ∈ Γ.bad2 (weight F E.field ch.x1) ∨
      x3raw ∈ Γ.bad3 F E.field (weight F E.field ch.x1) ch.x2 fp ∨
      ch.x4 ∈ Γ.bad4 F E.field (weight F E.field ch.x1) ch.x2 x3 u fp ∨
      (Γ.residual w1 w4 ch.x2 x3 u fp wp ≠ 0 ∧
        (Γ.residual w1 w4 ch.x2 x3 u fp wp).eval τ = 0) := by
  classical
  let Γ := Grouped.ofAbs V polyOf
  let w1 := weight F E.field ch.x1
  let w4 := weight F E.field ch.x4
  let x3 := x3Of F E.field x3raw
  let u : Fin Γ.m → Fr p := fun i => pr.qEvals.getD i.1 0
  -- The point sets of `V` have distinct points and their member commitments are claims.
  have hndAll : ∀ S ∈ V.sets, S.1.Nodup :=
    setsOf_points_nodup _ _ _ hA.grouped
  have hMemEq : ∀ S ∈ V.sets, ∀ m ∈ S.2, m.1 = commit (P := P) τ (polyOf m.1) := by
    intro S hS m hm
    obtain ⟨q, hq, hqeq⟩ := setsOf_member_comm _ _ _ hA.grouped S hS m hm
    rw [← hqeq]
    exact hExp.eq q hq
  -- The rows of `Abs.AcceptsZS` are the grouped formulas.
  have hFEq : Γ.fEval w1 ch.x2 x3 u = V.fEval :=
    fEval_eq_ofAbs E F ch pr V polyOf x3raw hA.fEval hndAll hx3
  have hVEq : V.v = Γ.v w1 w4 ch.x2 x3 u :=
    v_eq_ofAbs E F ch pr V polyOf x3raw hA.v hFEq hqlen
  have hFin : V.finalCom = commit (P := P) τ (Γ.fin w1 w4 fp) :=
    finalCom_eq_ofAbs E F ch τ pr V polyOf fp hA.finalCom hf hMemEq
  -- `x3` is not a point of the grouping.
  have hT : x3 ∉ Γ.allPts := by
    intro hx
    rw [Grouped.allPts, Finset.mem_biUnion] at hx
    obtain ⟨i, -, hi⟩ := hx
    have hm : absSet V i ∈ V.sets := List.getElem_mem i.2
    have hi' : x3 ∈ (absSet V i).1 := by
      simpa [Γ, Grouped.ofAbs_pts] using hi
    exact (hA.x3Fresh (absSet V i) hm x3 hi') hx3
  -- The pairing equation with the explanations gives `residual.eval τ = 0`.
  have hτ : (Γ.residual w1 w4 ch.x2 x3 u fp wp).eval τ = 0 := by
    have hpair := hA.pairing
    rw [hFin, hVEq, hpi, hx3] at hpair
    have hpp : gsmul τ (commit (P := P) τ wp) =
        commit (P := P) τ (Γ.fin w1 w4 fp) *
          gsmul x3 (commit (P := P) τ wp) *
          (gsmul (Γ.v w1 w4 ch.x2 x3 u) P.g₁)⁻¹ := by
      simpa [u, Γ, w1, w4] using hpair
    have hcom : commit (P := P) τ (C τ * wp) =
        commit (P := P) τ
          (Γ.fin w1 w4 fp + C x3 * wp - C (Γ.v w1 w4 ch.x2 x3 u)) := by
      have hleft : gsmul τ (commit (P := P) τ wp) =
          commit (P := P) τ (C τ * wp) := by
        rw [commit_C_mul]
      have hright1 : gsmul x3 (commit (P := P) τ wp) =
          commit (P := P) τ (C x3 * wp) := by
        rw [commit_C_mul]
      have hright2 : (gsmul (Γ.v w1 w4 ch.x2 x3 u) P.g₁)⁻¹ =
          commit (P := P) τ (C (-(Γ.v w1 w4 ch.x2 x3 u))) := by
        rw [inv_gsmul_eq]
        rw [commit]
        simp
      rw [← hleft, hpp, hright1, hright2, ← commit_add, ← commit_add]
      congr 1
      rw [map_neg]
      ring
    have hscalar : τ * wp.eval τ =
        (Γ.fin w1 w4 fp).eval τ + x3 * (wp.eval τ) -
          Γ.v w1 w4 ch.x2 x3 u := by
      have hroot := (commit_eq_iff (P := P) τ _ _).1 hcom
      simpa [eval_mul, eval_C, eval_add, eval_sub] using hroot
    simp only [Grouped.residual, eval_sub, eval_mul, eval_X, eval_C]
    rw [sub_mul, hscalar]
    ring
  -- Read the four challenge rounds backwards.
  rcases opening_core Γ F E.field τ ch.x1 ch.x2 x3raw ch.x4 u fp wp hT hτ with
    hcl | h1 | h2 | h3 | h4 | hres
  · exact Or.inl hcl
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hres, hτ⟩))))

end Midfall.Security.Opening
