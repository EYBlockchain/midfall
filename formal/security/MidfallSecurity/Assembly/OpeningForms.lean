import MidfallSecurity.Assembly.AbsSound
import MidfallSecurity.Assembly.Explained
import MidfallSecurity.Abstract.RowNamed
import MidfallSecurity.Piop.Vanishing.Quotient

/-!
# Assembly.OpeningForms: from true opening claims to the evaluation data of a proof

This module proves the opening adapter: if every claim of the opening grouping built from the
parsed proof and the claim formula is true, then the extracted polynomial environment satisfies
`FormsEnv`.  It separates the combinatorial step (`groupedOfSets` claims true gives the claimed
value of each query polynomial at its query point) from the family-by-family identification of
query polynomials with the environment columns and evaluations.
-/

set_option autoImplicit false

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Vanishing Midfall.Security.Logup
open Midfall.Security.Permutation Midfall.Security.Opening Midfall.Security.Abstract
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

attribute [local instance] Classical.propDecidable

private theorem getD_eq_getElem_list {α : Type} {l : List α} {i : ℕ} {d : α}
    (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- A slot-group insertion produces a group for the inserted slot containing the inserted item,
    and preserves every old group (with its old items) up to extension of its item list. -/
private theorem slotGroupInsert_spec (s : Option CommitSlot)
    (item : Formulas.SlotItem (Fr p) G₁)
    (gs gs' : List (Formulas.SlotGroup (Fr p) G₁))
    (h : Formulas.slotGroupInsert s item gs = some gs') :
    (∃ g ∈ gs', g.1 = s ∧ item ∈ g.2) ∧
      (∀ g ∈ gs, ∃ g' ∈ gs', g'.1 = g.1 ∧ ∀ x ∈ g.2, x ∈ g'.2) := by
  unfold Formulas.slotGroupInsert at h
  cases hf : gs.findIdx? (fun g => g.1 == s) with
  | none =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst gs'
      refine ⟨?_, ?_⟩
      · exact ⟨(s, [item]), List.mem_append_right _ (by simp), rfl, by simp⟩
      · intro g hg
        exact ⟨g, List.mem_append_left _ hg, rfl, fun x hx => hx⟩
  | some i =>
      obtain ⟨hi, hbeq, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have hbeq' : ((gs[i]'hi).1 == s) = true := hbeq
      have hslot : (gs[i]'hi).1 = s := by simpa using hbeq'
      have hget : gs.getD i (none, []) = gs[i]'hi := by
        rw [getD_eq_getElem_list hi]
      rw [hf] at h
      dsimp only at h
      by_cases hany : ((gs.getD i (none, [])).2.any (fun t => t.1 == item.1)) = true
      · simp only [if_pos hany] at h
        cases h
      · have hany' : ((gs.getD i (none, [])).2.any (fun t => t.1 == item.1)) = false := by
          cases hb : (gs.getD i (none, [])).2.any (fun t => t.1 == item.1) <;> simp_all
        rw [hany'] at h
        simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst gs'
        have hlen' : i < (gs.set i (s, (gs.getD i (none, [])).2 ++ [item])).length := by
          simpa using hi
        refine ⟨?_, ?_⟩
        · refine ⟨(gs.set i (s, (gs.getD i (none, [])).2 ++ [item]))[i]'hlen', ?_, ?_, ?_⟩
          · exact List.getElem_mem hlen'
          · rw [List.getElem_set_self]
          · rw [List.getElem_set_self]
            simp
        · intro g hg
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
          have hk' : k < (gs.set i (s, (gs.getD i (none, [])).2 ++ [item])).length := by
            simpa using hk
          refine ⟨(gs.set i (s, (gs.getD i (none, [])).2 ++ [item]))[k]'hk', List.getElem_mem hk',
            ?_, ?_⟩
          · by_cases hki : i = k
            · subst hki
              rw [List.getElem_set_self]
              exact hslot.symm
            · rw [List.getElem_set_ne (i := i) (j := k) (l := gs)
                (a := (s, (gs.getD i (none, [])).2 ++ [item])) hki hk']
          · intro x hx
            by_cases hki : i = k
            · subst hki
              rw [List.getElem_set_self, hget]
              exact List.mem_append_left _ hx
            · rw [List.getElem_set_ne (i := i) (j := k) (l := gs)
                (a := (s, (gs.getD i (none, [])).2 ++ [item])) hki hk']
              exact hx

/-- Reverse description of a successful insertion: every group after insertion either extends an
    old group or is the new group for the inserted slot, and every item in it comes from the old
    items or is the inserted item. -/
private theorem slotGroupInsert_cases (s : Option CommitSlot)
    (item : Formulas.SlotItem (Fr p) G₁)
    (gs gs' : List (Formulas.SlotGroup (Fr p) G₁))
    (h : Formulas.slotGroupInsert s item gs = some gs') :
    (∃ g ∈ gs', g.1 = s ∧ item ∈ g.2) ∧
      (∀ g ∈ gs, ∃ g' ∈ gs', g'.1 = g.1 ∧ ∀ x ∈ g.2, x ∈ g'.2) ∧
      (∀ g' ∈ gs', ∀ x ∈ g'.2,
        (∃ g ∈ gs, g.1 = g'.1 ∧ x ∈ g.2) ∨ (g'.1 = s ∧ x = item)) := by
  have h12 := slotGroupInsert_spec s item gs gs' h
  refine ⟨h12.1, h12.2, ?_⟩
  unfold Formulas.slotGroupInsert at h
  cases hf : gs.findIdx? (fun g => g.1 == s) with
  | none =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst gs'
      intro g' hg' x hx
      rcases List.mem_append.mp hg' with hg' | hg'
      · exact Or.inl ⟨g', hg', rfl, hx⟩
      · rw [List.mem_singleton] at hg'
        subst hg'
        rw [List.mem_singleton] at hx
        subst hx
        exact Or.inr ⟨rfl, rfl⟩
  | some i =>
      obtain ⟨hi, hbeq, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have hbeq' : ((gs[i]'hi).1 == s) = true := hbeq
      have hslot : (gs[i]'hi).1 = s := by simpa using hbeq'
      have hget : gs.getD i (none, []) = gs[i]'hi := by
        rw [getD_eq_getElem_list hi]
      rw [hf] at h
      dsimp only at h
      by_cases hany : ((gs.getD i (none, [])).2.any (fun t => t.1 == item.1)) = true
      · simp only [ite_eq_left hany] at h
        cases h
      · have hany' : ((gs.getD i (none, [])).2.any (fun t => t.1 == item.1)) = false := by
          cases hb : (gs.getD i (none, [])).2.any (fun t => t.1 == item.1) <;> simp_all
        rw [hany'] at h
        simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
        set ng : Formulas.SlotGroup (Fr p) G₁ :=
          (s, (gs.getD i (none, [])).2 ++ [item]) with hng
        subst gs'
        intro g' hg' x hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg'
        have hk' : k < (gs.set i ng).length := hk
        have hkgs : k < gs.length := by simpa [ng] using hk
        by_cases hki : k = i
        · subst k
          have hself := List.getElem_set_self (l := gs) (a := ng) hk'
          rw [hself] at hx
          rcases List.mem_append.mp hx with hx | hx
          · refine Or.inl ⟨gs[i]'hi, List.getElem_mem hi, ?_, ?_⟩
            · rw [hself]
              show gs[i].1 = ng.1
              rw [hslot]
            · rw [hget] at hx
              exact hx
          · rw [List.mem_singleton] at hx
            exact Or.inr ⟨by rw [hself], hx⟩
        · have hne : i ≠ k := Ne.symm hki
          have hset := List.getElem_set_ne (i := i) (j := k) (l := gs)
            (a := ng) hne hk'
          rw [hset] at hx ⊢
          exact Or.inl ⟨gs[k]'hkgs, List.getElem_mem hkgs, rfl, hx⟩

/-- Insertion preserves the distinctness of the point indices inside each group. -/
private theorem slotGroupInsert_nodup (s : Option CommitSlot)
    (item : Formulas.SlotItem (Fr p) G₁)
    (gs gs' : List (Formulas.SlotGroup (Fr p) G₁))
    (h : Formulas.slotGroupInsert s item gs = some gs')
    (hnd : ∀ g ∈ gs, (g.2.map (·.1)).Nodup) :
    ∀ g ∈ gs', (g.2.map (·.1)).Nodup := by
  unfold Formulas.slotGroupInsert at h
  cases hf : gs.findIdx? (fun g => g.1 == s) with
  | none =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst gs'
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hnd g hg
      · rw [List.mem_singleton] at hg
        subst hg
        simp
  | some i =>
      obtain ⟨hi, hbeq, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have hget : gs.getD i (none, []) = gs[i]'hi := by
        rw [getD_eq_getElem_list hi]
      rw [hf] at h
      dsimp only at h
      by_cases hany : ((gs.getD i (none, [])).2.any (fun t => t.1 == item.1)) = true
      · simp only [ite_eq_left hany] at h
        cases h
      · have hany' : ((gs.getD i (none, [])).2.any (fun t => t.1 == item.1)) = false := by
          cases hb : (gs.getD i (none, [])).2.any (fun t => t.1 == item.1) <;> simp_all
        rw [hany'] at h
        simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
        set ng : Formulas.SlotGroup (Fr p) G₁ :=
          (s, (gs.getD i (none, [])).2 ++ [item]) with hng
        subst gs'
        intro g hg
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
        have hk' : k < (gs.set i ng).length := hk
        have hkgs : k < gs.length := by simpa [ng] using hk
        by_cases hki : k = i
        · subst k
          rw [List.getElem_set_self (l := gs) (i := i) (a := ng) hk', hng]
          simp only [List.map_append, List.map_cons, List.map_nil]
          refine List.nodup_append.mpr ⟨?_, by simp, ?_⟩
          · rw [hget]; exact hnd (gs[i]'hi) (List.getElem_mem hi)
          · intro a ha b hb
            rw [List.mem_singleton] at hb
            subst hb
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
            intro heq
            have hbeq : (t.1 == item.1) = true := by simpa using heq
            have hanytrue : ((gs.getD i (none, [])).2.any (fun t => t.1 == item.1)) = true :=
              List.any_eq_true.mpr ⟨t, ht, hbeq⟩
            rw [hany'] at hanytrue
            cases hanytrue
        · have hne : i ≠ k := Ne.symm hki
          rw [List.getElem_set_ne (i := i) (j := k) (l := gs) (a := ng) hne hk']
          exact hnd (gs[k]'hkgs) (List.getElem_mem hkgs)

/-- The `(slot, item)` pairs processed by `slotGroups`, in query order. -/
private def groupSources (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ) :
    List (Option CommitSlot × Formulas.SlotItem (Fr p) G₁) :=
  (List.zip slots (List.zip claims pids)).map fun e =>
    (e.1, (e.2.2, e.2.1.2.1, e.2.1.2.2))

private theorem groupSources_cons (s : Option CommitSlot)
    (ss : List (Option CommitSlot)) (c : Fr p × G₁ × Fr p)
    (cs : List (Fr p × G₁ × Fr p)) (i : ℕ) (is : List ℕ) :
    groupSources (s :: ss) (c :: cs) (i :: is) =
      (s, (i, c.2.1, c.2.2)) :: groupSources ss cs is := by
  simp [groupSources, List.zip_cons_cons]

/-- The slot-group walk: every processed claim is put in a group for its slot; every item in a
    resulting group comes from a processed claim; and distinctness of point indices inside a
    group is preserved. -/
private theorem slotGroups_go_spec :
    ∀ (slots : List (Option CommitSlot))
      (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ)
      (gs res : List (Formulas.SlotGroup (Fr p) G₁))
      (seen : List (Option CommitSlot × Formulas.SlotItem (Fr p) G₁)),
      Formulas.slotGroups.go slots claims pids gs = some res →
      (∀ src ∈ seen, ∃ g ∈ gs, g.1 = src.1 ∧ src.2 ∈ g.2) →
      (∀ g ∈ gs, ∀ it ∈ g.2, ∃ src ∈ seen, src.1 = g.1 ∧ src.2 = it) →
      (∀ g ∈ gs, (g.2.map (·.1)).Nodup) →
      let all := seen ++ groupSources slots claims pids
      (∀ src ∈ all, ∃ g ∈ res, g.1 = src.1 ∧ src.2 ∈ g.2) ∧
      (∀ g ∈ res, ∀ it ∈ g.2, ∃ src ∈ all, src.1 = g.1 ∧ src.2 = it) ∧
      (∀ g ∈ res, (g.2.map (·.1)).Nodup) := by
  intro slots
  induction slots with
  | nil =>
      intro claims pids gs res seen hgo hCover hSource hNodup
      match claims, pids with
      | [], [] =>
          simp only [Formulas.slotGroups.go] at hgo
          rw [Option.some.injEq] at hgo
          subst hgo
          simpa [groupSources] using And.intro hCover (And.intro hSource hNodup)
      | [], _ :: _ => simp [Formulas.slotGroups.go] at hgo
      | _ :: _, [] => simp [Formulas.slotGroups.go] at hgo
      | _ :: _, _ :: _ => simp [Formulas.slotGroups.go] at hgo
  | cons s ss ih =>
      intro claims pids gs res seen hgo hCover hSource hNodup
      match claims, pids with
      | [], _ => simp [Formulas.slotGroups.go] at hgo
      | _ :: _, [] => simp [Formulas.slotGroups.go] at hgo
      | c :: cs, i :: is =>
          simp only [Formulas.slotGroups.go] at hgo
          cases hins : Formulas.slotGroupInsert s (i, c.2.1, c.2.2) gs with
          | none =>
              rw [hins] at hgo
              cases hgo
          | some gs' =>
              rw [hins] at hgo
              simp only [bind, Option.bind, pure] at hgo
              obtain ⟨hcover0, hpres, hrev⟩ :=
                slotGroupInsert_cases s (i, c.2.1, c.2.2) gs gs' hins
              have hnd' := slotGroupInsert_nodup s (i, c.2.1, c.2.2) gs gs' hins hNodup
              let src : Option CommitSlot × Formulas.SlotItem (Fr p) G₁ :=
                (s, (i, c.2.1, c.2.2))
              have hCover' : ∀ x ∈ seen ++ [src], ∃ g ∈ gs', g.1 = x.1 ∧ x.2 ∈ g.2 := by
                intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · obtain ⟨g, hg, hgx, hxg⟩ := hCover x hx
                  obtain ⟨g', hg', hgg', hsub⟩ := hpres g hg
                  exact ⟨g', hg', hgg'.trans hgx, hsub x.2 hxg⟩
                · rw [List.mem_singleton] at hx
                  subst hx
                  exact hcover0
              have hSource' : ∀ g ∈ gs', ∀ it ∈ g.2, ∃ x ∈ seen ++ [src],
                  x.1 = g.1 ∧ x.2 = it := by
                intro g hg it hit
                rcases hrev g hg it hit with ⟨g0, hg0, hgg, hitg⟩ | ⟨hslot, heq⟩
                · obtain ⟨x, hx, hxg, hitx⟩ := hSource g0 hg0 it hitg
                  exact ⟨x, List.mem_append_left _ hx, by rw [← hgg]; exact hxg, hitx⟩
                · exact ⟨src, List.mem_append_right _ (by simp),
                    by simp [src, hslot], by simp [src, heq]⟩
              have hres := ih cs is gs' res (seen ++ [src]) hgo hCover' hSource' hnd'
              simpa [groupSources_cons, List.append_assoc, src] using hres

/-- Values read by `groupValues`: one entry per point index, from the unique item with that
    index. -/
private theorem groupValues_spec (items : List (Formulas.SlotItem (Fr p) G₁))
    (set : List ℕ) (vals : List (Fr p))
    (h : Formulas.groupValues items set = some vals) :
    vals.length = set.length ∧
      ∀ ℓ (hℓ : ℓ < set.length),
        ∃ it, items.find? (fun t => t.1 == set[ℓ]) = some it ∧ vals[ℓ]? = some it.2.2 := by
  unfold Formulas.groupValues at h
  obtain ⟨hlen, hget⟩ := mapM_option_get? set h
  refine ⟨hlen.symm, fun ℓ hℓ => ?_⟩
  have hℓ' : ℓ < vals.length := by omega
  have hgetℓ := hget ℓ hℓ
  change (items.find? (fun t => t.1 == set[ℓ])).map (·.2.2) = vals[ℓ]? at hgetℓ
  cases hf : items.find? (fun t => t.1 == set[ℓ]) with
  | none =>
      rw [hf] at hgetℓ
      simp only [Option.map_none] at hgetℓ
      rw [List.getElem?_eq_getElem hℓ'] at hgetℓ
      cases hgetℓ
  | some it =>
      rw [hf] at hgetℓ
      simp only [Option.map_some] at hgetℓ
      refine ⟨it, rfl, ?_⟩
      rw [← hgetℓ]

/-- Two items of a list with no repeated point indices cannot have the same point index. -/
private theorem item_eq_of_pid_eq {items : List (Formulas.SlotItem (Fr p) G₁)}
    (hnd : (items.map (·.1)).Nodup) {it₁ it₂ : Formulas.SlotItem (Fr p) G₁}
    (h₁ : it₁ ∈ items) (h₂ : it₂ ∈ items) (hp : it₁.1 = it₂.1) : it₁ = it₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  have hmi : i < (items.map (·.1)).length := by simpa using hi
  have hmj : j < (items.map (·.1)).length := by simpa using hj
  have hmap : (items.map (·.1))[i]'hmi = (items.map (·.1))[j]'hmj := by
    simp only [List.getElem_map]
    exact hp
  have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp hmap
  subst hij
  rfl

/-- Insertion into the set table preserves every old entry (its key and its members) and adds an
    entry for the new set with the new member. -/
private theorem setTableInsert_spec (set : List ℕ) (vals : List (Fr p)) (com : G₁)
    (tab tab' : List (List ℕ × List (G₁ × List (Fr p))))
    (h : Formulas.setTableInsert set vals com tab = tab') :
    (∀ t ∈ tab, ∃ t' ∈ tab', t'.1 = t.1 ∧ ∀ m ∈ t.2, m ∈ t'.2) ∧
      ∃ t' ∈ tab', t'.1 = set ∧ (com, vals) ∈ t'.2 := by
  unfold Formulas.setTableInsert at h
  cases hf : tab.findIdx? (fun t => t.1 == set) with
  | none =>
      simp only [hf] at h
      subst h
      refine ⟨?_, ?_⟩
      · intro t ht
        exact ⟨t, List.mem_append_left _ ht, rfl, fun m hm => hm⟩
      · refine ⟨(set, [(com, vals)]), List.mem_append_right _ (by simp), rfl, by simp⟩
  | some i =>
      obtain ⟨hi, hbeq, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have hbeq' : ((tab[i]'hi).1 == set) = true := hbeq
      have hseteq : (tab[i]'hi).1 = set := by simpa using hbeq'
      have hget : tab.getD i ([], []) = tab[i]'hi := by
        rw [getD_eq_getElem_list hi]
      simp only [hf] at h
      subst h
      set old := tab.getD i ([], [])
      set newE : List ℕ × List (G₁ × List (Fr p)) := (set, old.2 ++ [(com, vals)]) with hnewE
      refine ⟨?_, ?_⟩
      · intro t ht
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
        have hk' : k < (tab.set i newE).length := by simpa [newE] using hk
        by_cases hki : k = i
        · subst k
          refine ⟨newE, List.mem_set hi newE, ?_, ?_⟩
          · rw [hnewE]
            exact hseteq.symm
          · intro m hm
            rw [hnewE]
            exact List.mem_append_left _ (by rw [hget]; exact hm)
        · have hne : i ≠ k := Ne.symm hki
          have hset := List.getElem_set_ne (i := i) (j := k) (l := tab)
            (a := newE) hne hk'
          refine ⟨(tab.set i newE)[k]'hk', List.getElem_mem hk', ?_, ?_⟩
          · rw [hset]
          · intro m hm
            rw [hset]
            exact hm
      · refine ⟨newE, List.mem_set hi newE, ?_, ?_⟩
        · rw [hnewE]
        · rw [hnewE]
          exact List.mem_append_right _ (by simp)

/-- The table-building step of `Formulas.setsOf` for one slot group: read the group's values and
    append the group's member to the table entry of its point set. -/
private abbrev tableStep :
    List (List ℕ × List (G₁ × List (Fr p))) →
      Formulas.SlotGroup (Fr p) G₁ → Option (List (List ℕ × List (G₁ × List (Fr p)))) :=
  fun tab g =>
    match Formulas.groupValues g.2 (natSort (g.2.map (·.1))), fun vals =>
      match g.2 with
      | t :: tail => some (Formulas.setTableInsert (natSort (g.2.map (·.1))) vals t.2.1 tab)
      | [] => none
    with
    | none, _ => none
    | some vals, f => f vals

/-- One table step: it adds a member for the group at the entry of its point set, and preserves
    every old entry with its members. -/
private theorem tableStep_spec (tab tab' : List (List ℕ × List (G₁ × List (Fr p))))
    (g : Formulas.SlotGroup (Fr p) G₁)
    (h : tableStep tab g = some tab') :
    (∀ t ∈ tab, ∃ t' ∈ tab', t'.1 = t.1 ∧ ∀ m ∈ t.2, m ∈ t'.2) ∧
      ∃ (vals : List (Fr p)) (head : Formulas.SlotItem (Fr p) G₁)
        (t' : List ℕ × List (G₁ × List (Fr p))),
        g.2.head? = some head ∧
        Formulas.groupValues g.2 (natSort (g.2.map (·.1))) = some vals ∧
        t' ∈ tab' ∧ t'.1 = natSort (g.2.map (·.1)) ∧ (head.2.1, vals) ∈ t'.2 := by
  unfold tableStep at h
  cases hv : Formulas.groupValues g.2 (natSort (g.2.map (·.1))) with
  | none =>
      rw [hv] at h
      simp at h
  | some vals =>
      rw [hv] at h
      cases hg : g.2 with
      | nil => rw [hg] at h; simp at h
      | cons head tail =>
          rw [hg] at h
          simp only at h
          have hins : Formulas.setTableInsert (natSort ((head :: tail).map (·.1)))
              vals head.2.1 tab = tab' := Option.some.inj h
          obtain ⟨hpres, hnew⟩ := setTableInsert_spec (natSort ((head :: tail).map (·.1)))
            vals head.2.1 tab tab' hins
          obtain ⟨t', ht', hkey', hmem'⟩ := hnew
          refine ⟨?_, ?_⟩
          · simpa [hg] using hpres
          · refine ⟨vals, head, t', ?_⟩
            refine And.intro ?_ (And.intro ?_ (And.intro ht' (And.intro ?_ hmem')))
            · simp [hg]
            · rfl
            · simpa [hg] using hkey'

/-- The table fold, for any step function with the one-step specification: every processed group
    leaves an entry with its set, its head commitment and its values, and old entries survive. -/
private theorem foldlM_table_spec_gen
    (step : List (List ℕ × List (G₁ × List (Fr p))) →
      Formulas.SlotGroup (Fr p) G₁ → Option (List (List ℕ × List (G₁ × List (Fr p)))))
    (hstep_spec : ∀ (tab tab' : List (List ℕ × List (G₁ × List (Fr p))))
      (g : Formulas.SlotGroup (Fr p) G₁),
      step tab g = some tab' →
      (∀ t ∈ tab, ∃ t' ∈ tab', t'.1 = t.1 ∧ ∀ m ∈ t.2, m ∈ t'.2) ∧
        ∃ (vals : List (Fr p)) (head : Formulas.SlotItem (Fr p) G₁)
          (t' : List ℕ × List (G₁ × List (Fr p))),
          g.2.head? = some head ∧
          Formulas.groupValues g.2 (natSort (g.2.map (·.1))) = some vals ∧
          t' ∈ tab' ∧ t'.1 = natSort (g.2.map (·.1)) ∧ (head.2.1, vals) ∈ t'.2) :
    ∀ (l : List (Formulas.SlotGroup (Fr p) G₁))
      (tab tab' : List (List ℕ × List (G₁ × List (Fr p)))),
      List.foldlM step tab l = some tab' →
      (∀ g ∈ l, ∃ (vals : List (Fr p)) (head : Formulas.SlotItem (Fr p) G₁)
          (t' : List ℕ × List (G₁ × List (Fr p))),
          g.2.head? = some head ∧
          Formulas.groupValues g.2 (natSort (g.2.map (·.1))) = some vals ∧
          t' ∈ tab' ∧ t'.1 = natSort (g.2.map (·.1)) ∧ (head.2.1, vals) ∈ t'.2) ∧
        (∀ t ∈ tab, ∃ t' ∈ tab', t'.1 = t.1 ∧ ∀ m ∈ t.2, m ∈ t'.2) := by
  intro l
  induction l with
  | nil =>
      intro tab tab' h
      simp only [List.foldlM_nil, pure, Option.some.injEq] at h
      subst h
      exact ⟨fun g hg => by simp at hg, fun t ht => ⟨t, ht, rfl, fun m hm => hm⟩⟩
  | cons g gs ih =>
      intro tab tab' h
      rw [List.foldlM_cons] at h
      cases hstep : step tab g with
      | none => rw [hstep] at h; simp at h
      | some tab1 =>
          rw [hstep] at h
          simp only [bind, Option.bind, pure] at h
          obtain ⟨hpres1, hnew⟩ := hstep_spec tab tab1 g hstep
          obtain ⟨hspecTail, hpres2⟩ := ih tab1 tab' h
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · obtain ⟨vals, head, t1, hhead, hvals, ht1, hkey1, hmem1⟩ := hnew
              obtain ⟨t', ht', hkey2, hmem2⟩ := hpres2 t1 ht1
              exact ⟨vals, head, t', hhead, hvals, ht', hkey2.trans hkey1,
                hmem2 (head.2.1, vals) hmem1⟩
            · exact hspecTail x hx
          · intro t ht
            obtain ⟨t1, ht1, hkey1, hmem1⟩ := hpres1 t ht
            obtain ⟨t', ht', hkey2, hmem2⟩ := hpres2 t1 ht1
            exact ⟨t', ht', hkey2.trans hkey1, fun m hm => hmem2 m (hmem1 m hm)⟩

/-- A reading with a known index of an optional list is the value at that index. -/
private theorem getElem_eq_of_getElem?_some {α : Type} {l : List α} {i : ℕ} {a : α}
    (h : l[i]? = some a) : l[i]'(List.getElem?_eq_some_iff.mp h).1 = a :=
  (List.getElem?_eq_some_iff.mp h).2

/-- The `k`-th source pair of aligned slot, claim and point-index lists. -/
private theorem groupSources_getElem? (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ) {k : ℕ}
    {s : Option CommitSlot} {c : Fr p × G₁ × Fr p} {p : ℕ}
    (hs : slots[k]? = some s) (hc : claims[k]? = some c) (hp : pids[k]? = some p) :
    (groupSources slots claims pids)[k]? = some (s, (p, c.2.1, c.2.2)) := by
  obtain ⟨hks, hsv⟩ := List.getElem?_eq_some_iff.mp hs
  obtain ⟨hkc, hcv⟩ := List.getElem?_eq_some_iff.mp hc
  obtain ⟨hkp, hpv⟩ := List.getElem?_eq_some_iff.mp hp
  have hkcp : k < (List.zip claims pids).length := by
    rw [List.length_zip]; exact lt_min hkc hkp
  have hkzip : k < (List.zip slots (List.zip claims pids)).length := by
    rw [List.length_zip]; exact lt_min hks hkcp
  have hksrc : k < (groupSources slots claims pids).length := by
    simpa [groupSources] using hkzip
  rw [List.getElem?_eq_getElem hksrc]
  congr 1
  have hval : (groupSources slots claims pids)[k]'hksrc = (s, (p, c.2.1, c.2.2)) := by
    simp only [groupSources, List.getElem_map, List.getElem_zip, hsv, hcv, hpv]
  exact hval

/-- The inverse reading of a source pair: it comes from one aligned index. -/
private theorem mem_groupSources_iff_getElem (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ)
    (src : Option CommitSlot × Formulas.SlotItem (Fr p) G₁) :
    src ∈ groupSources slots claims pids ↔
      ∃ k, k < slots.length ∧ k < claims.length ∧ k < pids.length ∧
        slots[k]? = some src.1 ∧ ∃ c p, claims[k]? = some c ∧ pids[k]? = some p ∧
          src.2 = (p, c.2.1, c.2.2) := by
  constructor
  · intro h
    rw [groupSources] at h
    obtain ⟨e, he, hmap⟩ := List.mem_map.mp h
    rw [List.mem_iff_getElem] at he
    obtain ⟨k, hk, hgetk⟩ := he
    have hkzip : k < (List.zip slots (List.zip claims pids)).length := by simpa using hk
    have hks : k < slots.length :=
      lt_of_lt_of_le hkzip (by rw [List.length_zip]; exact Nat.min_le_left _ _)
    have hkcp : k < (List.zip claims pids).length :=
      lt_of_lt_of_le hkzip (by rw [List.length_zip]; exact Nat.min_le_right _ _)
    have hkc : k < claims.length :=
      lt_of_lt_of_le hkcp (by rw [List.length_zip]; exact Nat.min_le_left _ _)
    have hkp : k < pids.length :=
      lt_of_lt_of_le hkcp (by rw [List.length_zip]; exact Nat.min_le_right _ _)
    rw [List.getElem_zip] at hgetk
    have hfst := congrArg Prod.fst hgetk
    have hsnd := congrArg Prod.snd hgetk
    simp only at hfst hsnd
    rw [List.getElem_zip] at hsnd
    have hfst2 := congrArg Prod.fst hsnd
    have hsnd2 := congrArg Prod.snd hsnd
    simp only at hfst2 hsnd2
    refine ⟨k, hks, hkc, hkp, ?_, claims[k], pids[k], ?_, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem hks]
      simp only [Option.some.injEq]
      exact hfst.trans (by simpa using congrArg Prod.fst hmap)
    · exact List.getElem?_eq_getElem hkc
    · exact List.getElem?_eq_getElem hkp
    · rw [hsnd2, hfst2]
      exact (congrArg Prod.snd hmap).symm
  · rintro ⟨k, hks, hkc, hkp, hs, c, p, hc, hp, hsrc⟩
    have hget := groupSources_getElem? slots claims pids hs hc hp
    have hpair : (src.1, (p, c.2.1, c.2.2)) = src := Prod.ext rfl hsrc.symm
    rw [hpair] at hget
    exact List.mem_of_getElem? hget

/-- A `filterMap` of indices below the length is a map of defaulting lookups. -/
private theorem filterMap_getElem?_eq_map_getD {α : Type} (l : List α) (d : α) :
    ∀ {s : List ℕ}, (∀ n ∈ s, n < l.length) →
      s.filterMap (fun n => l[n]?) = s.map (fun n => l.getD n d)
  | [], _ => rfl
  | n :: s, h => by
    have hn := h n (by simp)
    rw [List.filterMap_cons, List.getElem?_eq_getElem hn, List.map_cons,
      filterMap_getElem?_eq_map_getD l d fun m hm => h m (by simp [hm])]
    simp [List.getD_eq_getElem?_getD, hn]

/-- **Truth of the grouped claims gives the claimed value of each query polynomial at its
    query point.**  The slot consistency `hSlotCom` says that a slot has a single commitment;
    the polynomial consistency `hCongr` says that one commitment value is explained by the same
    query polynomial throughout the claim list (this is the slotwise explanation condition,
    isolated because equal group elements do not imply equal polynomials in the AGM). -/
private theorem groupedOfSets_claim_eval
    (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p))
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (qpoly : ℕ → Polynomial (Fr p))
    (hSets : Formulas.setsOf slots claims = some sets)
    (hSlotCom : ∀ (k k' : ℕ) (s : Option CommitSlot)
        (c c' : Fr p × G₁ × Fr p),
        slots[k]? = some s → slots[k']? = some s →
        claims[k]? = some c → claims[k']? = some c' → c.2.1 = c'.2.1)
    (hCongr : ∀ (k k' : ℕ) (c c' : Fr p × G₁ × Fr p),
        claims[k]? = some c → claims[k']? = some c' →
        c.2.1 = c'.2.1 → qpoly k = qpoly k')
    (hTrue : (groupedOfSets sets claims qpoly).ClaimsTrue) :
    ∀ (k : ℕ) (c : Fr p × G₁ × Fr p), claims[k]? = some c →
      (qpoly k).eval c.1 = c.2.2 := by
  -- 1. Unpack `setsOf`: point indices, slot groups, table, and the final set list.
  have hSetsOrig : Formulas.setsOf slots claims = some sets := hSets
  have hlen : slots.length = claims.length := by
    by_contra hne
    simp only [Formulas.setsOf, hne, ite_false] at hSets
    cases hSets
  unfold Formulas.setsOf at hSets
  simp only [if_pos hlen] at hSets
  simp only [bind, Option.bind, pure] at hSets
  generalize hptsEq : List.foldl (fun acc c => if acc.contains c.1 then acc else acc ++ [c.1])
    [] claims = pts at hSets
  intro k c hck
  cases hpids : List.mapM (fun c => List.findIdx? (fun p => p == c.1) pts) claims with
  | none =>
      rw [hpids] at hSets
      simp at hSets
  | some pids =>
      rw [hpids] at hSets
      dsimp only at hSets
      cases hgs : Formulas.slotGroups slots claims pids with
      | none =>
          rw [hgs] at hSets
          simp at hSets
      | some gs =>
          rw [hgs] at hSets
          dsimp only at hSets
          -- 2. Split the fold over the slot groups and obtain the table.
          split at hSets
          · simp at hSets
          · rename_i tab htabRaw
            dsimp only at hSets
            rw [Option.some.injEq] at hSets
            have htabGen : List.foldlM
                (fun tab g =>
                  match Formulas.groupValues g.2 (natSort (List.map (fun x => x.1) g.2)),
                      fun vals =>
                    match g.2 with
                    | t :: tail =>
                        some (Formulas.setTableInsert (natSort (List.map (fun x => x.1) g.2))
                          vals t.2.1 tab)
                    | [] => none with
                  | none, x => none
                  | some a, f => f a) [] gs = some tab := by
              convert htabRaw using 3
              · funext g
                cases hv : Formulas.groupValues g.2
                    (natSort (List.map (fun x => x.1) g.2)) with
                | none => simp [hv]
                | some vals =>
                    cases hg : g.2 with
                    | nil => simp [hv, hg]
                    | cons head tail => simp [hv, hg]
            obtain ⟨hgroups, -⟩ := foldlM_table_spec_gen
              (fun tab g =>
                match Formulas.groupValues g.2 (natSort (List.map (fun x => x.1) g.2)),
                    fun vals =>
                  match g.2 with
                  | t :: tail =>
                      some (Formulas.setTableInsert (natSort (List.map (fun x => x.1) g.2))
                        vals t.2.1 tab)
                  | [] => none with
                | none, x => none
                | some a, f => f a)
              (fun tab tab' g hh => tableStep_spec tab tab' g hh)
              gs [] tab htabGen

            -- 3. The point index of claim `k`, and its source pair.
            obtain ⟨hk, hckv⟩ := List.getElem?_eq_some_iff.mp hck
            have hpm := mapM_option_get? claims hpids
            have hpids_len : pids.length = claims.length := hpm.1.symm
            have hkp_lt : k < pids.length := by rw [hpids_len]; exact hk
            let pid : ℕ := pids[k]'hkp_lt
            have hpopt : pids[k]? = some pid := List.getElem?_eq_getElem hkp_lt
            have hfind0 := hpm.2 k hk
            have hclaims_k : claims[k]'hk = c := hckv
            rw [hclaims_k, hpopt] at hfind0
            obtain ⟨hp_lt, hp_beq, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind0
            have hpts_p : pts[pid]'hp_lt = c.1 := by
              have hb : (pts[pid]'hp_lt == c.1) = true := hp_beq
              simpa using hb
            have hks : k < slots.length := by rw [hlen]; exact hk
            let s : Option CommitSlot := slots[k]'hks
            have hsopt : slots[k]? = some s := List.getElem?_eq_getElem hks
            let itemK : Formulas.SlotItem (Fr p) G₁ := (pid, c.2.1, c.2.2)
            let srcK : Option CommitSlot × Formulas.SlotItem (Fr p) G₁ := (s, itemK)

            -- 4. The group containing claim `k`'s slot item, and its table entry.
            have hgo : Formulas.slotGroups.go slots claims pids [] = some gs := by
              simpa [Formulas.slotGroups] using hgs
            obtain ⟨hseenAll, hsourceAll, hndAll⟩ :=
              slotGroups_go_spec slots claims pids [] gs [] hgo
                (by intro src hs; simp at hs)
                (by intro g hg; simp at hg)
                (by intro g hg; simp at hg)
            have hseen : ∀ src ∈ groupSources slots claims pids,
                ∃ g ∈ gs, g.1 = src.1 ∧ src.2 ∈ g.2 := by
              intro src hs
              simpa using hseenAll src (by simpa using hs)
            have hsource : ∀ g ∈ gs, ∀ it ∈ g.2,
                ∃ src ∈ groupSources slots claims pids, src.1 = g.1 ∧ src.2 = it := by
              intro g hg it hit
              simpa using hsourceAll g hg it hit
            have hndGroups : ∀ g ∈ gs, (g.2.map (·.1)).Nodup := by
              simpa using hndAll
            have hsrc_mem : srcK ∈ groupSources slots claims pids := by
              have h := groupSources_getElem? slots claims pids hsopt hck hpopt
              have hm := List.mem_of_getElem? h
              simpa [srcK, itemK, s, pid] using hm
            obtain ⟨g, hgmem, hgslot, hgitem⟩ := hseen srcK hsrc_mem
            obtain ⟨vals, head, t, hhead, hvalsgroup, htmem, htkey, hmemcom⟩ := hgroups g hgmem
            have hndG := hndGroups g hgmem

            -- 5. All items of a group share the commitment of slot `g.1`; in particular the
            -- head commitment equals the claim's commitment.
            have hhead_mem : head ∈ g.2 := by
              rw [List.head?_eq_some_iff] at hhead
              obtain ⟨tail, htail⟩ := hhead
              rw [htail]; simp
            obtain ⟨srcH, hsrcH_mem, hsrcH_slot, hsrcH_eq⟩ :=
              hsource g hgmem head hhead_mem
            obtain ⟨k0, -, hk0, -, hslots0, c0, p0, hclaims0, -, hsrcH_item⟩ :=
              (mem_groupSources_iff_getElem slots claims pids srcH).mp hsrcH_mem
            have hgslot_s : g.1 = s := hgslot
            have hsrcH_s : srcH.1 = s := hsrcH_slot.trans hgslot_s
            have hslots0s : slots[k0]? = some s := by
              rw [hslots0, hsrcH_s]
            have hcom0 : c.2.1 = c0.2.1 :=
              hSlotCom k k0 s c c0 hsopt hslots0s hck hclaims0
            have hhead_com : head.2.1 = c.2.1 := by
              have h1 : head.2.1 = c0.2.1 := by
                rw [← hsrcH_eq, hsrcH_item]
              exact h1.trans hcom0.symm

            -- 6. Put the table entry into the final set list.
            obtain ⟨j0, hj0, htabgetval⟩ := List.mem_iff_getElem.mp htmem
            have hj0_range : j0 ∈ List.range tab.length :=
              List.mem_range.mpr (by simpa using hj0)
            let order := MultiPrepare.sortById
              (fun i => ((tab.getD i ([], [])).1.length, i)) (List.range tab.length)
            have hordperm : order.Perm (List.range tab.length) :=
              Midfall.Proofs.sortById_perm _ _
            have hj0_order : j0 ∈ order := hordperm.mem_iff.mpr hj0_range
            have htabget : tab[j0]? = some t := by
              rw [List.getElem?_eq_getElem hj0, htabgetval]
            have ht_order : t ∈ order.filterMap (fun i => tab[i]?) :=
              List.mem_filterMap.mpr ⟨j0, hj0_order, htabget⟩
            let S : List (Fr p) × List (G₁ × List (Fr p)) :=
              (t.1.filterMap (fun i => pts[i]?), t.2)
            have hsets_mem : S ∈ sets := by
              rw [← hSets]
              exact List.mem_map.mpr ⟨t, ht_order, rfl⟩
            obtain ⟨i, hi, hsets_get⟩ := List.getElem_of_mem hsets_mem

            -- 7. The member `(c.2.1, vals)` and the index of the claim point in `S.1`.
            have hmem_c : (c.2.1, vals) ∈ t.2 := by
              have h := hmemcom
              rw [hhead_com] at h
              exact h
            obtain ⟨j, hj, hjval⟩ := List.getElem_of_mem hmem_c
            have hkey : t.1 = natSort (g.2.map (·.1)) := htkey
            have hitemK_mem : itemK ∈ g.2 := by
              simpa [srcK, itemK] using hgitem
            have hp_in_map : pid ∈ g.2.map (·.1) :=
              List.mem_map.mpr ⟨itemK, hitemK_mem, rfl⟩
            have hp_in_set : pid ∈ t.1 := by
              rw [hkey]
              exact (Midfall.Proofs.natSort_perm _).mem_iff.mpr hp_in_map
            have hpid_lt : ∀ n ∈ t.1, n < pts.length := by
              intro n hn
              rw [hkey] at hn
              have hnmap := (Midfall.Proofs.natSort_perm (g.2.map (·.1))).mem_iff.mp hn
              obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hnmap
              have hgm := hsource g hgmem it hit
              obtain ⟨src, hsrc, -, hsrc_eq⟩ := hgm
              have := (mem_groupSources_iff_getElem slots claims pids src).mp hsrc
              obtain ⟨k1, -, hk1, -, -, c1, p1, hc1, hp1, hsrc_item⟩ := this
              have hit_eq : it = (p1, c1.2.1, c1.2.2) := hsrc_eq.symm.trans hsrc_item
              have hpid_eq : it.1 = p1 := by rw [hit_eq]
              have hkp1 : k1 < pids.length := by
                rw [hpids_len]; exact hk1
              have hfind1 := hpm.2 k1 hk1
              have hck1 := (List.getElem?_eq_some_iff.mp hc1).2
              have hp1_eq : pids[k1]'hkp1 = p1 := by
                simpa using (List.getElem?_eq_some_iff.mp hp1).2
              have hopt1 : pids[k1]? = some p1 := by
                rw [List.getElem?_eq_getElem hkp1, hp1_eq]
              rw [hck1, hopt1] at hfind1
              have hlt1 := (List.findIdx?_eq_some_iff_getElem.mp hfind1).1
              rw [hpid_eq]
              exact hlt1
            have hfilter_eq : S.1 = t.1.map (fun n => pts.getD n 0) := by
              unfold S
              exact filterMap_getElem?_eq_map_getD pts 0 hpid_lt
            have hS_nodup : S.1.Nodup :=
              setsOf_points_nodup slots claims sets hSetsOrig S hsets_mem
            have hS_get? : S.1[t.1.idxOf pid]? = some c.1 := by
              rw [hfilter_eq, List.getElem?_map]
              have hidxlt : t.1.idxOf pid < t.1.length :=
                List.idxOf_lt_length_of_mem hp_in_set
              rw [List.getElem?_eq_getElem hidxlt, List.getElem_idxOf hidxlt]
              simp only [Option.map_some]
              rw [Option.some.injEq]
              rw [getD_eq_getElem_list hp_lt, hpts_p]
            have hℓ_lt : t.1.idxOf pid < S.1.length :=
              (List.getElem?_eq_some_iff.mp hS_get?).1
            have hS_get : S.1[t.1.idxOf pid]'hℓ_lt = c.1 :=
              (List.getElem?_eq_some_iff.mp hS_get?).2
            have hidx_of : S.1.idxOf c.1 = t.1.idxOf pid := by
              have := List.Nodup.idxOf_getElem hS_nodup (t.1.idxOf pid) hℓ_lt
              rw [hS_get] at this
              exact this

            -- 8. `groupValues` gives `vals`'s entry at that index as the claim's evaluation.
            have hvals_len : vals.length = t.1.length := by
              have hlenV := (groupValues_spec g.2 (natSort (g.2.map (·.1))) vals hvalsgroup).1
              rw [hlenV, ← hkey]
            have hℓ_set : t.1.idxOf pid < (natSort (g.2.map (·.1))).length := by
              have hp_in_nat : pid ∈ natSort (g.2.map (·.1)) := by rwa [← hkey]
              rw [hkey]
              exact List.idxOf_lt_length_of_mem hp_in_nat
            obtain ⟨itv, hitv_find, hitv_val⟩ :=
              (groupValues_spec g.2 (natSort (g.2.map (·.1))) vals hvalsgroup).2
                (t.1.idxOf pid) hℓ_set
            have hsetget : (natSort (g.2.map (·.1)))[t.1.idxOf pid]'hℓ_set = pid := by
              have hsome : (natSort (g.2.map (·.1)))[t.1.idxOf pid]? = some pid := by
                rw [← hkey]
                have hidx_t : t.1.idxOf pid < t.1.length :=
                  List.idxOf_lt_length_of_mem hp_in_set
                rw [List.getElem?_eq_getElem hidx_t, List.getElem_idxOf hidx_t]
              exact (List.getElem?_eq_some_iff.mp hsome).2
            rw [hsetget] at hitv_find
            have hitv_pid : itv.1 = pid := by
              have hb := List.find?_some hitv_find
              simpa using hb
            have hitv_mem : itv ∈ g.2 := List.mem_of_find?_eq_some hitv_find
            have hitv_eq : itv = itemK :=
              item_eq_of_pid_eq hndG hitv_mem hitemK_mem (by
                simpa [itemK] using hitv_pid)
            have hvals_get : vals.getD (t.1.idxOf pid) 0 = c.2.2 := by
              rw [List.getD_eq_getElem?_getD, hitv_val, hitv_eq]
              rfl

            -- 9. Evaluate the truth of the grouped claim at `(i, j, c.1)`.
            let ifin : Fin (groupedOfSets sets claims qpoly).m :=
              ⟨i, by simpa [groupedOfSets] using hi⟩
            have hn_ifin : (groupedOfSets sets claims qpoly).n ifin = S.2.length := by
              simp only [groupedOfSets, ifin]
              rw [getD_eq_getElem_list hi, hsets_get]
            let jfin : Fin ((groupedOfSets sets claims qpoly).n ifin) :=
              ⟨j, by rw [hn_ifin]; exact hj⟩
            have hz_pt : c.1 ∈ (groupedOfSets sets claims qpoly).pts ifin := by
              simp only [groupedOfSets]
              rw [List.mem_toFinset]
              rw [getD_eq_getElem_list hi, hsets_get]
              unfold S
              rw [List.mem_filterMap]
              refine ⟨pid, ?_, ?_⟩
              · exact hp_in_set
              · rw [List.getElem?_eq_getElem hp_lt, hpts_p]
            have hpoly_eq : (groupedOfSets sets claims qpoly).poly ifin jfin = qpoly k := by
              change (match claims.findIdx?
                (fun c' => decide (c'.2.1 =
                  ((sets.getD i ([], [])).2.getD j (1, [])).1)) with
                | some k' => qpoly k' | none => 0) = qpoly k
              rw [getD_eq_getElem_list hi, hsets_get]
              have hgetDj : S.2.getD j (1, []) = (c.2.1, vals) := by
                unfold S
                rw [getD_eq_getElem_list hj, hjval]
              rw [hgetDj]
              cases hf : claims.findIdx? (fun c' => decide (c'.2.1 = c.2.1)) with
              | none =>
                  have hcmem : c ∈ claims := by
                    rw [← hckv]; exact List.getElem_mem hk
                  have hfalse := List.findIdx?_eq_none_iff.mp hf c hcmem
                  simp [hckv] at hfalse
              | some k2 =>
                  obtain ⟨hk2, hpred, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
                  have hclaim2 : claims[k2]? = some (claims[k2]'hk2) := List.getElem?_eq_getElem hk2
                  have hpred' : (claims[k2]'hk2).2.1 = c.2.1 := by
                    have := hpred
                    simpa [decide_eq_true_eq] using this
                  have hq := hCongr k k2 c (claims[k2]'hk2) hck hclaim2 hpred'.symm
                  simpa [hf] using hq.symm
            have hval_eq : (groupedOfSets sets claims qpoly).val ifin jfin c.1 = c.2.2 := by
              change (((sets.getD i ([], [])).2.getD j (1, [])).2.getD
                ((sets.getD i ([], [])).1.idxOf c.1) 0) = c.2.2
              rw [getD_eq_getElem_list hi, hsets_get]
              have hgetDj : S.2.getD j (1, []) = (c.2.1, vals) := by
                unfold S
                rw [getD_eq_getElem_list hj, hjval]
              rw [hgetDj]
              have hidx : S.1.idxOf c.1 = t.1.idxOf pid := hidx_of
              rw [hidx]
              exact hvals_get
            have htruth := hTrue ifin jfin c.1 hz_pt
            rw [hpoly_eq, hval_eq] at htruth
            exact htruth


/-- The advice query keys of a key are distinct (the key's evaluation names are distinct). -/
private theorem advice_queryKeys_nodup {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    (Midfall.Gen.queryKeys vk.cs.adviceQueries).Nodup := by
  have hEv := hK.shape.trace.evals
  rw [Midfall.Gen.ProtocolPlan.evals] at hEv
  simp only [List.append_assoc] at hEv
  have hRest := List.Nodup.of_append_right hEv
  have hAdv := List.Nodup.of_append_left hRest
  have hSources := List.Nodup.of_map
    (fun q : ℕ × ℤ => (CommitSlot.advice 0 q.1, q.2)) hAdv
  simpa [Midfall.Gen.ProtocolPlan.ofKey, Midfall.Gen.queryKeys] using hSources

/-- The committed instance query keys of a key are distinct. -/
private theorem instance_queryKeys_nodup {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    ((Midfall.Gen.queryKeys vk.cs.instanceQueries).filter
      (fun q => q.1 < committedColumns F)).Nodup := by
  have hEv := hK.shape.trace.evals
  rw [Midfall.Gen.ProtocolPlan.evals] at hEv
  simp only [List.append_assoc] at hEv
  have hInst := List.Nodup.of_append_left hEv
  have hSources := List.Nodup.of_map
    (fun q : ℕ × ℤ => (CommitSlot.instance_ 0 q.1, q.2)) hInst
  simpa [Midfall.Gen.ProtocolPlan.ofKey, Midfall.Gen.queryKeys] using hSources

/-- The opened fixed query keys of a key are distinct. -/
private theorem fixed_queryKeys_nodup {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    ((Midfall.Gen.queryKeys vk.cs.fixedQueries).filter
      (fun q => !vk.cs.hasSimpleSelectorCol q.1)).Nodup := by
  have hEv := hK.shape.trace.evals
  rw [Midfall.Gen.ProtocolPlan.evals] at hEv
  simp only [List.append_assoc] at hEv
  have hRest := List.Nodup.of_append_right hEv
  have hRest2 := List.Nodup.of_append_right hRest
  have hFix := List.Nodup.of_append_left hRest2
  have hSources := List.Nodup.of_map
    (fun q : ℕ × ℤ => (CommitSlot.fixed q.1, q.2)) hFix
  simpa [Midfall.Gen.ProtocolPlan.ofKey, Midfall.Gen.queryKeys] using hSources

/-- What a successful `Formulas.claimsOf` returns at one query-shape position. -/
private theorem claimsOf_getElem
    {vk : VerifyingKey (Fr p) G₁} {F : Features} {x : Fr p}
    {pr : Abs.Proof (Fr p) G₁} {linCom : G₁} {linEval : Fr p}
    {claims : List (Fr p × G₁ × Fr p)}
    (h : Formulas.claimsOf vk F x pr linCom linEval = some claims)
    {i : ℕ} {s : QueryShape}
    (hs : (queryShape vk F)[i]? = some s) :
    ∃ c, claims[i]? = some c ∧ c.1 = vk.domain.rotateOmega x s.2 ∧
      (match s.1 with
       | none => c.2.1 = linCom ∧ c.2.2 = linEval
       | some slot => Formulas.slotCommitment vk F pr slot = some c.2.1 ∧
                      Formulas.slotEval vk F pr.evals slot s.2 = some c.2.2) := by
  have hmap := mapM_option_get? (queryShape vk F) h
  obtain ⟨hlt, hsv⟩ := List.getElem?_eq_some_iff.mp hs
  have hshapei : (queryShape vk F)[i]'hlt = s := hsv
  have hget := hmap.2 i hlt
  rw [hshapei] at hget
  have hic : i < claims.length := by rw [← hmap.1]; exact hlt
  let c : Fr p × G₁ × Fr p := claims[i]'hic
  have hci : claims[i]? = some c := List.getElem?_eq_getElem hic
  rw [hci] at hget
  cases hss : s.1 with
  | none =>
      simp only [hss] at hget
      split_ifs at hget with hrot
      · simp only [Option.some.injEq] at hget
        have hce : c = (vk.domain.rotateOmega x s.2, linCom, linEval) := hget.symm
        refine ⟨c, hci, ?_, ?_⟩
        · rw [hce]
        · rw [hce]
          exact ⟨rfl, rfl⟩
  | some slot =>
      simp only [hss] at hget
      cases hcom : Formulas.slotCommitment vk F pr slot with
      | none =>
          rw [hcom] at hget
          simp at hget
      | some q =>
          rw [hcom] at hget
          cases hev : Formulas.slotEval vk F pr.evals slot s.2 with
          | none =>
              rw [hev] at hget
              simp at hget
          | some e =>
              rw [hev] at hget
              simp only [bind, Option.bind, pure, Option.some.injEq] at hget
              have hce : c = (vk.domain.rotateOmega x s.2, q, e) := hget.symm
              refine ⟨c, hci, ?_, ?_⟩
              · rw [hce]
              · simp only [hss]
                rw [hce]
                refine ⟨?_, ?_⟩
                · rw [hcom]
                · rw [hev]

/-- A true claim of the opening grouping at a shape entry carrying `slot` evaluates the slot's
    query polynomial at the rotated challenge. -/
private theorem shape_claim_eval
    (C : Circuit (Fr p)) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (ch : Challenges (Fr p)) (ids : List (Option ℕ × Fr p))
    (pr : Abs.Proof (Fr p) G₁) (polys : ℕ → Polynomial (Fr p))
    (claims : List (Fr p × G₁ × Fr p))
    (hClaims : Formulas.claimsOf vk F ch.x pr
      (linComOf vk ch pr ids) (linEvalOf ch ids) = some claims)
    (hEval : ∀ (k : ℕ) c, claims[k]? = some c →
      (queryPoly C F vk ch polys ids k).eval c.1 = c.2.2)
    {slot : CommitSlot} {rot : Rotation}
    (hmem : (some slot, rot) ∈ queryShape vk F) :
    ∃ (i : ℕ) (c : Fr p × G₁ × Fr p),
      claims[i]? = some c ∧
      c.1 = vk.domain.rotateOmega ch.x rot ∧
      Formulas.slotCommitment vk F pr slot = some c.2.1 ∧
      Formulas.slotEval vk F pr.evals slot rot = some c.2.2 ∧
      (polyAtSlot C vk polys slot).eval (vk.domain.rotateOmega ch.x rot) = c.2.2 := by
  obtain ⟨i, hi, hshape⟩ := List.mem_iff_getElem.mp hmem
  have hsopt : (queryShape vk F)[i]? = some (some slot, rot) := by
    rw [List.getElem?_eq_getElem hi, hshape]
  obtain ⟨c, hci, hpt, hprops⟩ := claimsOf_getElem hClaims hsopt
  simp only at hprops
  obtain ⟨hcom, hev⟩ := hprops
  have hq := hEval i c hci
  have hpoly : queryPoly C F vk ch polys ids i = polyAtSlot C vk polys slot := by
    simp only [queryPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hshape,
      Option.getD_some]
  rw [hpoly] at hq
  refine ⟨i, c, hci, hpt, hcom, hev, ?_⟩
  rw [← hpt]
  exact hq

/-- The rotated challenge point of the verifier is `env.ω ^ rot * x`. -/
private theorem rotateOmega_eq_mul {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (env : PolyEnv (Fr p)) (hω : env.ω = C.ω) (x : Fr p) (r : Rotation) :
    vk.domain.rotateOmega x r = env.ω ^ r.int * x := by
  have hdom := hK.domain
  have h1 : vk.domain.rotateOmega x r =
      vk.domain.rotateOmega x (Rotation.value r.int) := rfl
  rw [h1, rotateOmega_value_eq]
  unfold Formulas.omegaPow
  have hω0 : vk.domain.omega = env.ω := by
    rw [hdom.omega, ← hω]
  have hωi : vk.domain.omegaInv = env.ω⁻¹ := by
    rw [hdom.omegaInv, hω]
  rw [hω0, hωi]
  split_ifs with hz
  · have hcast : ((r.int.toNat : ℕ) : ℤ) = r.int := Int.toNat_of_nonneg hz
    conv_rhs => rw [← hcast, zpow_natCast]
    rw [mul_comm]
  · set n : ℕ := r.int.natAbs
    have hpow : env.ω⁻¹ ^ n = (env.ω ^ n)⁻¹ := by rw [inv_pow]
    rw [hpow]
    have hri : r.int = -((n : ℕ) : ℤ) := by
      dsimp [n]
      omega
    conv_rhs => rw [hri, zpow_neg, zpow_natCast]
    rw [mul_comm]

/-- The public-input instance column polynomial at the challenge is the verifier's Lagrange
    sum, when there are at most `n` public inputs and `x` is not a row of the domain. -/
private theorem instPoly_one_eval {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (inst : Array (Fr p)) (x : Fr p) (hinst : inst.size ≤ C.n)
    (hx : x ^ vk.n ≠ 1) :
    (instPoly C inst 1).eval x =
      ((List.range inst.size).map fun j =>
        inst.getD j 0 * Formulas.lag vk.domain x (j : Int)).sum := by
  have hω : IsPrimitiveRoot C.ω C.n := by
    simpa [Circuit.n] using hK.domain.primitive
  have hnC : 0 < C.n := Nat.two_pow_pos C.k
  have hvn : vk.n = C.n := by
    rw [VerifyingKey.n, hK.domain.rows]
    rfl
  have hx' : x ^ C.n ≠ 1 := by simpa [hvn] using hx
  have hdn : vk.domain.n = C.n := by
    rw [hK.domain.rows]
    rfl
  have hbary : ((2 ^ C.k : ℕ) : Fr p) = ((C.n : ℕ) : Fr p) := rfl
  unfold instPoly
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  have hsub : Finset.range inst.size ⊆ Finset.range C.n := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    exact lt_of_lt_of_le hi hinst
  have hstep1 : (∑ i ∈ Finset.range C.n,
      Polynomial.eval x (Polynomial.C (instCol inst 1 i) *
        Lagrange.basis (Finset.range C.n) (fun j => C.ω ^ j) i))
      = ∑ i ∈ Finset.range inst.size,
        inst.getD i 0 *
          (Lagrange.basis (Finset.range C.n) (fun j => C.ω ^ j) i).eval x := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hiS : i < inst.size := Finset.mem_range.mp hi
      simp [instCol, Polynomial.eval_mul]
    · intro i hi hni
      have hge : inst.size ≤ i := by
        rw [Finset.mem_range] at hni
        omega
      have hget : inst.getD i 0 = 0 := by
        rw [Array.getD_eq_getD_getElem?]
        have hnone : inst[i]? = none := (Array.getElem?_eq_none_iff).mpr hge
        simp [hnone]
      simp [instCol, hget]
  rw [hstep1]
  have hbasis : ∀ i, i < C.n →
      (Lagrange.basis (Finset.range C.n) (fun j => C.ω ^ j) i).eval x =
        Formulas.lag vk.domain x (i : Int) := by
    intro i hi
    rw [eval_basis_of_pow_ne_one hω hnC hi hx']
    unfold Formulas.lag Formulas.omegaPow
    have hdomω := hK.domain.omega
    have hdomωi := hK.domain.omegaInv
    have hdomb : vk.domain.barycentricWeight = ((2 ^ C.k : ℕ) : Fr p)⁻¹ :=
      hK.domain.bary
    simp only [hdn, hdomω, hdomωi, hdomb, Int.ofNat_nonneg, ite_true, Int.toNat_natCast]
    have hb : ((2 ^ C.k : ℕ) : Fr p) = ((C.n : ℕ) : Fr p) := hbary
    rw [hb]
    ring
  have hstep2 : (∑ i ∈ Finset.range inst.size,
      inst.getD i 0 *
        (Lagrange.basis (Finset.range C.n) (fun j => C.ω ^ j) i).eval x)
      = ∑ i ∈ Finset.range inst.size,
        inst.getD i 0 * Formulas.lag vk.domain x (i : Int) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiC : i < C.n := lt_of_lt_of_le (Finset.mem_range.mp hi) hinst
    rw [hbasis i hiC]
  rw [hstep2, Midfall.Security.Vanishing.sum_map_range]

/-- The advice-slot query polynomial is the advice column of the extracted environment. -/
private theorem polyAtSlot_advice_eq_env {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (chal inst : Array (Fr p)) (col : ℕ) :
    polyAtSlot C vk ρ.poly (CommitSlot.advice 0 col) =
      (extractEnv (P := P) C τ N ms ρ chal inst).advice col := by
  unfold polyAtSlot advicePolyOf extractEnv Circuit.polyEnv
  dsimp only
  rw [hK.cs]
  by_cases hc : col < C.cs.numAdviceColumns
  · cases hpos : advicePos C.cs col <;> simp [hc, hpos]
  · have hnone := advicePos_eq_none_of_le (cs := C.cs) (c := col) (Nat.le_of_not_lt hc)
    simp [hc, hnone]

/-- The zero instance column polynomial is zero. -/
private theorem instPoly_zero (C : Circuit (Fr p)) (inst : Array (Fr p)) :
    instPoly C inst 0 = 0 := by
  unfold instPoly
  rw [Lagrange.interpolate_apply]
  have hzero : ∀ i, instCol inst 0 i = 0 := by intro i; simp [instCol]
  simp [hzero]

/-- The evaluation point of a rotation on the environment's generator is the verifier's
    rotated point, used to read evaluations from claims. -/
private theorem eval_env_omega_rotate {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (env : PolyEnv (Fr p)) (hω : env.ω = C.ω) (x : Fr p) (r : Rotation) :
    (vk.domain.rotateOmega x r) = env.ω ^ r.int * x :=
  rotateOmega_eq_mul hK env hω x r

/-- A query's key pair. -/
private def queryKey (q : Column × Rotation) : ℕ × ℤ := (q.1.index, q.2.int)

private theorem beq_rotation_int_eq {r s : Rotation} (h : (r == s) = true) : r.int = s.int := by
  change (r.int == s.int) = true at h
  exact beq_iff_eq.mp h

/-- The `findIdx?` of a query with a non-repeated key is its position. -/
private theorem findIdx_eq_of_nodup_queryKey {qs : List (Column × Rotation)}
    (hnd : (qs.map queryKey).Nodup) {i : ℕ} (hi : i < qs.length)
    {col : ℕ} {rot : Rotation}
    (hcol : (qs[i]'hi).1.index = col) (hrot : (qs[i]'hi).2.int = rot.int)
    {j : ℕ} (hfind : qs.findIdx? (fun q => q.1.index == col && q.2 == rot) = some j) :
    j = i := by
  obtain ⟨hj, hpred, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  have hrotj : (qs[j]'hj).2.int = rot.int := beq_rotation_int_eq hpred.2
  have hkey : (qs.map queryKey)[j]'(by simpa using hj) =
      (qs.map queryKey)[i]'(by simpa using hi) := by
    simp only [List.getElem_map, queryKey]
    exact Prod.ext (hpred.1.trans hcol.symm) (hrotj.trans hrot.symm)
  exact (List.Nodup.getElem_inj_iff hnd (hi := by simpa using hj)
    (hj := by simpa using hi)).mp hkey

/-- Advice query-shape membership. -/
private theorem mem_queryShape_advice {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {q : Column × Rotation} (h : q ∈ vk.cs.adviceQueries.toList) :
    (some (CommitSlot.advice 0 q.1.index), q.2) ∈ queryShape vk F := by
  unfold queryShape
  simp only [List.mem_append]
  have hpart : (some (CommitSlot.advice 0 q.1.index), q.2) ∈
      vk.cs.adviceQueries.toList.map
        (fun q => (some (CommitSlot.advice 0 q.1.index), q.2)) :=
    List.mem_map.mpr ⟨q, h, rfl⟩
  tauto

/-- Fixed query-shape membership (non-simple selector queries only). -/
private theorem mem_queryShape_fixed {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {q : Column × Rotation} (h : q ∈ vk.cs.fixedQueries.toList)
    (hns : vk.cs.hasSimpleSelectorCol q.1.index = false) :
    (some (CommitSlot.fixed q.1.index), q.2) ∈ queryShape vk F := by
  unfold queryShape
  simp only [List.mem_append]
  have hfilt : q ∈ vk.cs.fixedQueries.toList.filter
      (fun q' => !vk.cs.hasSimpleSelectorCol q'.1.index) :=
    List.mem_filter.mpr ⟨h, by simp [hns]⟩
  have hpart : (some (CommitSlot.fixed q.1.index), q.2) ∈
      (vk.cs.fixedQueries.toList.filter
        (fun q' => !vk.cs.hasSimpleSelectorCol q'.1.index)).map
          (fun q => (some (CommitSlot.fixed q.1.index), q.2)) :=
    List.mem_map.mpr ⟨q, hfilt, rfl⟩
  tauto

/-- Committed instance query-shape membership. -/
private theorem mem_queryShape_instance {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {q : Column × Rotation} (h : q ∈ vk.cs.instanceQueries.toList)
    (hc : q.1.index < committedColumns F) :
    (some (CommitSlot.instance_ 0 q.1.index), q.2) ∈ queryShape vk F := by
  unfold queryShape
  simp only [List.mem_append]
  have hfilt : q ∈ vk.cs.instanceQueries.toList.filter
      (fun q' => decide (q'.1.index < committedColumns F)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hc⟩
  have hpart : (some (CommitSlot.instance_ 0 q.1.index), q.2) ∈
      (vk.cs.instanceQueries.toList.filter
        (fun q' => decide (q'.1.index < committedColumns F))).map
          (fun q => (some (CommitSlot.instance_ 0 q.1.index), q.2)) :=
    List.mem_map.mpr ⟨q, hfilt, rfl⟩
  tauto

/-- Trash query-shape membership. -/
private theorem mem_queryShape_trash {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {i : ℕ} (hi : i < vk.cs.trashcans.size) :
    (some (CommitSlot.trash 0 i), Rotation.cur) ∈ queryShape vk F := by
  unfold queryShape
  simp only [List.mem_append]
  have hrange : i ∈ List.range vk.cs.trashcans.size := List.mem_range.mpr hi
  have hpart : (some (CommitSlot.trash 0 i), Rotation.cur) ∈
      (List.range vk.cs.trashcans.size).map
        (fun i => (some (CommitSlot.trash 0 i), Rotation.cur)) :=
    List.mem_map.mpr ⟨i, hrange, rfl⟩
  tauto

/-- Sigma query-shape membership. -/
private theorem mem_queryShape_sigma {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {i : ℕ} (hi : i < vk.permutation.commitments.size) :
    (some (CommitSlot.sigma i), Rotation.cur) ∈ queryShape vk F := by
  unfold queryShape
  simp only [List.mem_append]
  have hrange : i ∈ List.range vk.permutation.commitments.size := List.mem_range.mpr hi
  have hpart : (some (CommitSlot.sigma i), Rotation.cur) ∈
      (List.range vk.permutation.commitments.size).map
        (fun i => (some (CommitSlot.sigma i), Rotation.cur)) :=
    List.mem_map.mpr ⟨i, hrange, rfl⟩
  tauto

private theorem rotateOmega_cur_eq (d : EvaluationDomain (Fr p)) (x : Fr p) :
    d.rotateOmega x Rotation.cur = x := by
  have h1 : d.rotateOmega x Rotation.cur =
      d.rotateOmega x (Rotation.value 0) := rfl
  rw [h1, rotateOmega_value_eq]
  simp [Formulas.omegaPow]

private theorem rotateOmega_next_eq {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (env : PolyEnv (Fr p)) (hω : env.ω = C.ω) (x : Fr p) :
    vk.domain.rotateOmega x Rotation.next = C.ω * x := by
  rw [rotateOmega_eq_mul hK env hω x Rotation.next]
  rw [show Rotation.next.int = (1 : ℤ) from rfl, zpow_one, hω]

private theorem rotateOmega_last_eq {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (env : PolyEnv (Fr p)) (hω : env.ω = C.ω) (x : Fr p) :
    vk.domain.rotateOmega x
      (Rotation.value (Permutation.negI32 (Permutation.asI32 (blinding vk + 1)))) =
      C.ω⁻¹ ^ (C.blinding + 1) * x := by
  have hbl : blinding vk = C.blinding := by
    obtain ⟨b, hbf, -⟩ := hK.shape.blinding
    unfold blinding Circuit.blinding
    rw [← hK.cs, hbf]
  have hli : Permutation.negI32 (Permutation.asI32 (blinding vk + 1)) =
      -((blinding vk + 1 : ℕ) : ℤ) :=
    Midfall.Proofs.Algebra.Stages.lastRow_int (Midfall.Proofs.blinding_le vk)
  rw [hli, hbl]
  rw [rotateOmega_eq_mul hK env hω x
    (Rotation.value (-((C.blinding + 1 : ℕ) : ℤ)))]
  have hcast : (-((C.blinding + 1 : ℕ) : ℤ)) = -(((C.blinding + 1 : ℕ) : ℤ)) := rfl
  have hneg : (Rotation.value (-((C.blinding + 1 : ℕ) : ℤ))).int =
      -(((C.blinding + 1 : ℕ)) : ℤ) := rfl
  rw [hneg]
  have hωi : env.ω⁻¹ = C.ω⁻¹ := by rw [hω]
  rw [zpow_neg, zpow_natCast, inv_pow, hω]

/-- Membership of the current pose of a permutation product in `permShape`. -/
private theorem permShape_mem_cur (k b i : ℕ) (hi : i < k) :
    (some (CommitSlot.permProduct 0 i), Rotation.cur) ∈ permShape k b := by
  unfold permShape
  simp only [List.mem_append]
  left
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp

private theorem permShape_mem_next (k b i : ℕ) (hi : i < k) :
    (some (CommitSlot.permProduct 0 i), Rotation.next) ∈ permShape k b := by
  unfold permShape
  simp only [List.mem_append]
  left
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp

private theorem permShape_mem_last (k b i : ℕ) (hi : i + 1 < k) :
    (some (CommitSlot.permProduct 0 i),
      Rotation.value (Permutation.negI32 (Permutation.asI32 (b + 1)))) ∈ permShape k b := by
  unfold permShape
  simp only [List.mem_append]
  right
  refine List.mem_map.mpr ⟨i, ?_, rfl⟩
  rw [List.mem_iff_getElem]
  refine ⟨k - 2 - i, ?_, ?_⟩
  · simp only [List.length_drop, List.length_reverse, List.length_range]
    omega
  · rw [List.getElem_drop]
    have hrev : 1 + (k - 2 - i) < ((List.range k).reverse).length := by
      simp only [List.length_reverse, List.length_range]
      omega
    rw [List.getElem_reverse]
    simp only [List.length_range]
    simp only [List.getElem_range]
    omega

/-- Membership of a lookup query in `queryShape` once its pair is in the zip of lookup indices
    and helper counts. -/
private theorem mem_queryShape_of_zip_lookup {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {l n : ℕ} (hzip : (l, n) ∈ (List.range vk.cs.lookups.size).zip (helperCounts vk))
    {x : QueryShape} (hx : x ∈ lookupShape l n) :
    x ∈ queryShape vk F := by
  unfold queryShape
  simp only [List.mem_append]
  have hpart : x ∈ ((List.range vk.cs.lookups.size).zip (helperCounts vk)).flatMap
      (fun e => lookupShape e.1 e.2) :=
    List.mem_flatMap.mpr ⟨(l, n), hzip, hx⟩
  tauto

/-- **Sigma evaluations from true claims.**  Each sigma slot query gives the value of
    `C.sigmaPoly j` at the challenge. -/
private theorem sigma_eval_of_claims
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} {pr : Abs.Proof (Fr p) G₁}
    {ch : Challenges (Fr p)} {ids : List (Option ℕ × Fr p)}
    {ms : List (Msg (Fr p) G₁)} {ρ : Reps (P := P) τ N ms}
    {claims : List (Fr p × G₁ × Fr p)}
    (hK : KeyOf (P := P) C F τ N vk)
    (hClaims : Formulas.claimsOf vk F ch.x pr
      (linComOf vk ch pr ids) (linEvalOf ch ids) = some claims)
    (hEval : ∀ (k : ℕ) c, claims[k]? = some c →
      (queryPoly C F vk ch ρ.poly ids k).eval c.1 = c.2.2) :
    ∀ j < C.cs.permutation.columns.size,
      (Formulas.splitEvals vk F pr.evals).sigma.getD j 0 =
        (C.sigmaPoly j).eval ch.x := by
  intro j hj
  have hcols : vk.permutation.commitments.size = C.cs.permutation.columns.size := by
    have := hK.shape.trace.counts.2.1
    rwa [hK.cs] at this
  have hjv : j < vk.permutation.commitments.size := by rw [hcols]; exact hj
  obtain ⟨i, c, hci, hpt, hcom, hev, hp⟩ :=
    shape_claim_eval C F vk ch ids pr ρ.poly claims hClaims hEval
      (mem_queryShape_sigma (vk := vk) (F := F) hjv)
  have hsig : (Formulas.splitEvals vk F pr.evals).sigma[j]? = some c.2.2 := by
    simp only [Formulas.slotEval] at hev
    simp at hev
    exact hev.2
  simp only [polyAtSlot, rotateOmega_cur_eq] at hp
  have hget : (Formulas.splitEvals vk F pr.evals).sigma.getD j 0 = c.2.2 := by
    rw [List.getD_eq_getElem?_getD, hsig, Option.getD_some]
  rw [hget]
  exact hp.symm

/-- **Trash evaluations from true claims.** -/
private theorem trash_eval_of_claims
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} {pr : Abs.Proof (Fr p) G₁}
    {ch : Challenges (Fr p)} {ids : List (Option ℕ × Fr p)}
    {ms : List (Msg (Fr p) G₁)} {ρ : Reps (P := P) τ N ms}
    {claims : List (Fr p × G₁ × Fr p)}
    (hK : KeyOf (P := P) C F τ N vk)
    (hClaims : Formulas.claimsOf vk F ch.x pr
      (linComOf vk ch pr ids) (linEvalOf ch ids) = some claims)
    (hEval : ∀ (k : ℕ) c, claims[k]? = some c →
      (queryPoly C F vk ch ρ.poly ids k).eval c.1 = c.2.2) :
    ∀ i < C.cs.trashcans.size,
      (Formulas.splitEvals vk F pr.evals).trash.getD i 0 =
        (ρ.poly (idxTrashC C i)).eval ch.x := by
  intro i hi
  have hiv : i < vk.cs.trashcans.size := by rwa [hK.cs]
  obtain ⟨k, c, hci, hpt, hcom, hev, hp⟩ :=
    shape_claim_eval C F vk ch ids pr ρ.poly claims hClaims hEval
      (mem_queryShape_trash (vk := vk) (F := F) hiv)
  have htr : (Formulas.splitEvals vk F pr.evals).trash[i]? = some c.2.2 := by
    simp only [Formulas.slotEval] at hev
    simp at hev
    exact hev.2
  simp only [polyAtSlot, rotateOmega_cur_eq] at hp
  have hget : (Formulas.splitEvals vk F pr.evals).trash.getD i 0 = c.2.2 := by
    rw [List.getD_eq_getElem?_getD, htr, Option.getD_some]
  rw [hget]
  exact hp.symm

private theorem rotateOmega_next_of_key {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) (x : Fr p) :
    vk.domain.rotateOmega x Rotation.next = C.ω * x := by
  have h1 : vk.domain.rotateOmega x Rotation.next =
      vk.domain.rotateOmega x (Rotation.value 1) := rfl
  rw [h1, rotateOmega_value_eq]
  simp [Formulas.omegaPow, hK.domain.omega, mul_comm]

private theorem rotateOmega_last_of_key {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) (x : Fr p) :
    vk.domain.rotateOmega x
      (Rotation.value (Permutation.negI32 (Permutation.asI32 (blinding vk + 1)))) =
      C.ω⁻¹ ^ (C.blinding + 1) * x := by
  have hbl : blinding vk = C.blinding := by
    obtain ⟨b, hbf, -⟩ := hK.shape.blinding
    unfold blinding Circuit.blinding
    rw [← hK.cs, hbf]
  have hli : Permutation.negI32 (Permutation.asI32 (blinding vk + 1)) =
      -((blinding vk + 1 : ℕ) : ℤ) :=
    Midfall.Proofs.Algebra.Stages.lastRow_int (Midfall.Proofs.blinding_le vk)
  rw [hli, hbl, rotateOmega_value_eq]
  unfold Formulas.omegaPow
  have hneg : ¬ (0 : ℤ) ≤ -((C.blinding + 1 : ℕ) : ℤ) := by omega
  have habs : (-((C.blinding + 1 : ℕ) : ℤ)).natAbs = C.blinding + 1 := by omega
  rw [if_neg hneg, habs]
  have hωi : vk.domain.omegaInv = C.ω⁻¹ := hK.domain.omegaInv
  rw [hωi, mul_comm]

private theorem mem_queryShape_of_mem_permShape {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {x : QueryShape} (h : x ∈ permShape (permSets vk) (blinding vk)) :
    x ∈ queryShape vk F := by
  unfold queryShape
  simp only [List.mem_append]
  tauto

private theorem perm_eval_of_claims
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} {pr : Abs.Proof (Fr p) G₁}
    {ch : Challenges (Fr p)} {ids : List (Option ℕ × Fr p)}
    {ms : List (Msg (Fr p) G₁)} {ρ : Reps (P := P) τ N ms}
    {claims : List (Fr p × G₁ × Fr p)}
    (hK : KeyOf (P := P) C F τ N vk)
    (hClaims : Formulas.claimsOf vk F ch.x pr
      (linComOf vk ch pr ids) (linEvalOf ch ids) = some claims)
    (hEval : ∀ (k : ℕ) c, claims[k]? = some c →
      (queryPoly C F vk ch ρ.poly ids k).eval c.1 = c.2.2) :
    ∀ i < permSetsC C,
      (Formulas.splitEvals vk F pr.evals).perm.getD (3 * i) 0 =
        (ρ.poly (idxPermProdC C i)).eval ch.x ∧
      (Formulas.splitEvals vk F pr.evals).perm.getD (3 * i + 1) 0 =
        (ρ.poly (idxPermProdC C i)).eval (C.ω * ch.x) ∧
      (i + 1 < permSetsC C →
        (Formulas.splitEvals vk F pr.evals).perm.getD (3 * i + 2) 0 =
          (ρ.poly (idxPermProdC C i)).eval
            (C.ω⁻¹ ^ (C.blinding + 1) * ch.x)) := by
  have hdegC : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hK.cs, hK.degree]
  have hpermSets : permSetsC C = permSets vk := by
    unfold permSetsC permSets Permutation.numChunksOf
    rw [← hK.cs, hdegC]
  intro i hi
  have hi_vk : i < permSets vk := by rw [← hpermSets]; exact hi
  -- current rotation
  obtain ⟨ic, cc, hcic, hptc, hcomc, hevc, hpc⟩ :=
    shape_claim_eval C F vk ch ids pr ρ.poly claims hClaims hEval
      (mem_queryShape_of_mem_permShape (permShape_mem_cur (permSets vk) (blinding vk) i hi_vk))
  have hgetc : (Formulas.splitEvals vk F pr.evals).perm.getD (3 * i) 0 = cc.2.2 := by
    have hsome : (Formulas.splitEvals vk F pr.evals).perm[3 * i]? = some cc.2.2 := by
      have hcur : (Rotation.cur == Rotation.cur) = true := by decide
      simpa [Formulas.slotEval, hcur] using hevc
    rw [List.getD_eq_getElem?_getD, hsome, Option.getD_some]
  have hpc' : (ρ.poly (idxPermProdC C i)).eval ch.x = cc.2.2 := by
    simpa [polyAtSlot, rotateOmega_cur_eq] using hpc
  refine ⟨?_, ?_, ?_⟩
  · rw [hgetc]
    exact hpc'.symm
  · -- next rotation
    obtain ⟨inxt, cn, hcin, hptn, hcomn, hevn, hpn⟩ :=
      shape_claim_eval C F vk ch ids pr ρ.poly claims hClaims hEval
        (mem_queryShape_of_mem_permShape
          (permShape_mem_next (permSets vk) (blinding vk) i hi_vk))
    have hgetn : (Formulas.splitEvals vk F pr.evals).perm.getD (3 * i + 1) 0 =
        cn.2.2 := by
      have hsome : (Formulas.splitEvals vk F pr.evals).perm[3 * i + 1]? = some cn.2.2 := by
        have hnc : (Rotation.next == Rotation.cur) = false := by decide
        have hn : (Rotation.next == Rotation.next) = true := by decide
        simpa [Formulas.slotEval, hnc, hn] using hevn
      rw [List.getD_eq_getElem?_getD, hsome, Option.getD_some]
    have hpn' : (ρ.poly (idxPermProdC C i)).eval (C.ω * ch.x) = cn.2.2 := by
      rw [← rotateOmega_next_of_key hK ch.x]
      simpa [polyAtSlot] using hpn
    rw [hgetn]
    exact hpn'.symm
  · intro hilast
    have hilast_vk : i + 1 < permSets vk := by rw [← hpermSets]; exact hilast
    obtain ⟨il, cl, hcil, hptl, hcoml, hevl, hpl⟩ :=
      shape_claim_eval C F vk ch ids pr ρ.poly claims hClaims hEval
        (mem_queryShape_of_mem_permShape
          (permShape_mem_last (permSets vk) (blinding vk) i hilast_vk))
    have hgetl : (Formulas.splitEvals vk F pr.evals).perm.getD (3 * i + 2) 0 =
        cl.2.2 := by
      have hsome : (Formulas.splitEvals vk F pr.evals).perm[3 * i + 2]? =
          some cl.2.2 := by
        let rv : Rotation :=
          Rotation.value (Permutation.negI32 (Permutation.asI32 (blinding vk + 1)))
        have hli := Midfall.Proofs.Algebra.Stages.lastRow_int
          (Midfall.Proofs.blinding_le vk)
        have hrv_int : rv.int = -((blinding vk + 1 : ℕ) : ℤ) := hli
        have hnc : (rv == Rotation.cur) = false := by
          cases hb : (rv == Rotation.cur)
          · rfl
          · have h := beq_rotation_int_eq hb
            have h0 : Rotation.cur.int = 0 := rfl
            rw [hrv_int, h0] at h
            omega
        have hnn : (rv == Rotation.next) = false := by
          cases hb : (rv == Rotation.next)
          · rfl
          · have h := beq_rotation_int_eq hb
            have h1 : Rotation.next.int = 1 := rfl
            rw [hrv_int, h1] at h
            omega
        have hself : (rv == rv) = true := by
          cases rv with
          | cur => rfl
          | next => rfl
          | prev => rfl
          | value v =>
              show (v == v) = true
              exact beq_self_eq_true v
        have hself2 : (rv == Rotation.value
            (Permutation.negI32 (Permutation.asI32 (blinding vk + 1)))) = true := by
          have hrv : rv = Rotation.value
              (Permutation.negI32 (Permutation.asI32 (blinding vk + 1))) := rfl
          rw [← hrv]
          exact hself
        have hsim := hevl
        change Formulas.slotEval vk F pr.evals (.permProduct 0 i) rv = some cl.2.2 at hsim
        rw [Formulas.slotEval] at hsim
        simp [hself2, hnc, hnn, hilast_vk] at hsim
        exact hsim
      rw [List.getD_eq_getElem?_getD, hsome, Option.getD_some]
    have hpl' : (ρ.poly (idxPermProdC C i)).eval
        (C.ω⁻¹ ^ (C.blinding + 1) * ch.x) = cl.2.2 := by
      rw [← rotateOmega_last_of_key hK ch.x]
      simpa [polyAtSlot] using hpl
    rw [hgetl]
    exact hpl'.symm

/-- Length of `Formulas.cut`. -/
private theorem cut_length' {α : Type} : ∀ (ks : List ℕ) (l : List α),
    (Formulas.cut ks l).length = ks.length
  | [], _ => rfl
  | k :: ks, l => by
    simp [Formulas.cut, cut_length' ks]

/-- The helper list of one lookup in `splitEvals` has at most as many entries as the key's
    helper count for that lookup. -/
private theorem splitEvals_lookup_helper_length_le (vk : VerifyingKey (Fr p) G₁)
    (F : Features) (evals : List (Fr p)) {l : ℕ}
    (hl : l < (Formulas.splitEvals vk F evals).lookups.length) :
    ((Formulas.splitEvals vk F evals).lookups[l]'hl).2.1.length ≤
      (helperCounts vk).getD l 0 := by
  have hhc_len : (helperCounts vk).length = vk.cs.lookups.size := by
    simp [helperCounts]
  have hl_lookups : l < vk.cs.lookups.size := by
    rw [← splitEvals_lookups_length vk F evals]
    exact hl
  have hl_hc : l < (helperCounts vk).length := by rw [hhc_len]; exact hl_lookups
  rw [getD_eq_getElem_list hl_hc]
  let hc := helperCounts vk
  let e1 := List.drop (committedInstanceEvals vk F + vk.cs.adviceQueries.size +
      fixedEvals vk + vk.permutation.commitments.size + permEvals (permSets vk)) evals
  let lk := Formulas.cut (hc.map (· + 3)) e1
  have hlookups : (Formulas.splitEvals vk F evals).lookups =
      (hc.zip lk).map (fun x : ℕ × List (Fr p) =>
        (x.2.getD 0 0, (x.2.drop 1).take x.1, x.2.getD (x.1 + 1) 0,
          x.2.getD (x.1 + 2) 0)) := rfl
  have hl_map : l < ((hc.zip lk).map (fun x : ℕ × List (Fr p) =>
      (x.2.getD 0 0, (x.2.drop 1).take x.1, x.2.getD (x.1 + 1) 0,
        x.2.getD (x.1 + 2) 0))).length := by
    simpa [hlookups] using hl
  have hlk_len : lk.length = hc.length := by
    simp [lk, cut_length', hc]
  have hget_eq : (Formulas.splitEvals vk F evals).lookups[l]'hl =
      ((hc.zip lk).map (fun x : ℕ × List (Fr p) =>
        (x.2.getD 0 0, (x.2.drop 1).take x.1, x.2.getD (x.1 + 1) 0,
          x.2.getD (x.1 + 2) 0)))[l]'hl_map := by
    have h2 := List.getElem?_eq_getElem hl_map
    have h1 : ((hc.zip lk).map (fun x : ℕ × List (Fr p) =>
        (x.2.getD 0 0, (x.2.drop 1).take x.1, x.2.getD (x.1 + 1) 0,
          x.2.getD (x.1 + 2) 0)))[l]? =
        some ((Formulas.splitEvals vk F evals).lookups[l]'hl) := by
      rw [← hlookups]
      exact List.getElem?_eq_getElem hl
    exact Option.some.inj (h1.symm.trans h2)
  rw [hget_eq, List.getElem_map]
  dsimp only
  rw [show (hc.zip lk)[l]'(by simpa [List.length_map] using hl_map) =
      (hc[l]'hl_hc, lk[l]'(by rw [hlk_len]; exact hl_hc)) from List.getElem_zip]
  rw [List.length_take]
  exact Nat.min_le_left _ _

/-- **Lookup evaluations from true claims.**  The multiplicity, helper and accumulator
    evaluations of each lookup in `splitEvals` are the values of their message polynomials. -/
private theorem lookup_eval_of_claims
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} {pr : Abs.Proof (Fr p) G₁}
    {ch : Challenges (Fr p)} {ids : List (Option ℕ × Fr p)}
    {ms : List (Msg (Fr p) G₁)} {ρ : Reps (P := P) τ N ms}
    {claims : List (Fr p × G₁ × Fr p)}
    (hK : KeyOf (P := P) C F τ N vk)
    (hClaims : Formulas.claimsOf vk F ch.x pr
      (linComOf vk ch pr ids) (linEvalOf ch ids) = some claims)
    (hEval : ∀ (k : ℕ) c, claims[k]? = some c →
      (queryPoly C F vk ch ρ.poly ids k).eval c.1 = c.2.2) :
    ∀ (l : Fin C.cs.lookups.size) (cl : LogupChunkedArgument (Fr p)),
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok cl →
        let L := C.cs.lookups[l.1]'l.2
        let ev := (Formulas.splitEvals vk F pr.evals).lookups.getD l.1 (0, [], 0, 0)
        let Z := ρ.poly (idxLookupAccC C l.1)
        let m := ρ.poly (idxLookupMC C l.1)
        let hs := List.ofFn fun j : Fin cl.numChunks => ρ.poly (idxLookupHelperC C l.1 j.1)
        ev.1 = m.eval ch.x ∧ ev.2.1 = hs.map (eval ch.x) ∧
          ev.2.2.1 = Z.eval ch.x ∧
          ev.2.2.2 = (Z.comp (Polynomial.C C.ω * Polynomial.X)).eval ch.x := by
  have hdegC : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hK.cs, hK.degree]
  intro l cl hck
  set e := Formulas.splitEvals vk F pr.evals with he
  dsimp only
  -- identify the key's lookup and helper count
  let lv : Fin vk.cs.lookups.size := ⟨l.1, by rw [hK.cs]; exact l.2⟩
  let Lv : LogupBatchedArgument (Fr p) := vk.cs.lookups[lv.1]'lv.2
  have hLv_eq : Lv = C.cs.lookups[l.1]'l.2 := by
    simp [Lv, lv, hK.cs]
  have hckv : Lv.chunkByDegree vk.csDegree = .ok cl := by
    rw [hLv_eq, ← hdegC]
    exact hck
  have hhc_len : (helperCounts vk).length = vk.cs.lookups.size := by
    simp [helperCounts]
  have hlv_lt : l.1 < (helperCounts vk).length := by
    rw [hhc_len]; exact lv.2
  let n : ℕ := (helperCounts vk)[l.1]'hlv_lt
  have hn : n = cl.numChunks := by
    have hval : n = helperCount vk.csDegree Lv := by
      simp only [n, helperCounts, List.getElem_map]
      rw [Array.getElem_toList]
    rw [hval]
    unfold helperCount
    rw [hckv]
  have hzip : (l.1, n) ∈ (List.range vk.cs.lookups.size).zip (helperCounts vk) := by
    rw [List.mem_iff_getElem]
    refine ⟨l.1, ?_, ?_⟩
    · rw [List.length_zip, List.length_range, hhc_len]
      exact lt_min lv.2 lv.2
    · rw [List.getElem_zip]
      simp only [List.getElem_range]
      rfl
  have hcur : (Rotation.cur == Rotation.cur) = true := by decide
  -- membership of the lookup's query shapes
  have memM : (some (CommitSlot.lookupM 0 l.1), Rotation.cur) ∈ queryShape vk F :=
    mem_queryShape_of_zip_lookup hzip (by simp [lookupShape])
  have memAccCur : (some (CommitSlot.lookupAcc 0 l.1), Rotation.cur) ∈ queryShape vk F :=
    mem_queryShape_of_zip_lookup hzip (by simp [lookupShape])
  have memAccNext : (some (CommitSlot.lookupAcc 0 l.1), Rotation.next) ∈ queryShape vk F :=
    mem_queryShape_of_zip_lookup hzip (by simp [lookupShape])
  have memH : ∀ j, j < cl.numChunks →
      (some (CommitSlot.lookupHelper 0 l.1 j), Rotation.cur) ∈ queryShape vk F := by
    intro j hj
    apply mem_queryShape_of_zip_lookup hzip
    unfold lookupShape
    simp only [List.mem_append]
    left; right
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by rw [hn]; exact hj), rfl⟩
  -- multiplicity
  obtain ⟨iM, cM, hciM, hptM, hcomM, hevM, hpM⟩ :=
    shape_claim_eval C F vk ch ids pr ρ.poly claims hClaims hEval memM
  have hnegM : ¬ (((0 : ℕ) ≠ 0) ∨ ((Rotation.cur == Rotation.cur) = false)) := by
    simp [hcur]
  have hexists : ∃ ev, e.lookups[l.1]? = some ev := by
    have hsim := hevM
    simp only [Formulas.slotEval] at hsim
    rw [if_neg hnegM] at hsim
    cases hl : e.lookups[l.1]? with
    | none => rw [hl] at hsim; simp at hsim
    | some ev => exact ⟨ev, rfl⟩
  obtain ⟨ev, hlookup⟩ := hexists
  have hMval : ev.1 = cM.2.2 := by
    have hsim := hevM
    simp only [Formulas.slotEval] at hsim
    rw [if_neg hnegM, hlookup] at hsim
    simp only [Option.map_some] at hsim
    exact Option.some.inj hsim
  simp [polyAtSlot, rotateOmega_cur_eq] at hpM
  have hM_eval : ev.1 = (ρ.poly (idxLookupMC C l.1)).eval ch.x := by
    rw [hMval, ← hpM]
  -- helper evaluations
  have hpoint : ∀ j (hj : j < cl.numChunks),
      ev.2.1[j]? = some ((ρ.poly (idxLookupHelperC C l.1 j)).eval ch.x) := by
    intro j hj
    obtain ⟨iH, cH, hciH, hptH, hcomH, hevH, hpH⟩ :=
      shape_claim_eval C F vk ch ids pr ρ.poly claims hClaims hEval (memH j hj)
    have hsim := hevH
    simp only [Formulas.slotEval] at hsim
    rw [if_neg hnegM, hlookup] at hsim
    simp only [Option.bind_some] at hsim
    simp [polyAtSlot, rotateOmega_cur_eq] at hpH
    have hvalH : ev.2.1[j]? = some cH.2.2 := hsim
    rw [hvalH, ← hpH]
  have hlen_upper : ev.2.1.length ≤ cl.numChunks := by
    have hl_look : l.1 < e.lookups.length := (List.getElem?_eq_some_iff.mp hlookup).1
    have hupper := splitEvals_lookup_helper_length_le vk F pr.evals hl_look
    have hev_eq : (Formulas.splitEvals vk F pr.evals).lookups[l.1]'hl_look = ev :=
      (List.getElem?_eq_some_iff.mp hlookup).2
    have hgetd : (helperCounts vk).getD l.1 0 = cl.numChunks := by
      rw [getD_eq_getElem_list hlv_lt]
      exact hn
    rw [hev_eq, hgetd] at hupper
    exact hupper
  have hlen_lower : cl.numChunks ≤ ev.2.1.length := by
    by_contra hlt
    have hlt' : ev.2.1.length < cl.numChunks := by omega
    have hsome := hpoint ev.2.1.length hlt'
    rw [List.getElem?_eq_none_iff.mpr (le_refl ev.2.1.length)] at hsome
    cases hsome
  have hlen_eq : ev.2.1.length = cl.numChunks := le_antisymm hlen_upper hlen_lower
  have hhelpers : ev.2.1 =
      (List.ofFn fun j : Fin cl.numChunks => ρ.poly (idxLookupHelperC C l.1 j.1)).map
        (eval ch.x) := by
    apply List.ext_getElem
    · simp [hlen_eq]
    · intro j hj1 hj2
      have hj : j < cl.numChunks := by simpa [hlen_eq] using hj1
      have hsome := hpoint j hj
      have hget : ev.2.1[j]'hj1 = (ρ.poly (idxLookupHelperC C l.1 j)).eval ch.x := by
        rw [List.getElem?_eq_getElem hj1] at hsome
        exact Option.some.inj hsome
      rw [hget]
      simp only [List.getElem_map, List.getElem_ofFn]
  -- accumulator at x
  obtain ⟨iZ, cZ, hciZ, hptZ, hcomZ, hevZ, hpZ⟩ :=
    shape_claim_eval C F vk ch ids pr ρ.poly claims hClaims hEval memAccCur
  have hnz : ¬ ((0 : ℕ) ≠ 0) := by simp
  have hZval : ev.2.2.1 = cZ.2.2 := by
    have hsim := hevZ
    simp only [Formulas.slotEval] at hsim
    rw [if_neg hnz, if_pos hcur, hlookup] at hsim
    simp only [Option.map_some] at hsim
    exact Option.some.inj hsim
  simp [polyAtSlot, rotateOmega_cur_eq] at hpZ
  have hZ_eval : ev.2.2.1 = (ρ.poly (idxLookupAccC C l.1)).eval ch.x := by
    rw [hZval, ← hpZ]
  -- accumulator at ω x
  obtain ⟨iN, cN, hciN, hptN, hcomN, hevN, hpN⟩ :=
    shape_claim_eval C F vk ch ids pr ρ.poly claims hClaims hEval memAccNext
  have hNval : ev.2.2.2 = cN.2.2 := by
    have hnc : (Rotation.next == Rotation.cur) = false := by decide
    have hnxt : (Rotation.next == Rotation.next) = true := by decide
    have hnc' : ¬ ((Rotation.next == Rotation.cur) = true) := by simp [hnc]
    have hsim := hevN
    simp only [Formulas.slotEval] at hsim
    rw [if_neg hnz, if_neg hnc', if_pos hnxt, hlookup] at hsim
    simp only [Option.map_some] at hsim
    exact Option.some.inj hsim
  simp only [polyAtSlot] at hpN
  rw [rotateOmega_next_of_key hK ch.x] at hpN
  have hcomp : ((ρ.poly (idxLookupAccC C l.1)).comp
      (Polynomial.C C.ω * Polynomial.X)).eval ch.x =
      (ρ.poly (idxLookupAccC C l.1)).eval (C.ω * ch.x) := by
    rw [Polynomial.eval_comp]
    simp
  have hN_eval : ev.2.2.2 =
      ((ρ.poly (idxLookupAccC C l.1)).comp (Polynomial.C C.ω * Polynomial.X)).eval ch.x := by
    rw [hNval, hcomp]
    exact hpN.symm
  -- assemble, replacing the table lookup by `ev`
  have hgetev : e.lookups.getD l.1 (0, [], 0, 0) = ev := by
    rw [List.getD_eq_getElem?_getD, hlookup, Option.getD_some]
  -- the goal's lets are definitionally expanded; rewrite the lookup
  change (e.lookups.getD l.1 (0, [], 0, 0)).1 =
      (ρ.poly (idxLookupMC C l.1)).eval ch.x ∧
    (e.lookups.getD l.1 (0, [], 0, 0)).2.1 =
      (List.ofFn fun j : Fin cl.numChunks =>
        ρ.poly (idxLookupHelperC C l.1 j.1)).map (eval ch.x) ∧
    (e.lookups.getD l.1 (0, [], 0, 0)).2.2.1 =
      (ρ.poly (idxLookupAccC C l.1)).eval ch.x ∧
    (e.lookups.getD l.1 (0, [], 0, 0)).2.2.2 =
      ((ρ.poly (idxLookupAccC C l.1)).comp (Polynomial.C C.ω * Polynomial.X)).eval ch.x
  rw [hgetev]
  exact ⟨hM_eval, hhelpers, hZ_eval, hN_eval⟩

/-- Distinct positions with the same mapped key that both pass a filter contradict the
    distinctness of the filtered mapped list. -/
private theorem eq_index_of_nodup_filter_map {α β : Type} {l : List α} {p : α → Bool}
    {f : α → β} (h : ((l.filter p).map f).Nodup) :
    ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      p (l[i]'hi) = true → p (l[j]'hj) = true →
      f (l[i]'hi) = f (l[j]'hj) → i = j := by
  induction l with
  | nil => intro i j hi; simp at hi
  | cons x xs ih =>
      intro i j hi hj hpi hpj hf
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j =>
              have hj' : j < xs.length := by simpa using hj
              have hpj' : p (xs[j]'hj') = true := by simpa using hpj
              have hfilter : ((x :: xs).filter p) = x :: xs.filter p :=
                List.filter_cons_of_pos hpi
              rw [hfilter, List.map_cons] at h
              have hnot : f x ∉ (xs.filter p).map f := (List.nodup_cons.mp h).1
              apply False.elim
              apply hnot
              have hxmem : xs[j]'hj' ∈ xs.filter p :=
                List.mem_filter.mpr ⟨List.getElem_mem hj', hpj'⟩
              have hmapmem : f (xs[j]'hj') ∈ (xs.filter p).map f :=
                List.mem_map.mpr ⟨xs[j]'hj', hxmem, rfl⟩
              have hfx : f x = f (xs[j]'hj') := by simpa using hf
              rwa [hfx]
      | succ i =>
          cases j with
          | zero =>
              have hi' : i < xs.length := by simpa using hi
              have hpi' : p (xs[i]'hi') = true := by simpa using hpi
              have hfilter : ((x :: xs).filter p) = x :: xs.filter p :=
                List.filter_cons_of_pos hpj
              rw [hfilter, List.map_cons] at h
              have hnot : f x ∉ (xs.filter p).map f := (List.nodup_cons.mp h).1
              apply False.elim
              apply hnot
              have hxmem : xs[i]'hi' ∈ xs.filter p :=
                List.mem_filter.mpr ⟨List.getElem_mem hi', hpi'⟩
              have hmapmem : f (xs[i]'hi') ∈ (xs.filter p).map f :=
                List.mem_map.mpr ⟨xs[i]'hi', hxmem, rfl⟩
              have hfx : f x = f (xs[i]'hi') := by simpa using hf.symm
              rwa [hfx]
          | succ j =>
              have hi' : i < xs.length := by simpa using hi
              have hj' : j < xs.length := by simpa using hj
              have hpi' : p (xs[i]'hi') = true := by simpa using hpi
              have hpj' : p (xs[j]'hj') = true := by simpa using hpj
              have hf' : f (xs[i]'hi') = f (xs[j]'hj') := by simpa using hf
              have htail : ((xs.filter p).map f).Nodup := by
                cases hpx : p x with
                | false =>
                    have hfilt : (x :: xs).filter p = xs.filter p :=
                      List.filter_cons_of_neg (by simp [hpx])
                    rwa [hfilt] at h
                | true =>
                    have hfilt : (x :: xs).filter p = x :: (xs.filter p) :=
                      List.filter_cons_of_pos hpx
                    rw [hfilt, List.map_cons] at h
                    exact (List.nodup_cons.mp h).2
              have hij := ih htail hi' hj' hpi' hpj' hf'
              simpa using hij

/-- The entries of `fixedEvalsOf.go` for simple-selector queries are `1`. -/
private theorem fixedEvalsOf_go_getD_simple (cs : ConstraintSystem (Fr p))
    (qs : List (Column × Rotation)) (read : List (Fr p)) :
    ∀ (i : ℕ) (hi : i < qs.length),
      cs.hasSimpleSelectorCol (qs[i]'hi).1.index = true →
      (Formulas.fixedEvalsOf.go cs qs read).getD i 0 = 1 := by
  induction qs generalizing read with
  | nil => intro i hi; simp at hi
  | cons q qs ih =>
      intro i hi hsimple
      cases i with
      | zero =>
          have hq : cs.hasSimpleSelectorCol q.1.index = true := by simpa using hsimple
          unfold Formulas.fixedEvalsOf.go
          simp [hq]
      | succ i =>
          have hi' : i < qs.length := by simpa using hi
          have hsimple' : cs.hasSimpleSelectorCol (qs[i]'hi').1.index = true := by
            simpa using hsimple
          by_cases hs : cs.hasSimpleSelectorCol q.1.index = true
          · unfold Formulas.fixedEvalsOf.go
            simp only [hs, ↓reduceIte]
            simpa using ih read i hi' hsimple'
          · unfold Formulas.fixedEvalsOf.go
            simp only [hs, Bool.false_eq_true, ↓reduceIte]
            simpa using ih read.tail i hi' hsimple'

/-- **Advice evaluations from true claims.** -/
private theorem advice_evals_of_claims
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} {pr : Abs.Proof (Fr p) G₁}
    {ch : Challenges (Fr p)} {ids : List (Option ℕ × Fr p)}
    {ms : List (Msg (Fr p) G₁)} {ρ : Reps (P := P) τ N ms}
    {claims : List (Fr p × G₁ × Fr p)} {inst : Array (Fr p)}
    (hK : KeyOf (P := P) C F τ N vk)
    (hClaims : Formulas.claimsOf vk F ch.x pr
      (linComOf vk ch pr ids) (linEvalOf ch ids) = some claims)
    (hEval : ∀ (k : ℕ) c, claims[k]? = some c →
      (queryPoly C F vk ch ρ.poly ids k).eval c.1 = c.2.2) :
    ∀ (i : ℕ) (q : Column × Rotation), C.cs.adviceQueries[i]? = some q →
      (Formulas.splitEvals vk F pr.evals).advice.toArray[i]? =
        some ((((extractEnv (P := P) C τ N ms ρ ch.user inst).eraseSimple C.cs).advice
          q.1.index).eval
          (((extractEnv (P := P) C τ N ms ρ ch.user inst).eraseSimple C.cs).ω ^
            q.2.int * ch.x)) := by
  intro i q hq
  let env := extractEnv (P := P) C τ N ms ρ ch.user inst
  have hqv : vk.cs.adviceQueries[i]? = some q := by
    rw [hK.cs]; exact hq
  have hqlist : vk.cs.adviceQueries.toList[i]? = some q := by
    simpa [Array.getElem?_toList] using hqv
  have hqmem : q ∈ vk.cs.adviceQueries.toList := List.mem_of_getElem? hqlist
  obtain ⟨iA, cA, hciA, hptA, hcomA, hevA, hpA⟩ :=
    shape_claim_eval C F vk ch ids pr ρ.poly claims hClaims hEval
      (mem_queryShape_advice hqmem)
  have hcur : (Rotation.cur == Rotation.cur) = true := by decide
  let qs := vk.cs.adviceQueries.toList
  have hlen : i < qs.length := by
    have := (Array.getElem?_eq_some_iff.mp hqv).1
    simpa [qs] using this
  have hq_i : qs[i]'hlen = q := by
    have := (Array.getElem?_eq_some_iff.mp hqv).2
    simpa [qs] using this
  have hnd : (qs.map queryKey).Nodup := by
    change (qs.map (fun q : Column × Rotation => (q.1.index, q.2.int))).Nodup
    simpa [qs, Midfall.Gen.queryKeys] using advice_queryKeys_nodup (P := P) hK
  have hnz : ¬ ((0 : ℕ) ≠ 0) := by simp
  have hsim := hevA
  simp only [Formulas.slotEval] at hsim
  rw [if_neg hnz] at hsim
  cases hf : qs.findIdx?
      (fun q' => q'.1.index == q.1.index && q'.2 == q.2) with
  | none =>
      rw [hf] at hsim
      cases hsim
  | some j =>
      rw [hf] at hsim
      have hcol : (qs[i]'hlen).1.index = q.1.index := by rw [hq_i]
      have hrot : (qs[i]'hlen).2.int = q.2.int := by rw [hq_i]
      have hji : j = i := findIdx_eq_of_nodup_queryKey hnd hlen hcol hrot hf
      rw [hji] at hsim
      have harray : (Formulas.splitEvals vk F pr.evals).advice.toArray[i]? =
          some cA.2.2 := by
        simpa [List.getElem?_toArray] using hsim
      rw [harray]
      have hpA' : (env.advice q.1.index).eval (vk.domain.rotateOmega ch.x q.2) =
          cA.2.2 := by
        rw [← polyAtSlot_advice_eq_env hK ms ρ ch.user inst q.1.index]
        exact hpA
      have hpt : vk.domain.rotateOmega ch.x q.2 = env.ω ^ q.2.int * ch.x :=
        rotateOmega_eq_mul hK env rfl ch.x q.2
      change some cA.2.2 = some ((env.advice q.1.index).eval (env.ω ^ q.2.int * ch.x))
      rw [← hpt]
      exact congrArg some hpA'.symm

private theorem fixedEvalsOf_go_length (cs : ConstraintSystem (Fr p)) :
    ∀ (qs : List (Column × Rotation)) (read : List (Fr p)),
      (Formulas.fixedEvalsOf.go cs qs read).length = qs.length
  | [], _ => rfl
  | q :: qs, read => by
    unfold Formulas.fixedEvalsOf.go
    by_cases hs : cs.hasSimpleSelectorCol q.1.index = true
    · simp [hs, fixedEvalsOf_go_length cs qs read]
    · simp [hs, fixedEvalsOf_go_length cs qs read.tail]

/-- **Fixed-column evaluations from true claims.**  Simple-selector queries read `1`; every
    other fixed query reads the value of its fixed-column interpolation polynomial. -/
private theorem fixed_evals_of_claims
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} {pr : Abs.Proof (Fr p) G₁}
    {ch : Challenges (Fr p)} {ids : List (Option ℕ × Fr p)}
    {ms : List (Msg (Fr p) G₁)} {ρ : Reps (P := P) τ N ms}
    {claims : List (Fr p × G₁ × Fr p)} {inst : Array (Fr p)}
    (hK : KeyOf (P := P) C F τ N vk)
    (hClaims : Formulas.claimsOf vk F ch.x pr
      (linComOf vk ch pr ids) (linEvalOf ch ids) = some claims)
    (hEval : ∀ (k : ℕ) c, claims[k]? = some c →
      (queryPoly C F vk ch ρ.poly ids k).eval c.1 = c.2.2) :
    ∀ (i : ℕ) (q : Column × Rotation), C.cs.fixedQueries[i]? = some q →
      (Formulas.fixedEvalsOf vk.cs
          (Formulas.splitEvals vk F pr.evals).fixedRead).toArray[i]? =
        some ((((extractEnv (P := P) C τ N ms ρ ch.user inst).eraseSimple C.cs).fixed
          q.1.index).eval
          (((extractEnv (P := P) C τ N ms ρ ch.user inst).eraseSimple C.cs).ω ^
            q.2.int * ch.x)) := by
  intro i q hq
  let env := extractEnv (P := P) C τ N ms ρ ch.user inst
  let e := Formulas.splitEvals vk F pr.evals
  let qs := vk.cs.fixedQueries.toList
  let fvs := Formulas.fixedEvalsOf vk.cs e.fixedRead
  have hqv : vk.cs.fixedQueries[i]? = some q := by
    rw [hK.cs]; exact hq
  have hqlist : qs[i]? = some q := by
    simpa [qs, Array.getElem?_toList] using hqv
  have hqmem : q ∈ qs := List.mem_of_getElem? hqlist
  have hlen : i < qs.length := (Array.getElem?_eq_some_iff.mp hqv).1
  have hq_i : qs[i]'hlen = q := by
    have := (Array.getElem?_eq_some_iff.mp hqv).2
    simpa [qs] using this
  have hlen_fvs : i < fvs.length := by
    rw [show fvs.length = qs.length from fixedEvalsOf_go_length vk.cs qs e.fixedRead]
    exact hlen
  by_cases hsimple : vk.cs.hasSimpleSelectorCol q.1.index = true
  · -- simple selector: the verifier back-fills `1`
    have hget1 : fvs.getD i 0 = 1 := by
      have hsimple_list :
          vk.cs.hasSimpleSelectorCol (qs[i]'hlen).1.index = true := by
        simpa [hq_i] using hsimple
      exact fixedEvalsOf_go_getD_simple vk.cs qs e.fixedRead i hlen hsimple_list
    have hfvs_i : fvs[i]'hlen_fvs = 1 := by
      rw [getD_eq_getElem_list hlen_fvs] at hget1
      exact hget1
    have harray : fvs.toArray[i]? = some (1 : Fr p) := by
      rw [List.getElem?_toArray, List.getElem?_eq_getElem hlen_fvs, hfvs_i]
    rw [harray]
    have hsimpleC : C.cs.hasSimpleSelectorCol q.1.index = true := by
      rwa [hK.cs] at hsimple
    have hfix : (env.eraseSimple C.cs).fixed q.1.index = 1 := by
      simp [PolyEnv.eraseSimple, hsimpleC]
    change some (1 : Fr p) = some (((env.eraseSimple C.cs).fixed q.1.index).eval
      (((env.eraseSimple C.cs).ω ^ q.2.int * ch.x)))
    rw [hfix]
    simp
  · -- non-simple: the claim fixes the evaluation
    have hsimpleF : vk.cs.hasSimpleSelectorCol q.1.index = false := by
      cases hb : vk.cs.hasSimpleSelectorCol q.1.index <;> simp_all
    have hsimpleFC : C.cs.hasSimpleSelectorCol q.1.index = false := by
      rwa [hK.cs] at hsimpleF
    obtain ⟨iF, cF, hciF, hptF, hcomF, hevF, hpF⟩ :=
      shape_claim_eval C F vk ch ids pr ρ.poly claims hClaims hEval
        (mem_queryShape_fixed hqmem hsimpleF)
    have hsim := hevF
    simp only [Formulas.slotEval] at hsim
    cases hf : qs.findIdx?
        (fun q' => q'.1.index == q.1.index && q'.2 == q.2) with
    | none =>
        rw [hf] at hsim
        cases hsim
    | some j =>
        rw [hf] at hsim
        obtain ⟨hj, hpred, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        have hrotj : (qs[j]'hj).2.int = q.2.int := beq_rotation_int_eq hpred.2
        have hnd_map : ((qs.map queryKey).filter
            (fun w : ℕ × ℤ => !vk.cs.hasSimpleSelectorCol w.1)).Nodup := by
          have hraw := fixed_queryKeys_nodup (P := P) hK
          change (((qs.map (fun q : Column × Rotation => (q.1.index, q.2.int))).filter
            (fun w : ℕ × ℤ => !vk.cs.hasSimpleSelectorCol w.1))).Nodup
          simpa [qs, Midfall.Gen.queryKeys] using hraw
        have hnd_filt : ((qs.filter
            (fun q : Column × Rotation => !vk.cs.hasSimpleSelectorCol q.1.index)).map
              queryKey).Nodup := by
          have h2 := hnd_map
          rw [List.filter_map] at h2
          simpa [Function.comp_def, queryKey] using h2
        have hp_i : (!vk.cs.hasSimpleSelectorCol (qs[i]'hlen).1.index) = true := by
          simp [hq_i, hsimpleF]
        have hp_j : (!vk.cs.hasSimpleSelectorCol (qs[j]'hj).1.index) = true := by
          rw [hpred.1, hsimpleF]
          rfl
        have hfkey : queryKey (qs[i]'hlen) = queryKey (qs[j]'hj) := by
          simp only [queryKey]
          exact Prod.ext (by rw [hq_i]; exact hpred.1.symm)
            (by rw [hq_i]; exact hrotj.symm)
        have hji : j = i := (eq_index_of_nodup_filter_map hnd_filt hlen hj hp_i hp_j
          hfkey).symm
        rw [hji] at hsim
        dsimp only at hsim
        have harray : fvs.toArray[i]? = some cF.2.2 := by
          rw [List.getElem?_toArray]
          exact hsim
        rw [harray]
        simp only [polyAtSlot] at hpF
        have hfixpoly : (env.eraseSimple C.cs).fixed q.1.index = C.fixedPoly q.1.index := by
          dsimp only [env, extractEnv, Circuit.polyEnv, PolyEnv.eraseSimple]
          simp [hsimpleFC]
        have hpF' : ((env.eraseSimple C.cs).fixed q.1.index).eval
            (((env.eraseSimple C.cs).ω ^ q.2.int) * ch.x) = cF.2.2 := by
          rw [hfixpoly]
          change (C.fixedPoly q.1.index).eval (env.ω ^ q.2.int * ch.x) = cF.2.2
          rw [← rotateOmega_eq_mul hK env rfl ch.x q.2]
          exact hpF
        change some cF.2.2 = some (((env.eraseSimple C.cs).fixed q.1.index).eval
          (((env.eraseSimple C.cs).ω ^ q.2.int) * ch.x))
        exact congrArg some hpF'.symm

private theorem scatterIndexed_size' {α : Type} (n : Nat) (d : α) (pairs : List (Nat × α)) :
    (scatterIndexed n d pairs).size = n := by
  unfold scatterIndexed
  suffices H : ∀ (l : List (Nat × α)) (acc : List α), acc.length = n →
      (l.foldl (fun acc e => if e.1 < n then acc.set e.1 e.2 else acc) acc).length = n by
    simpa using H pairs _ (List.length_replicate)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons e l ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      split <;> simp [h]

private theorem chal_user_eq_of_prefix (C : Circuit (Fr p)) (ch : Challenges (Fr p))
    (chPrefix : List (Fr p)) (hch : ch = chOfPrefix C.cs chPrefix) :
    ∀ i < C.cs.numChallenges, ch.user[i]? = some (ch.user.getD i 0) := by
  intro i hi
  subst hch
  have hsize : (userArrOf C.cs chPrefix).size = C.cs.numChallenges := by
    simp [userArrOf, scatterIndexed_size']
  have hlt : i < (userArrOf C.cs chPrefix).size := by rw [hsize]; exact hi
  rw [Array.getD_eq_getD_getElem?]
  have hsome : (userArrOf C.cs chPrefix)[i]? =
      some ((userArrOf C.cs chPrefix)[i]'hlt) := Array.getElem?_eq_getElem hlt
  change (userArrOf C.cs chPrefix)[i]? = some ((userArrOf C.cs chPrefix)[i]?.getD 0)
  rw [hsome]
  rfl

/-- **Instance evaluations from true claims.**  The committed instance evaluations are all
    zero (their claim polynomial is the zero polynomial); the full instance array is computed
    by `instanceEvalsOf`, the public column by the Lagrange sum. -/
private theorem instance_evals_of_claims
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} {pr : Abs.Proof (Fr p) G₁}
    {ch : Challenges (Fr p)} {ids : List (Option ℕ × Fr p)}
    {ms : List (Msg (Fr p) G₁)} {ρ : Reps (P := P) τ N ms}
    {claims : List (Fr p × G₁ × Fr p)} {inst : Array (Fr p)}
    (hK : KeyOf (P := P) C F τ N vk)
    (hClaims : Formulas.claimsOf vk F ch.x pr
      (linComOf vk ch pr ids) (linEvalOf ch ids) = some claims)
    (hEval : ∀ (k : ℕ) c, claims[k]? = some c →
      (queryPoly C F vk ch ρ.poly ids k).eval c.1 = c.2.2)
    (hms : ms.map Msg.slot = schedule vk F)
    (hpr : pr = Abs.parse vk F ms)
    (hinst : inst.size ≤ C.n) (hx : ch.x ^ vk.n ≠ 1) :
    ∃ ie : List (Fr p),
      Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x
        (Formulas.splitEvals vk F pr.evals).committed = some ie ∧
      ∀ (i : ℕ) (q : Column × Rotation), vk.cs.instanceQueries[i]? = some q →
        ie.toArray[i]? = some (((extractEnv (P := P) C τ N ms ρ ch.user inst).inst
          q.1.index).eval
          ((extractEnv (P := P) C τ N ms ρ ch.user inst).ω ^ q.2.int * ch.x)) := by
  let env := extractEnv (P := P) C τ N ms ρ ch.user inst
  let e := Formulas.splitEvals vk F pr.evals
  let qsV := vk.cs.instanceQueries.toList
  let pub : Column × Rotation → Fr p := fun q =>
    ((List.range inst.size).map fun j =>
      inst.getD j 0 * Formulas.lag vk.domain ch.x ((j : Int) - q.2.int)).sum
  let ie : List (Fr p) := qsV.map fun q =>
    if q.1.index < 1 then (0 : Fr p) else pub q
  have hcommitted : committedColumns F = 1 := by
    simp [committedColumns, hK.shape.trace.committed]
  let F1 : List (Column × Rotation) := qsV.filter (fun q => decide (q.1.index < committedColumns F))
  have hlen_eval : pr.evals.length = (evalReads vk F).length := by
    rw [hpr]; exact parse_evals_length vk F ms hms
  have hcommitted_len : e.committed.length = F1.length := by
    have hfilt : (qsV.filter (fun q => decide (q.1.index < committedColumns F))) = F1 := rfl
    have hle : (List.filter
        (fun q => decide (q.1.index < committedColumns F))
        vk.cs.instanceQueries.toList).length ≤ pr.evals.length := by
      rw [hlen_eval]
      unfold evalReads committedInstanceEvals
      simp only [List.length_append, List.length_replicate]
      omega
    change (Formulas.splitEvals vk F pr.evals).committed.length = F1.length
    unfold Formulas.splitEvals committedInstanceEvals
    simp only [List.length_take]
    rw [min_eq_left hle]
  have hnd_F1 : (F1.map queryKey).Nodup := by
    have hraw := instance_queryKeys_nodup (P := P) hK
    have hraw' : ((qsV.map queryKey).filter
        (fun w : ℕ × ℤ => decide (w.1 < committedColumns F))).Nodup := by
      change (((qsV.map (fun q : Column × Rotation => (q.1.index, q.2.int))).filter
        (fun w : ℕ × ℤ => decide (w.1 < committedColumns F)))).Nodup
      simpa [qsV, Midfall.Gen.queryKeys] using hraw
    have h2 := hraw'
    rw [List.filter_map] at h2
    change (List.map queryKey (List.filter (fun q : Column × Rotation =>
      decide (q.1.index < committedColumns F)) qsV)).Nodup at h2
    exact h2
  have hzero : ∀ i (hi : i < F1.length), e.committed[i]? = some (0 : Fr p) := by
    intro i hi
    let q : Column × Rotation := F1[i]'hi
    have hqmemF : q ∈ F1 := List.getElem_mem hi
    have hqmem : q ∈ qsV := (List.mem_filter.mp hqmemF).1
    have hqltC : q.1.index < committedColumns F := by
      have := (List.mem_filter.mp hqmemF).2
      simpa using this
    obtain ⟨iI, cI, hciI, hptI, hcomI, hevI, hpI⟩ :=
      shape_claim_eval C F vk ch ids pr ρ.poly claims hClaims hEval
        (mem_queryShape_instance hqmem hqltC)
    have hnz : ¬ ((0 : ℕ) ≠ 0) := by simp
    have hsim := hevI
    simp only [Formulas.slotEval] at hsim
    rw [if_neg hnz] at hsim
    have hfilt_eq : vk.cs.instanceQueries.toList.filter
        (fun q' => decide (q'.1.index < committedColumns F)) = F1 := by
      simp [F1, qsV]
    rw [hfilt_eq] at hsim
    cases hf : F1.findIdx?
        (fun q' => q'.1.index == q.1.index && q'.2 == q.2) with
    | none =>
        rw [hf] at hsim
        cases hsim
    | some j =>
        rw [hf] at hsim
        have hq_i : F1[i]'hi = F1[i]'hi := rfl
        have hcol : q.1.index = q.1.index := rfl
        have hrot : q.2.int = q.2.int := rfl
        have hji : j = i := findIdx_eq_of_nodup_queryKey hnd_F1 hi
          (by simpa [q] using hcol) (by simpa [q] using hrot) hf
        rw [hji] at hsim
        dsimp only at hsim
        simp only [polyAtSlot] at hpI
        have hc0 : cI.2.2 = 0 := by
          have h0 := hpI
          simp only [Polynomial.eval_zero] at h0
          exact h0.symm
        rw [hc0] at hsim
        exact hsim
  have hread : e.committed = F1.map (fun _ => (0 : Fr p)) := by
    apply List.ext_getElem
    · simp [hcommitted_len]
    · intro i hi1 hi2
      have hiF : i < F1.length := by rwa [hcommitted_len] at hi1
      have hsome := hzero i hiF
      have hget0 : e.committed[i]'hi1 = 0 := by
        rw [List.getElem?_eq_getElem hi1] at hsome
        exact Option.some.inj hsome
      rw [hget0]
      simp
  have hread1 : e.committed =
      (qsV.filter (fun q => decide (q.1.index < 1))).map (fun _ => (0 : Fr p)) := by
    have hf : (qsV.filter (fun q => decide (q.1.index < 1))) = F1 := by
      simp [F1, hcommitted]
    rw [hf]
    exact hread
  have hknown : ∀ q ∈ qsV, q.1.index < 2 := by
    intro q hq
    exact hK.shape.trace.instances q (by simpa [qsV] using hq)
  have hpub : ∀ q ∈ qsV, ¬ q.1.index < 1 → pub q =
      ((List.range inst.size).map fun j =>
        inst.getD j 0 * Formulas.lag vk.domain ch.x ((j : Int) - q.2.int)).sum :=
    fun _ _ _ => rfl
  have hgo := Midfall.Security.Abstract.instanceEvalsOf_go_eq_map
    (d := vk.domain) (inst := inst) (x := ch.x)
    (f := fun _ : Column × Rotation => (0 : Fr p)) (pub := pub)
    (qs := vk.cs.instanceQueries.toList) (read := e.committed)
    hread1 hknown hpub
  have hinstance_some : Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x e.committed =
      some ie := by
    unfold Formulas.instanceEvalsOf
    simpa [qsV, ie] using hgo
  refine ⟨ie, hinstance_some, ?_⟩
  intro i q hqi
  have hqlist : qsV[i]? = some q := by
    simpa [qsV, Array.getElem?_toList] using hqi
  obtain ⟨hlen_q, hq_i⟩ := List.getElem?_eq_some_iff.mp hqlist
  have hqmem : q ∈ qsV := List.mem_of_getElem? hqlist
  have hlen_ie : i < ie.length := by
    change i < (qsV.map (fun q => if q.1.index < 1 then (0 : Fr p) else pub q)).length
    simp only [List.length_map]
    exact hlen_q
  have hie_val : ie[i]'hlen_ie = if q.1.index < 1 then (0 : Fr p) else pub q := by
    change (qsV.map (fun q => if q.1.index < 1 then (0 : Fr p) else pub q))[i]'hlen_ie =
      (if q.1.index < 1 then (0 : Fr p) else pub q)
    rw [List.getElem_map]
    exact congrArg (fun x : Column × Rotation =>
      if x.1.index < 1 then (0 : Fr p) else pub x) hq_i
  have harray_ie : ie.toArray[i]? =
      some (if q.1.index < 1 then (0 : Fr p) else pub q) := by
    rw [List.getElem?_toArray, List.getElem?_eq_getElem hlen_ie, hie_val]
  rw [harray_ie]
  have henv_inst0 : env.inst 0 = 0 := by
    dsimp only [env, extractEnv, Circuit.polyEnv]
    exact instPoly_zero C inst
  have henv_inst1 : env.inst 1 = instPoly C inst 1 := by
    dsimp only [env, extractEnv, Circuit.polyEnv]
  by_cases hlt : q.1.index < 1
  · have hq0 : q.1.index = 0 := by omega
    simp only [hlt, ↓reduceIte, Option.some.injEq]
    rw [hq0]
    change (0 : Fr p) = (env.inst 0).eval (env.ω ^ q.2.int * ch.x)
    rw [henv_inst0]
    simp
  · have hqlt2 := hknown q hqmem
    have hq1 : q.1.index = 1 := by omega
    simp only [hlt, ↓reduceIte, Option.some.injEq]
    have hrot : q.2.int = 0 :=
      hK.shape.trace.rotations q (by simpa [qsV] using hqmem)
    rw [hq1]
    have hpt : env.ω ^ q.2.int * ch.x = ch.x := by
      rw [hrot, zpow_zero, one_mul]
    rw [hpt]
    change pub q = (env.inst 1).eval ch.x
    rw [henv_inst1, instPoly_one_eval hK inst ch.x hinst hx]
    simp [pub, hrot]

/-- A successful `claimsOf` determines the commitment of each slot: all claims of one slot
    share one commitment value. -/
private theorem claims_slotCom_of_claimsOf
    {vk : VerifyingKey (Fr p) G₁} {F : Features} {x : Fr p}
    {pr : Abs.Proof (Fr p) G₁} {linCom : G₁} {linEval : Fr p}
    {claims : List (Fr p × G₁ × Fr p)}
    (h : Formulas.claimsOf vk F x pr linCom linEval = some claims) :
    ∀ (k k' : ℕ) (s : Option CommitSlot) (c c' : Fr p × G₁ × Fr p),
      ((queryShape vk F).map (·.1))[k]? = some s →
      ((queryShape vk F).map (·.1))[k']? = some s →
      claims[k]? = some c → claims[k']? = some c' → c.2.1 = c'.2.1 := by
  have hshape_of_slots : ∀ {i : ℕ} {s : Option CommitSlot},
      ((queryShape vk F).map (·.1))[i]? = some s →
      ∃ r : Rotation, (queryShape vk F)[i]? = some (s, r) := by
    intro i s hs
    rw [List.getElem?_map] at hs
    cases hq : (queryShape vk F)[i]? with
    | none => rw [hq] at hs; simp at hs
    | some q =>
        rw [hq] at hs
        simp only [Option.map_some, Option.some.injEq] at hs
        refine ⟨q.2, ?_⟩
        simp only [Option.some.injEq]
        exact Prod.ext hs rfl
  intro k k' s c c' hs hs' hck hck'
  obtain ⟨r, hr⟩ := hshape_of_slots hs
  obtain ⟨r', hr'⟩ := hshape_of_slots hs'
  obtain ⟨ck, hck_eq, -, hprops⟩ := claimsOf_getElem h hr
  obtain ⟨ck', hck'_eq, -, hprops'⟩ := claimsOf_getElem h hr'
  have hc_eq : c = ck := Option.some.inj (hck.symm.trans hck_eq)
  have hc'_eq : c' = ck' := Option.some.inj (hck'.symm.trans hck'_eq)
  subst hc_eq
  subst hc'_eq
  cases s with
  | none =>
      simp only at hprops hprops'
      exact hprops.1.trans hprops'.1.symm
  | some slot =>
      simp only at hprops hprops'
      exact Option.some.inj (hprops.1.symm.trans hprops'.1)

/-- The sigma segment of `splitEvals` has one entry per permutation commitment. -/
private theorem splitEvals_sigma_length (vk : VerifyingKey (Fr p) G₁)
    (F : Features) (evals : List (Fr p))
    (hlen : evals.length = (evalReads vk F).length) :
    (Formulas.splitEvals vk F evals).sigma.length = vk.permutation.commitments.size := by
  unfold Formulas.splitEvals
  dsimp only
  rw [List.length_take, min_eq_left]
  rw [List.length_drop, hlen]
  unfold evalReads
  simp only [List.length_append, List.length_replicate]
  omega

/-- **Opening `ClaimsTrue` gives `FormsEnv`.**  If every claim of the opening grouping built from
    the parsed proof and the claim/set formulas is true, then the extracted polynomial environment
    has the evaluation data `FormsEnv`: the fixed, advice and instance arrays are the values of
    its columns, the sigma, permutation, lookup and trash values are those of the named message
    polynomials, and the challenge array is the environment's.

    The hypotheses are the standard key/schedule/address correspondence (`hK`, `hms`, `hpr`,
    `hch`), the two size conditions `hinst : inst.size ≤ C.n` and `hx : x ^ vk.n ≠ 1` needed for
    the public-input instance column, and the slotwise explanation condition `hCongr` on equal
    commitment values. -/
theorem formsEnv_of_groupedClaimsTrue
    (C : Circuit (Fr p)) (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (pr : Abs.Proof (Fr p) G₁) (ch : Challenges (Fr p))
    (chPrefix : List (Fr p)) (hch : ch = chOfPrefix C.cs chPrefix)
    (ids : List (Option ℕ × Fr p))
    (claims : List (Fr p × G₁ × Fr p))
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (hK : KeyOf (P := P) C F τ N vk)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    (hms : ms.map Msg.slot = schedule vk F)
    (hpr : pr = Abs.parse vk F ms)
    (hClaims : Formulas.claimsOf vk F ch.x pr
      (linComOf vk ch pr ids) (linEvalOf ch ids) = some claims)
    (hSets : Formulas.setsOf ((queryShape vk F).map (·.1)) claims = some sets)
    (hCongr : ∀ (k k' : ℕ) (c c' : Fr p × G₁ × Fr p),
        claims[k]? = some c → claims[k']? = some c' →
        c.2.1 = c'.2.1 →
        queryPoly C F vk ch ρ.poly ids k = queryPoly C F vk ch ρ.poly ids k')
    (hinst : inst.size ≤ C.n)
    (hx : ch.x ^ vk.n ≠ 1)
    (hTrue : (groupedOfSets sets claims
      (fun k => queryPoly C F vk ch ρ.poly ids k)).ClaimsTrue) :
    FormsEnv C vk F inst ch pr
      (extractEnv (P := P) C τ N ms ρ ch.user inst) ρ.poly := by
  let env := extractEnv (P := P) C τ N ms ρ ch.user inst
  let e := Formulas.splitEvals vk F pr.evals
  have hSlotCom := claims_slotCom_of_claimsOf hClaims
  have hEval : ∀ (k : ℕ) c, claims[k]? = some c →
      (queryPoly C F vk ch ρ.poly ids k).eval c.1 = c.2.2 :=
    groupedOfSets_claim_eval ((queryShape vk F).map (·.1)) claims sets
      (fun k => queryPoly C F vk ch ρ.poly ids k) hSets hSlotCom hCongr hTrue
  have hsigma := sigma_eval_of_claims (C := C) (F := F) (τ := τ) (N := N)
    (vk := vk) (pr := pr) (ch := ch) (ids := ids) (ms := ms) (ρ := ρ)
    (claims := claims) hK hClaims hEval
  have hperm := perm_eval_of_claims (C := C) (F := F) (τ := τ) (N := N)
    (vk := vk) (pr := pr) (ch := ch) (ids := ids) (ms := ms) (ρ := ρ)
    (claims := claims) hK hClaims hEval
  have hlookup := lookup_eval_of_claims (C := C) (F := F) (τ := τ) (N := N)
    (vk := vk) (pr := pr) (ch := ch) (ids := ids) (ms := ms) (ρ := ρ)
    (claims := claims) hK hClaims hEval
  have htrash := trash_eval_of_claims (C := C) (F := F) (τ := τ) (N := N)
    (vk := vk) (pr := pr) (ch := ch) (ids := ids) (ms := ms) (ρ := ρ)
    (claims := claims) hK hClaims hEval
  have hadvice := advice_evals_of_claims (C := C) (F := F) (τ := τ) (N := N)
    (vk := vk) (pr := pr) (ch := ch) (ids := ids) (ms := ms) (ρ := ρ)
    (claims := claims) (inst := inst) hK hClaims hEval
  have hfixed := fixed_evals_of_claims (C := C) (F := F) (τ := τ) (N := N)
    (vk := vk) (pr := pr) (ch := ch) (ids := ids) (ms := ms) (ρ := ρ)
    (claims := claims) (inst := inst) hK hClaims hEval
  obtain ⟨ie, hinstSome, hinstEvals⟩ :=
    instance_evals_of_claims (C := C) (F := F) (τ := τ) (N := N)
      (vk := vk) (pr := pr) (ch := ch) (ids := ids) (ms := ms) (ρ := ρ)
      (claims := claims) (inst := inst) hK hClaims hEval hms hpr hinst hx
  have hchal := chal_user_eq_of_prefix C ch chPrefix hch
  have hcols : vk.permutation.commitments.size = C.cs.permutation.columns.size := by
    have := hK.shape.trace.counts.2.1
    rwa [hK.cs] at this
  have hlen_eval : pr.evals.length = (evalReads vk F).length := by
    rw [hpr]; exact parse_evals_length vk F ms hms
  have hsigma_len : e.sigma.length = C.cs.permutation.columns.size := by
    have h := splitEvals_sigma_length vk F pr.evals hlen_eval
    rw [hcols] at h
    exact h
  have hval : ∃ ie : List (Fr p),
      Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x e.committed = some ie ∧
      EvalsTrue (env.eraseSimple C.cs) C.cs ch.x e.advice.toArray
        (Formulas.fixedEvalsOf vk.cs e.fixedRead).toArray ie.toArray ch.user := by
    refine ⟨ie, hinstSome, ?_⟩
    refine {
      fixed := ?_
      advice := ?_
      inst := ?_
      chal := ?_
    }
    · intro i q hq
      exact hfixed i q hq
    · intro i q hq
      exact hadvice i q hq
    · intro i q hq
      have hqv : vk.cs.instanceQueries[i]? = some q := by rw [hK.cs]; exact hq
      exact hinstEvals i q hqv
    · intro i hi
      have h := hchal i hi
      change ch.user[i]? = some (ch.user.getD i 0)
      exact h
  refine {
    omega := rfl
    evals := hval
    sigma_len := hsigma_len
    sigma := hsigma
    perm := hperm
    lookup := hlookup
    trash := htrash
  }

/-- **The opening grouping's `ClaimsTrue` gives `FormsEnv`.**  This is the form consumed by
    `opening_core` / `opening_abs`: the grouping is the concrete `openingGrouped` of the parsed
    proof and the claim/set formulas. -/
theorem formsEnv_of_openingGrouped_claimsTrue
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (pr : Abs.Proof (Fr p) G₁) (ch : Challenges (Fr p))
    (chPrefix : List (Fr p)) (hch : ch = chOfPrefix C.cs chPrefix)
    (ids : List (Option ℕ × Fr p))
    (claims : List (Fr p × G₁ × Fr p))
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (hK : KeyOf (P := P) C F τ N vk)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    (hms : ms.map Msg.slot = schedule vk F)
    (hpr : pr = Abs.parse vk F ms)
    (hIds : Formulas.identitiesOf E.delta vk F inst ch pr.evals = some ids)
    (hClaims : Formulas.claimsOf vk F ch.x pr
      (linComOf vk ch pr ids) (linEvalOf ch ids) = some claims)
    (hSets : Formulas.setsOf ((queryShape vk F).map (·.1)) claims = some sets)
    (hCongr : ∀ (k k' : ℕ) (c c' : Fr p × G₁ × Fr p),
        claims[k]? = some c → claims[k']? = some c' →
        c.2.1 = c'.2.1 →
        queryPoly C F vk ch ρ.poly ids k = queryPoly C F vk ch ρ.poly ids k')
    (hinst : inst.size ≤ C.n)
    (hx : ch.x ^ vk.n ≠ 1)
    (hTrue : (openingGrouped E C F vk inst ms ρ.poly chPrefix).ClaimsTrue) :
    FormsEnv C vk F inst ch pr
      (extractEnv (P := P) C τ N ms ρ ch.user inst) ρ.poly := by
  subst ch
  subst pr
  have hopen := openingGrouped_eq_groupedOfSets E C F vk inst ms ρ.poly chPrefix
    ids claims sets hIds hClaims hSets
  have hTrueGrouped : (groupedOfSets sets claims
      (fun k => queryPoly C F vk (chOfPrefix C.cs chPrefix) ρ.poly ids k)).ClaimsTrue := by
    rw [← hopen]
    exact hTrue
  exact formsEnv_of_groupedClaimsTrue (C := C) (vk := vk) (F := F) (τ := τ) (N := N)
    (inst := inst) (ms := ms) (ρ := ρ) (pr := Abs.parse vk F ms)
    (ch := chOfPrefix C.cs chPrefix) (chPrefix := chPrefix) (hch := rfl)
    (ids := ids) (claims := claims) (sets := sets) hK hfixSize hms rfl
    hClaims hSets hCongr hinst hx hTrueGrouped

/-- **The abstract grouping's `ClaimsTrue` gives `FormsEnv`.**  This is the form obtained by
    `Opening.Abs.opening_abs` on the abstract grouping `Grouped.ofAbs V (claimPoly ...)`. -/
theorem formsEnv_of_absClaimsTrue
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁)
    (ch : Challenges (Fr p)) (chPrefix : List (Fr p))
    (hch : ch = chOfPrefix C.cs chPrefix)
    (hK : KeyOf (P := P) C F τ N vk)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    (hms : ms.map Msg.slot = schedule vk F)
    (hpr : pr = Abs.parse vk F ms)
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (hCongr : ∀ (k k' : ℕ) (c c' : Fr p × G₁ × Fr p),
        V.queries[k]? = some c → V.queries[k']? = some c' →
        c.2.1 = c'.2.1 →
        queryPoly C F vk ch ρ.poly V.ids.toList k =
          queryPoly C F vk ch ρ.poly V.ids.toList k')
    (hinst : inst.size ≤ C.n)
    (hx : ch.x ^ vk.n ≠ 1)
    (hTrue : (Grouped.ofAbs V
      (claimPoly V.queries
        (fun k => queryPoly C F vk ch ρ.poly V.ids.toList k))).ClaimsTrue) :
    FormsEnv C vk F inst ch pr
      (extractEnv (P := P) C τ N ms ρ ch.user inst) ρ.poly := by
  have hEq := groupedOfAbs_eq_openingGrouped E C F vk τ inst ms pr V ch chPrefix
    ρ.poly hA hpr hch
  have hTrueOpen : (openingGrouped E C F vk inst ms ρ.poly chPrefix).ClaimsTrue := by
    rw [← hEq]
    exact hTrue
  have hlinCom : linComOf vk ch pr V.ids.toList = V.linCom := by
    rw [linComOf_eq_absLinComOf vk ch pr V.ids]
    exact hA.linCom.symm
  have hlinEval : linEvalOf ch V.ids.toList = V.linEval := by
    rw [linEvalOf_toList]
    unfold Abs.linEvalOf
    exact hA.linEval.symm
  have hClaims : Formulas.claimsOf vk F ch.x pr
      (linComOf vk ch pr V.ids.toList) (linEvalOf ch V.ids.toList) = some V.queries := by
    rw [hlinCom, hlinEval]
    exact hA.queries
  exact formsEnv_of_openingGrouped_claimsTrue (E := E) (C := C) (F := F) (vk := vk)
    (τ := τ) (N := N) (inst := inst) (ms := ms) (ρ := ρ) (pr := pr) (ch := ch)
    (chPrefix := chPrefix) hch (ids := V.ids.toList) (claims := V.queries)
    (sets := V.sets) hK hfixSize hms hpr hA.identities hClaims hA.grouped
    hCongr hinst hx hTrueOpen
