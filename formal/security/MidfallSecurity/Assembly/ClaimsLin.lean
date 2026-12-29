import MidfallSecurity.Assembly.OpeningExplain

/-!
# Assembly.ClaimsLin: the linearisation claim inside an opening grouping

This file investigates whether `Grouped.ClaimsTrue` for
`Grouped.ofAbs V (claimPoly V.queries qpoly)` determines the evaluation of the linearisation
polynomial at `x`, i.e. the `hlinEval` hypothesis of `Assembly.AbsSound.satisfied_of_abs`.

The answer is: not without an extra hypothesis.  `ClaimsTrue` gives the evaluation of
`polyOf V.linCom` at `x`, equal to `V.linEval` (`claimsTrue_eval_at_claim`), because the
linearisation claim is a member of its point set.  But `polyOf` is `claimPoly`, which picks the
*first* claim with commitment `V.linCom`; an earlier slot whose polynomial merely has the same
value at `τ` as `linPolyOf` (a commitment collision such as a multiple of `X - τ`) makes
`claimPoly` choose that other polynomial.  Thus `ClaimsTrue` only pins down
`polyOf V.linCom` at `x`, not `linPolyOf` at `x`.

The main theorem (`claimsTrue_linEval_of_no_earlier`) proves `hlinEval` under the uniqueness
hypothesis that no earlier opening claim has commitment `V.linCom`; the companion
`claimsTrue_linEval_of_polyEq` works under the weaker polynomial equality
`claimPoly ... V.linCom = linPolyOf ...`.  A concrete `ZMod 7681` example
(`obstruction_7681`) shows the algebraic collision behind the missing hypothesis.

No `sorry`, no new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Abstract Midfall.Security.Vanishing
open Midfall.Security.Opening Midfall.Security.Permutation Midfall.Security.Logup
open Midfall.Proofs
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

attribute [local instance] Classical.propDecidable

/-! ## Basic list and `setsOf` helpers -/

private theorem getD_eq_getElem_list' {α : Type} {l : List α} {i : ℕ} {d : α}
    (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem foldl_pts_nodup' (claims : List (Fr p × G₁ × Fr p)) :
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

private theorem mapM_findIdx_spec' (pts : List (Fr p)) :
    ∀ (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ),
      claims.mapM (fun c => pts.findIdx? (fun q => q == c.1)) = some pids →
      pids.length = claims.length ∧
        ∀ (k : ℕ) (hk : k < claims.length),
          pids.getD k 0 < pts.length ∧
            pts.getD (pids.getD k 0) 0 = (claims[k]'hk).1 := by
  intro claims
  induction claims with
  | nil =>
      intro pids h
      rw [List.mapM_nil] at h
      have hp : pids = [] := (Option.some.inj h).symm
      subst hp
      exact ⟨rfl, fun k hk => by simp at hk⟩
  | cons c cs ih =>
      intro pids h
      rw [List.mapM_cons] at h
      cases hf : pts.findIdx? (fun q => q == c.1) with
      | none => rw [hf] at h; cases h
      | some i =>
          rw [hf] at h
          cases hrest : cs.mapM (fun c => pts.findIdx? (fun q => q == c.1)) with
          | none => rw [hrest] at h; cases h
          | some pids' =>
              have hpids : pids = i :: pids' := by
                simpa [List.mapM_cons, hf, hrest] using h.symm
              subst hpids
              obtain ⟨hlen', hget'⟩ := ih pids' hrest
              have hfi := List.findIdx?_eq_some_iff_getElem.mp hf
              obtain ⟨hi, hpred, -⟩ := hfi
              have hpoint : pts.getD i 0 = c.1 := by
                rw [getD_eq_getElem_list' hi]
                exact beq_iff_eq.mp hpred
              refine ⟨by simp [hlen'], fun k hk => ?_⟩
              cases k with
              | zero =>
                  simp only [List.getD_cons_zero]
                  exact ⟨by simpa using hi, by simpa using hpoint⟩
              | succ k =>
                  have hk' : k < cs.length := Nat.lt_of_succ_lt_succ hk
                  have hd : (i :: pids').getD (k + 1) 0 = pids'.getD k 0 := by
                    simp [List.getD_cons_succ]
                  rw [hd]
                  have hc : (c :: cs)[k + 1]'(Nat.succ_lt_succ hk') = cs[k]'hk' := rfl
                  constructor
                  · exact (hget' k hk').1
                  · exact (hget' k hk').2

private theorem getElem_mem_zip3 {slots : List (Option CommitSlot)}
    {claims : List (Fr p × G₁ × Fr p)} {pids : List ℕ}
    {k : ℕ} (hk : k < claims.length) (hks : k < slots.length)
    (hkp : k < pids.length) :
    (slots[k]'hks, ((claims[k]'hk), pids[k]'hkp)) ∈ slots.zip (claims.zip pids) := by
  apply List.mem_iff_getElem.mpr
  refine ⟨k, ?_, ?_⟩
  · rw [List.length_zip]
    refine Nat.lt_min.mpr ⟨hks, ?_⟩
    rw [List.length_zip]
    exact Nat.lt_min.mpr ⟨hk, hkp⟩
  · rw [List.getElem_zip, List.getElem_zip]

private theorem mem_zip3_spec {slots : List (Option CommitSlot)}
    {claims : List (Fr p × G₁ × Fr p)} {pids : List ℕ}
    {e : Option CommitSlot × ((Fr p × G₁ × Fr p) × ℕ)}
    (he : e ∈ slots.zip (claims.zip pids)) :
    ∃ (k : ℕ) (hks : k < slots.length) (hk : k < claims.length) (hkp : k < pids.length),
      e = (slots[k]'hks, ((claims[k]'hk), pids[k]'hkp)) := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
  have hks : k < slots.length := by
    have := hk; rw [List.length_zip] at this
    exact lt_of_lt_of_le this (min_le_left _ _)
  have hkcp : k < (claims.zip pids).length := by
    have := hk; rw [List.length_zip] at this
    exact lt_of_lt_of_le this (min_le_right _ _)
  have hkc : k < claims.length := by
    have := hkcp; rw [List.length_zip] at this
    exact lt_of_lt_of_le this (min_le_left _ _)
  have hkp : k < pids.length := by
    have := hkcp; rw [List.length_zip] at this
    exact lt_of_lt_of_le this (min_le_right _ _)
  refine ⟨k, hks, hkc, hkp, ?_⟩
  rw [← hget]
  rw [List.getElem_zip, List.getElem_zip]

private theorem natSort_mem {l : List ℕ} {i : ℕ} :
    i ∈ natSort l ↔ i ∈ l := by
  exact (natSort_perm l).mem_iff

private theorem mem_set_of_mem {α : Type} {l : List α} {i : ℕ} (a : α) {x : α}
    (hi : i < l.length) (hx : x ∈ l) : x = l[i] ∨ x ∈ l.set i a := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  by_cases hji : j = i
  · subst hji
    exact Or.inl rfl
  · right
    apply List.mem_iff_getElem.mpr
    refine ⟨j, ?_, ?_⟩
    · simpa using hj
    · rw [List.getElem_set_ne (Ne.symm hji)]

/-! ## Slot groups: coverage, provenance and distinct point indices -/

private def clItem (c : Fr p × G₁ × Fr p) (pid : ℕ) : Formulas.SlotItem (Fr p) G₁ :=
  (pid, c.2.1, c.2.2)

private theorem slotGroupInsert_covers
    (s : Option CommitSlot) (item : Formulas.SlotItem (Fr p) G₁)
    (gs gs' : List (Formulas.SlotGroup (Fr p) G₁))
    (h : Formulas.slotGroupInsert s item gs = some gs') :
    (∀ (q : Option CommitSlot × Formulas.SlotItem (Fr p) G₁),
      (∃ g ∈ gs, g.1 = q.1 ∧ q.2 ∈ g.2) →
      (∃ g ∈ gs', g.1 = q.1 ∧ q.2 ∈ g.2)) ∧
    (∃ g ∈ gs', g.1 = s ∧ item ∈ g.2) := by
  classical
  unfold Formulas.slotGroupInsert at h
  cases hf : gs.findIdx? (fun g => g.1 == s) with
  | none =>
      rw [hf] at h
      have hgs' : gs' = gs ++ [(s, [item])] := (Option.some.inj h).symm
      subst hgs'
      refine ⟨?_, ?_⟩
      · intro q hq
        obtain ⟨g, hg, hgk, hgm⟩ := hq
        exact ⟨g, List.mem_append_left _ hg, hgk, hgm⟩
      · exact ⟨(s, [item]), List.mem_append_right _ (List.mem_singleton_self _), rfl,
          List.mem_singleton_self item⟩
  | some i =>
      rw [hf] at h
      dsimp only at h
      cases hany : (gs.getD i (none, [])).2.any (fun t => t.1 == item.1) with
      | true =>
          rw [hany] at h
          cases h
      | false =>
          rw [hany] at h
          simp only [Bool.false_eq_true, ite_false] at h
          have hi : i < gs.length := (List.findIdx?_eq_some_iff_getElem.mp hf).1
          have hpred : (gs[i]'hi).1 = s := by
            have := (List.findIdx?_eq_some_iff_getElem.mp hf).2.1
            exact beq_iff_eq.mp (by simpa using this)
          have hget : gs.getD i (none, []) = gs[i]'hi := getD_eq_getElem_list' hi
          have hgs' : gs' = gs.set i (s, (gs.getD i (none, [])).2 ++ [item]) :=
            (Option.some.inj h).symm
          subst hgs'
          let newG : Formulas.SlotGroup (Fr p) G₁ :=
            (s, (gs.getD i (none, [])).2 ++ [item])
          refine ⟨?_, ?_⟩
          · intro q hq
            obtain ⟨g, hg, hgk, hgm⟩ := hq
            rcases mem_set_of_mem (s, (gs.getD i (none, [])).2 ++ [item]) hi hg with hgi | hgset
            · refine ⟨newG, ?_, ?_, ?_⟩
              · apply List.mem_iff_getElem.mpr
                refine ⟨i, ?_, ?_⟩
                · simpa using hi
                · rw [List.getElem_set_self]
              · show s = q.1
                have hg1 : (gs[i]'hi).1 = q.1 := by
                  rwa [hgi] at hgk
                exact hpred.symm.trans hg1
              · show q.2 ∈ (gs.getD i (none, [])).2 ++ [item]
                rw [hgi] at hgm
                rw [hget]
                exact List.mem_append_left _ hgm
            · exact ⟨g, hgset, hgk, hgm⟩
          · refine ⟨newG, ?_, rfl, ?_⟩
            · apply List.mem_iff_getElem.mpr
              refine ⟨i, ?_, ?_⟩
              · simpa using hi
              · rw [List.getElem_set_self]
            · exact List.mem_append_right _ (List.mem_singleton_self item)

private theorem slotGroups_go_covers :
    ∀ (slots : List (Option CommitSlot)) (claims : List (Fr p × G₁ × Fr p))
      (pids : List ℕ) (gs res : List (Formulas.SlotGroup (Fr p) G₁)),
      Formulas.slotGroups.go slots claims pids gs = some res →
      ∀ (pre : List (Option CommitSlot × Formulas.SlotItem (Fr p) G₁)),
        (∀ q ∈ pre, ∃ g ∈ gs, g.1 = q.1 ∧ q.2 ∈ g.2) →
        (∀ q ∈ pre, ∃ g ∈ res, g.1 = q.1 ∧ q.2 ∈ g.2) ∧
        ∀ e ∈ slots.zip (claims.zip pids),
          ∃ g ∈ res, g.1 = e.1 ∧ clItem e.2.1 e.2.2 ∈ g.2 := by
  intro slots
  induction slots with
  | nil =>
      intro claims pids gs res h pre hpre
      match claims, pids with
      | [], [] =>
          simp only [Formulas.slotGroups.go] at h
          rw [Option.some.injEq] at h
          subst h
          exact ⟨fun q hq => hpre q hq, by simp⟩
      | [], _ :: _ => simp [Formulas.slotGroups.go] at h
      | _ :: _, [] => simp [Formulas.slotGroups.go] at h
      | _ :: _, _ :: _ => simp [Formulas.slotGroups.go] at h
  | cons s ss ih =>
      intro claims pids gs res h pre hpre
      match claims, pids with
      | [], _ => simp [Formulas.slotGroups.go] at h
      | _ :: _, [] => simp [Formulas.slotGroups.go] at h
      | c :: cs, i :: is =>
          simp only [Formulas.slotGroups.go] at h
          cases hins : Formulas.slotGroupInsert s (i, c.2.1, c.2.2) gs with
          | none => rw [hins] at h; cases h
          | some gs' =>
              rw [hins] at h
              simp only [Option.bind_some] at h
              let pre' := pre ++ [(s, (i, c.2.1, c.2.2))]
              have hpre' : ∀ q ∈ pre', ∃ g ∈ gs', g.1 = q.1 ∧ q.2 ∈ g.2 := by
                intro q hq
                rcases List.mem_append.mp hq with hq | hq
                · exact (slotGroupInsert_covers s (i, c.2.1, c.2.2) gs gs' hins).1 q (hpre q hq)
                · rw [List.mem_singleton] at hq
                  subst hq
                  simpa [clItem] using (slotGroupInsert_covers s (i, c.2.1, c.2.2) gs gs' hins).2
              obtain ⟨hresPre, hresZip⟩ := ih cs is gs' res h pre' hpre'
              refine ⟨?_, ?_⟩
              · intro q hq
                exact hresPre q (List.mem_append_left _ hq)
              · intro e he
                have he' : e = (s, (c, i)) ∨
                    e ∈ ss.zip (cs.zip is) := by
                  simpa only [List.zip_cons_cons, List.mem_cons] using he
                rcases he' with rfl | heTail
                · have hh := hresPre (s, (i, c.2.1, c.2.2))
                    (List.mem_append_right _ (List.mem_singleton_self _))
                  simpa [clItem] using hh
                · exact hresZip e heTail

private theorem slotGroupInsert_nodup
    (s : Option CommitSlot) (item : Formulas.SlotItem (Fr p) G₁)
    (gs gs' : List (Formulas.SlotGroup (Fr p) G₁))
    (h : Formulas.slotGroupInsert s item gs = some gs')
    (hgs : ∀ g ∈ gs, (g.2.map (·.1)).Nodup) :
    ∀ g ∈ gs', (g.2.map (·.1)).Nodup := by
  classical
  unfold Formulas.slotGroupInsert at h
  cases hf : gs.findIdx? (fun g => g.1 == s) with
  | none =>
      rw [hf] at h
      have hgs' : gs' = gs ++ [(s, [item])] := (Option.some.inj h).symm
      subst hgs'
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hgs g hg
      · rw [List.mem_singleton] at hg
        subst hg
        simp
  | some i =>
      rw [hf] at h
      dsimp only at h
      cases hany : (gs.getD i (none, [])).2.any (fun t => t.1 == item.1) with
      | true =>
          rw [hany] at h
          cases h
      | false =>
          rw [hany] at h
          simp only [Bool.false_eq_true, ite_false] at h
          have hi : i < gs.length := (List.findIdx?_eq_some_iff_getElem.mp hf).1
          have hget : gs.getD i (none, []) = gs[i]'hi := getD_eq_getElem_list' hi
          have hgs' : gs' = gs.set i (s, (gs.getD i (none, [])).2 ++ [item]) :=
            (Option.some.inj h).symm
          subst hgs'
          have hnot : ∀ t ∈ (gs.getD i (none, [])).2, t.1 ≠ item.1 := by
            intro t ht e
            exact (List.any_eq_false.mp hany) t ht (beq_iff_eq.mpr e)
          intro g hg
          obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hg
          by_cases hji : j = i
          · subst j
            have hgnew : g = (s, (gs.getD i (none, [])).2 ++ [item]) := by
              rw [← hgj]
              rw [List.getElem_set_self]
            rw [hgnew]
            rw [List.map_append]
            have hold : ((gs[i]'hi).2.map (·.1)).Nodup :=
              hgs (gs[i]'hi) (List.getElem_mem hi)
            rw [← hget] at hold
            refine List.nodup_append.mpr ⟨hold, by simp, ?_⟩
            intro a ha b hb
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
            subst hb
            intro heq
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
            exact hnot t ht heq
          · have hgval : g = gs[j]'(by simpa using hj) := by
              rw [← hgj]
              rw [List.getElem_set_ne (Ne.symm hji)]
            rw [hgval]
            exact hgs (gs[j]'(by simpa using hj)) (List.getElem_mem _)

private theorem slotGroups_go_nodup :
    ∀ (slots : List (Option CommitSlot)) (claims : List (Fr p × G₁ × Fr p))
      (pids : List ℕ) (gs res : List (Formulas.SlotGroup (Fr p) G₁)),
      Formulas.slotGroups.go slots claims pids gs = some res →
      (∀ g ∈ gs, (g.2.map (·.1)).Nodup) →
      ∀ g ∈ res, (g.2.map (·.1)).Nodup := by
  intro slots
  induction slots with
  | nil =>
      intro claims pids gs res h hgs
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
      intro claims pids gs res h hgs
      match claims, pids with
      | [], _ => simp [Formulas.slotGroups.go] at h
      | _ :: _, [] => simp [Formulas.slotGroups.go] at h
      | c :: cs, i :: is =>
          simp only [Formulas.slotGroups.go] at h
          cases hins : Formulas.slotGroupInsert s (i, c.2.1, c.2.2) gs with
          | none => rw [hins] at h; cases h
          | some gs' =>
              rw [hins] at h
              simp only [Option.bind_some] at h
              exact ih cs is gs' res h
                (slotGroupInsert_nodup s (i, c.2.1, c.2.2) gs gs' hins hgs)

private theorem slotGroupInsert_prov
    (s : Option CommitSlot) (item : Formulas.SlotItem (Fr p) G₁)
    (gs gs' : List (Formulas.SlotGroup (Fr p) G₁))
    (h : Formulas.slotGroupInsert s item gs = some gs')
    (P : Option CommitSlot × Formulas.SlotItem (Fr p) G₁ → Prop)
    (hgs : ∀ g ∈ gs, ∀ t ∈ g.2, P (g.1, t)) :
    ∀ g ∈ gs', ∀ t ∈ g.2, P (g.1, t) ∨ (g.1 = s ∧ t = item) := by
  classical
  unfold Formulas.slotGroupInsert at h
  cases hf : gs.findIdx? (fun g => g.1 == s) with
  | none =>
      rw [hf] at h
      have hgs' : gs' = gs ++ [(s, [item])] := (Option.some.inj h).symm
      subst hgs'
      intro g hg t ht
      rcases List.mem_append.mp hg with hg | hg
      · left; exact hgs g hg t ht
      · rw [List.mem_singleton] at hg
        subst hg
        right
        refine ⟨rfl, ?_⟩
        rw [List.mem_singleton] at ht
        exact ht
  | some i =>
      rw [hf] at h
      dsimp only at h
      cases hany : (gs.getD i (none, [])).2.any (fun t => t.1 == item.1) with
      | true =>
          rw [hany] at h
          cases h
      | false =>
          rw [hany] at h
          simp only [Bool.false_eq_true, ite_false] at h
          have hi : i < gs.length := (List.findIdx?_eq_some_iff_getElem.mp hf).1
          have hget : gs.getD i (none, []) = gs[i]'hi := getD_eq_getElem_list' hi
          have hgs' : gs' = gs.set i (s, (gs.getD i (none, [])).2 ++ [item]) :=
            (Option.some.inj h).symm
          subst hgs'
          have hpred : (gs[i]'hi).1 = s := by
            have := (List.findIdx?_eq_some_iff_getElem.mp hf).2.1
            exact beq_iff_eq.mp (by simpa using this)
          intro g hg t ht
          obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hg
          by_cases hji : j = i
          · subst j
            have hgnew : g = (s, (gs.getD i (none, [])).2 ++ [item]) := by
              rw [← hgj]
              rw [List.getElem_set_self]
            rw [hgnew] at ht ⊢
            rcases List.mem_append.mp ht with ht | ht
            · left
              rw [hget] at ht
              have hold := hgs (gs[i]'hi) (List.getElem_mem hi) t ht
              simpa [hpred] using hold
            · right
              rw [List.mem_singleton] at ht
              exact ⟨rfl, ht⟩
          · have hgval : g = gs[j]'(by simpa using hj) := by
              rw [← hgj]
              rw [List.getElem_set_ne (Ne.symm hji)]
            rw [hgval] at ht ⊢
            left
            exact hgs (gs[j]'(by simpa using hj)) (List.getElem_mem _) t ht

private theorem slotGroups_go_prov :
    ∀ (slots : List (Option CommitSlot)) (claims : List (Fr p × G₁ × Fr p))
      (pids : List ℕ) (gs res : List (Formulas.SlotGroup (Fr p) G₁)),
      Formulas.slotGroups.go slots claims pids gs = some res →
      ∀ (P : Option CommitSlot × Formulas.SlotItem (Fr p) G₁ → Prop),
        (∀ g ∈ gs, ∀ t ∈ g.2, P (g.1, t)) →
        (∀ e ∈ slots.zip (claims.zip pids), P (e.1, clItem e.2.1 e.2.2)) →
        ∀ g ∈ res, ∀ t ∈ g.2, P (g.1, t) := by
  intro slots
  induction slots with
  | nil =>
      intro claims pids gs res h P hgs hzip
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
      intro claims pids gs res h P hgs hzip
      match claims, pids with
      | [], _ => simp [Formulas.slotGroups.go] at h
      | _ :: _, [] => simp [Formulas.slotGroups.go] at h
      | c :: cs, i :: is =>
          simp only [Formulas.slotGroups.go] at h
          cases hins : Formulas.slotGroupInsert s (i, c.2.1, c.2.2) gs with
          | none => rw [hins] at h; cases h
          | some gs' =>
              rw [hins] at h
              simp only [Option.bind_some] at h
              have hheadMem : (s, (c, i)) ∈ (s :: ss).zip ((c :: cs).zip (i :: is)) := by simp
              have hheadP : P (s, (i, c.2.1, c.2.2)) := by
                have := hzip (s, (c, i)) hheadMem
                simpa [clItem] using this
              have hgs' : ∀ g ∈ gs', ∀ t ∈ g.2, P (g.1, t) := by
                intro g hg t ht
                rcases slotGroupInsert_prov s (i, c.2.1, c.2.2) gs gs' hins P hgs g hg t ht with
                  hP | ⟨hkey, hteq⟩
                · exact hP
                · subst hkey
                  subst hteq
                  exact hheadP
              have hzipTail : ∀ e ∈ ss.zip (cs.zip is),
                  P (e.1, clItem e.2.1 e.2.2) := by
                intro e he
                apply hzip e
                rw [List.zip_cons_cons, List.zip_cons_cons]
                exact List.mem_cons_of_mem _ he
              exact ih cs is gs' res h P hgs' hzipTail

/-! ## The table of point-index sets and its members -/

private def TabHas (tab : List (List ℕ × List (G₁ × List (Fr p))))
    (set : List ℕ) (com : G₁) (vals : List (Fr p)) : Prop :=
  ∃ t ∈ tab, t.1 = set ∧ (com, vals) ∈ t.2

private def tabStep (tab : List (List ℕ × List (G₁ × List (Fr p))))
    (g : Formulas.SlotGroup (Fr p) G₁) :
    Option (List (List ℕ × List (G₁ × List (Fr p)))) :=
  match Formulas.groupValues g.2 (natSort (g.2.map (·.1))) with
  | none => none
  | some vals =>
      match g.2 with
      | t :: _ =>
          some (Formulas.setTableInsert (natSort (g.2.map (·.1))) vals t.2.1 tab)
      | [] => none

private theorem setTableInsert_preserve_has
    (set' : List ℕ) (vals' : List (Fr p)) (com' : G₁)
    (tab : List (List ℕ × List (G₁ × List (Fr p))))
    (set : List ℕ) (com : G₁) (vals : List (Fr p))
    (h : TabHas tab set com vals) :
    TabHas (Formulas.setTableInsert set' vals' com' tab) set com vals := by
  unfold Formulas.setTableInsert at *
  obtain ⟨t0, ht0, hkey, hmem⟩ := h
  cases hf : tab.findIdx? (fun t => t.1 == set') with
  | none =>
      simp only [hf]
      refine ⟨t0, List.mem_append_left _ ht0, hkey, hmem⟩
  | some i =>
      have hi : i < tab.length := (List.findIdx?_eq_some_iff_getElem.mp hf).1
      have hget : tab.getD i ([], []) = tab[i]'hi := getD_eq_getElem_list' hi
      simp only [hf]
      obtain ⟨j, hj, htj⟩ := List.mem_iff_getElem.mp ht0
      by_cases hji : j = i
      · subst j
        have ht0i : t0 = tab[i]'hi := by
          simpa using htj.symm
        have hseteq : set = set' := by
          rw [← hkey, ht0i]
          have hpred := (List.findIdx?_eq_some_iff_getElem.mp hf).2.1
          exact beq_iff_eq.mp (by simpa using hpred)
        refine ⟨(set', (tab.getD i ([], [])).2 ++ [(com', vals')]), ?_, ?_, ?_⟩
        · apply List.mem_iff_getElem.mpr
          refine ⟨i, ?_, ?_⟩
          · simpa using hi
          · rw [List.getElem_set_self]
        · rw [hseteq]
        · rw [hget, ← ht0i]
          exact List.mem_append_left _ hmem
      · refine ⟨t0, ?_, hkey, hmem⟩
        apply List.mem_iff_getElem.mpr
        refine ⟨j, ?_, ?_⟩
        · simpa using hj
        · rw [List.getElem_set_ne (Ne.symm hji)]
          exact htj

private theorem tabStep_preserve_has
    (tab tab' : List (List ℕ × List (G₁ × List (Fr p))))
    (g : Formulas.SlotGroup (Fr p) G₁)
    (h : tabStep tab g = some tab')
    (set : List ℕ) (com : G₁) (vals : List (Fr p))
    (hhas : TabHas tab set com vals) : TabHas tab' set com vals := by
  unfold tabStep at h
  cases hv : Formulas.groupValues g.2 (natSort (g.2.map (·.1))) with
  | none => rw [hv] at h; cases h
  | some vals' =>
      rw [hv] at h
      cases hg2 : g.2 with
      | nil => rw [hg2] at h; cases h
      | cons t0 rest =>
          rw [hg2] at h
          simp only [Option.some.injEq] at h
          subst h
          exact setTableInsert_preserve_has _ _ _ _ set com vals hhas

private theorem tabStep_has
    (tab tab' : List (List ℕ × List (G₁ × List (Fr p))))
    (g : Formulas.SlotGroup (Fr p) G₁)
    (h : tabStep tab g = some tab') :
    ∃ vals t0 rest, g.2 = t0 :: rest ∧
      Formulas.groupValues g.2 (natSort (g.2.map (·.1))) = some vals ∧
      TabHas tab' (natSort (g.2.map (·.1))) t0.2.1 vals := by
  unfold tabStep at h
  cases hv : Formulas.groupValues g.2 (natSort (g.2.map (·.1))) with
  | none => rw [hv] at h; cases h
  | some vals =>
      rw [hv] at h
      cases hg2 : g.2 with
      | nil => rw [hg2] at h; cases h
      | cons t0 rest =>
          rw [hg2] at h
          have htab' : tab' = Formulas.setTableInsert
              (natSort ((t0 :: rest).map (·.1))) vals t0.2.1 tab :=
            (Option.some.inj h).symm
          refine ⟨vals, t0, rest, rfl, ?_, ?_⟩
          · simpa [hg2] using hv
          · rw [htab']
            unfold Formulas.setTableInsert
            cases hf : tab.findIdx? (fun t => t.1 ==
                natSort ((t0 :: rest).map (·.1))) with
            | none =>
                simp only [hf]
                refine ⟨(natSort ((t0 :: rest).map (·.1)),
                  [(t0.2.1, vals)]), ?_, rfl, ?_⟩
                · exact List.mem_append_right _ (List.mem_singleton_self _)
                · simp
            | some i =>
                have hi : i < tab.length := (List.findIdx?_eq_some_iff_getElem.mp hf).1
                simp only [hf]
                refine ⟨(natSort ((t0 :: rest).map (·.1)),
                  (tab.getD i ([], [])).2 ++ [(t0.2.1, vals)]), ?_, rfl, ?_⟩
                · apply List.mem_iff_getElem.mpr
                  refine ⟨i, ?_, ?_⟩
                  · simpa using hi
                  · rw [List.getElem_set_self]
                · exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem foldlM_tabStep_preserve (gs : List (Formulas.SlotGroup (Fr p) G₁)) :
    ∀ (tab tabOut : List (List ℕ × List (G₁ × List (Fr p)))),
      gs.foldlM tabStep tab = some tabOut →
      ∀ set com vals, TabHas tab set com vals → TabHas tabOut set com vals := by
  induction gs with
  | nil =>
      intro tab tabOut h set com vals hhas
      simp only [List.foldlM_nil, pure, Option.some.injEq] at h
      subst h
      exact hhas
  | cons g gs ih =>
      intro tab tabOut h set com vals hhas
      rw [List.foldlM_cons] at h
      cases hs : tabStep tab g with
      | none => rw [hs] at h; cases h
      | some tab1 =>
          rw [hs] at h
          exact ih tab1 tabOut h set com vals (tabStep_preserve_has tab tab1 g hs set com vals hhas)

private theorem foldlM_tabStep_has (gs : List (Formulas.SlotGroup (Fr p) G₁)) :
    ∀ (tab tabOut : List (List ℕ × List (G₁ × List (Fr p)))),
      gs.foldlM tabStep tab = some tabOut →
      ∀ g ∈ gs,
        ∃ vals t0 rest, g.2 = t0 :: rest ∧
          Formulas.groupValues g.2 (natSort (g.2.map (·.1))) = some vals ∧
          TabHas tabOut (natSort (g.2.map (·.1))) t0.2.1 vals := by
  induction gs with
  | nil =>
      intro tab tabOut h g hg
      simp at hg
  | cons hd gs ih =>
      intro tab tabOut h g hg
      rw [List.foldlM_cons] at h
      cases hs : tabStep tab hd with
      | none =>
          rw [hs] at h
          simp at h
      | some tab1 =>
          rw [hs] at h
          rcases List.mem_cons.mp hg with hghd | hgtl
          · subst g
            obtain ⟨vals, t0, rest, hg2, hv, hhas1⟩ := tabStep_has tab tab1 hd hs
            exact ⟨vals, t0, rest, hg2, hv,
              foldlM_tabStep_preserve gs tab1 tabOut h _ _ _ hhas1⟩
          · exact ih tab1 tabOut h g hgtl

/-! ## Every claim of a successful `setsOf` is a member with its value -/

private theorem filterMap_getElem?_eq_map_getD (pts : List (Fr p)) (l : List ℕ)
    (h : ∀ i ∈ l, i < pts.length) :
    l.filterMap (fun i => pts[i]?) = l.map (fun i => pts.getD i 0) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      have ha : a < pts.length := h a (by simp)
      have htail : ∀ i ∈ as, i < pts.length := fun i hi => h i (by simp [hi])
      have hsome : pts[a]? = some (pts.getD a 0) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
      simp only [List.filterMap_cons, List.map_cons]
      rw [hsome, ih htail]

private theorem eq_of_mem_of_map_eq {α β : Type} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hf : f a = f b) :
    a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have him : i < (l.map f).length := by simpa using hi
  have hjm : j < (l.map f).length := by simpa using hj
  have hgeti : (l.map f)[i]'him = f (l[i]'hi) := by simp
  have hgetj : (l.map f)[j]'hjm = f (l[j]'hj) := by simp
  have hvals : (l.map f)[i]'him = (l.map f)[j]'hjm := by
    rw [hgeti, hgetj]
    exact hf
  have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp hvals
  subst hij
  rfl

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
        rw [← hax]
        rw [hpa]
      · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
        simp only [hpa']
        have hxne : x ≠ a := fun h => hpa (by rw [← h]; exact hp)
        have hx' : x ∈ as := by
          rcases List.mem_cons.mp hx with h | h
          · exact absurd h hxne
          · exact h
        exact ih hx' fun y hy hpy => huniq y (by simp [hy]) hpy

private theorem groupValues_getD_of_mem
    (items : List (Formulas.SlotItem (Fr p) G₁)) (set : List ℕ) (vals : List (Fr p))
    (hvals : Formulas.groupValues items set = some vals)
    (hnd : (items.map (·.1)).Nodup)
    (item : Formulas.SlotItem (Fr p) G₁) (hitem : item ∈ items)
    (hset : item.1 ∈ set) :
    vals.getD (set.idxOf item.1) 0 = item.2.2 := by
  have hfind : items.find? (fun t => t.1 == item.1) = some item := by
    refine find?_eq_some_of_mem_unique hitem (by simp) ?_
    intro y hy hpy
    have hy1 : y.1 = item.1 := beq_iff_eq.mp hpy
    exact eq_of_mem_of_map_eq hnd hy hitem hy1
  unfold Formulas.groupValues at hvals
  obtain ⟨hlen, hget⟩ := mapM_option_get? set hvals
  have hℓlt : set.idxOf item.1 < set.length := List.idxOf_lt_length_of_mem hset
  have hℓvals : set.idxOf item.1 < vals.length := by simpa [hlen] using hℓlt
  have hspec := hget (set.idxOf item.1) hℓlt
  have hsetget : set[set.idxOf item.1]'hℓlt = item.1 := List.getElem_idxOf hℓlt
  rw [hsetget] at hspec
  have hmap : Option.map (fun x : Formulas.SlotItem (Fr p) G₁ => x.2.2)
      (List.find? (fun t => t.1 == item.1) items) = some item.2.2 := by
    rw [hfind]
    rfl
  rw [hmap] at hspec
  have hvaleq : vals[set.idxOf item.1]'hℓvals = item.2.2 := by
    have hopt : vals[set.idxOf item.1]? = some item.2.2 := hspec.symm
    rw [List.getElem?_eq_getElem hℓvals] at hopt
    exact Option.some.inj hopt
  rw [getD_eq_getElem_list' hℓvals, hvaleq]

private theorem setsOf_claim_member
    (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p))
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (h : Formulas.setsOf slots claims = some sets)
    (hCom : ∀ (i j : ℕ) (hi : i < claims.length) (hj : j < claims.length),
      slots.getD i none = slots.getD j none →
        (claims[i]'hi).2.1 = (claims[j]'hj).2.1)
    (k : ℕ) (hk : k < claims.length) :
    ∃ S ∈ sets, ∃ m ∈ S.2,
      m.1 = (claims[k]'hk).2.1 ∧
      ∃ (ℓ : ℕ) (hℓ : ℓ < S.1.length),
        S.1[ℓ]'hℓ = (claims[k]'hk).1 ∧
        m.2.getD ℓ 0 = (claims[k]'hk).2.2 := by
  classical
  let pts : List (Fr p) := claims.foldl
    (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) []
  unfold Formulas.setsOf at h
  dsimp only at h
  simp only [List.contains_iff_mem] at h
  by_cases hlen : slots.length = claims.length
  swap
  · rw [if_neg hlen] at h
    simp at h
  rw [if_pos hlen] at h
  have hpts_nd : pts.Nodup := foldl_pts_nodup' claims
  cases hpids : List.mapM (fun c => pts.findIdx? (fun q => q == c.1)) claims with
  | none =>
      rw [hpids] at h
      simp only [bind, Option.bind, pure] at h
      simp at h
  | some pids =>
      rw [hpids] at h
      simp only [bind, Option.bind, pure] at h
      obtain ⟨hpids_len, hpids_get⟩ := mapM_findIdx_spec' pts claims pids hpids
      cases hgs : Formulas.slotGroups slots claims pids with
      | none =>
          rw [hgs] at h
          simp only [bind, Option.bind, pure] at h
          simp at h
      | some gs =>
          rw [hgs] at h
          simp only [bind, Option.bind, pure] at h
          simp only [List.getD_eq_getElem?_getD] at h
          split at h
          · cases h
          · rename_i tabval htab
            have hsets_eq : sets = List.map (fun t =>
                (List.filterMap (fun i => pts[i]?) t.1, t.2))
                (List.filterMap (fun i => tabval[i]?)
                  (MultiPrepare.sortById
                    (fun i => ((tabval.getD i ([], [])).1.length, i))
                    (List.range tabval.length))) := by
              have h' := h
              simp only at h'
              exact (Option.some.inj h').symm
            have htab_step : List.foldlM tabStep [] gs = some tabval := by
              convert htab using 3
              funext g
              unfold tabStep
              cases hv : Formulas.groupValues g.2
                  (natSort (g.2.map (·.1))) with
              | none => rfl
              | some vals => cases g.2 <;> rfl
            -- data of the chosen claim
            let c : Fr p × G₁ × Fr p := claims[k]'hk
            have hks : k < slots.length := by omega
            have hkp : k < pids.length := by rw [hpids_len]; exact hk
            let pid : ℕ := pids[k]'hkp
            have hgd : pids.getD k 0 = pid := getD_eq_getElem_list' hkp
            have hpidlt : pid < pts.length := by
              have hg := (hpids_get k hk).1
              rw [hgd] at hg
              exact hg
            have hpidpt : pts.getD pid 0 = c.1 := by
              have hg := (hpids_get k hk).2
              rw [hgd] at hg
              simpa [c] using hg
            -- the claim appears in a slot group
            obtain ⟨-, hcovZip⟩ :=
              slotGroups_go_covers slots claims pids [] gs hgs []
                (by intro q hq; simp at hq)
            have hmemZip := getElem_mem_zip3 (slots := slots) (claims := claims)
              (pids := pids) (k := k) hk hks hkp
            obtain ⟨g, hgmem, hgkey, hgitem⟩ :=
              hcovZip (slots[k]'hks, ((c, pid))) hmemZip
            have hgitem' : clItem c pid ∈ g.2 := by simpa [clItem, c, pid] using hgitem
            -- invariants of the slot groups
            have hgs_nd := slotGroups_go_nodup slots claims pids [] gs hgs (by simp)
            have hg_nd : (g.2.map (·.1)).Nodup := hgs_nd g hgmem
            have hprov := slotGroups_go_prov slots claims pids [] gs hgs
              (fun q => ∃ e ∈ slots.zip (claims.zip pids),
                e.1 = q.1 ∧ clItem e.2.1 e.2.2 = q.2)
              (by intro gr hgr t ht; simp at hgr)
              (fun e he => ⟨e, he, rfl, rfl⟩)
            -- the table payload of the group
            obtain ⟨vals, t0, rest, hg2eq, hgvals, hhas⟩ :=
              foldlM_tabStep_has gs [] tabval htab_step g hgmem
            have ht0mem : t0 ∈ g.2 := by rw [hg2eq]; simp
            obtain ⟨e0, he0mem, he0key, he0item⟩ := hprov g hgmem t0 ht0mem
            obtain ⟨j, hjs, hj, hjp, he0eq⟩ := mem_zip3_spec he0mem
            have he0key' : slots[j]'hjs = g.1 := by
              simpa [he0eq] using he0key
            have he0item' : clItem (claims[j]'hj) (pids[j]'hjp) = t0 := by
              simpa [he0eq] using he0item
            have hslotjk : slots[j]'hjs = slots[k]'hks := he0key'.trans hgkey
            have hkeyjk : slots.getD j none = slots.getD k none := by
              rw [getD_eq_getElem_list' hjs, getD_eq_getElem_list' hks, hslotjk]
            have hcomjk : (claims[j]'hj).2.1 = c.2.1 := by
              have := hCom j k hj hk hkeyjk
              simpa [c] using this
            have ht0com : t0.2.1 = c.2.1 := by
              have := congrArg (fun t : Formulas.SlotItem (Fr p) G₁ => t.2.1) he0item'
              simpa [clItem, hcomjk] using this.symm
            have hc_eq : c = claims[k]'hk := rfl
            -- membership in tabval with commitment c.2.1
            obtain ⟨t, htTab, htkey, htmem⟩ := hhas
            rw [ht0com] at htmem
            -- ordering of tabval keeps all entries
            let order := MultiPrepare.sortById
              (fun i => ((tabval.getD i ([], [])).1.length, i))
              (List.range tabval.length)
            have horderMem : order.Perm (List.range tabval.length) :=
              Midfall.Proofs.sortById_perm _ _
            obtain ⟨i0, hi0, htget⟩ := List.mem_iff_getElem.mp htTab
            have hi0range : i0 ∈ List.range tabval.length := List.mem_range.mpr (by simpa using hi0)
            have hi0order : i0 ∈ order := horderMem.mem_iff.mpr hi0range
            have htOrdered : t ∈ order.filterMap (fun i => tabval[i]?) := by
              apply List.mem_filterMap.mpr
              refine ⟨i0, hi0order, ?_⟩
              rw [List.getElem?_eq_getElem hi0, htget]
            let S : List (Fr p) × List (G₁ × List (Fr p)) :=
              (List.filterMap (fun i => pts[i]?) t.1, t.2)
            have hS_mem : S ∈ sets := by
              rw [hsets_eq]
              exact List.mem_map.mpr ⟨t, htOrdered, rfl⟩
            -- all point indices in the group are valid entries of pts
            have hvalid : ∀ i ∈ t.1, i < pts.length := by
              intro i hi
              have hkey : t.1 = natSort (g.2.map (·.1)) := htkey
              have himap : i ∈ g.2.map (·.1) := by
                rw [hkey] at hi
                exact natSort_mem.mp hi
              obtain ⟨t', ht'mem, ht'i⟩ := List.mem_map.mp himap
              obtain ⟨e, he, -, heitem⟩ := hprov g hgmem t' ht'mem
              obtain ⟨j, hjs, hj, hjp, heeq⟩ := mem_zip3_spec he
              have heitem' : clItem (claims[j]'hj) (pids[j]'hjp) = t' := by
                simpa [heeq] using heitem
              have hpidj : t'.1 = pids[j]'hjp := by
                have := congrArg (fun t : Formulas.SlotItem (Fr p) G₁ => t.1) heitem'
                simpa [clItem] using this.symm
              have hpidj_eq : t'.1 = pids.getD j 0 := by
                rw [hpidj, getD_eq_getElem_list' hjp]
              have hlt := (hpids_get j hj).1
              rw [← ht'i, hpidj_eq]
              exact hlt
            have hS1eq : S.1 = t.1.map (fun i => pts.getD i 0) := by
              change List.filterMap (fun i => pts[i]?) t.1 = _
              exact filterMap_getElem?_eq_map_getD pts t.1 hvalid
            -- the member of the table for our group
            let ℓ : ℕ := (natSort (g.2.map (·.1))).idxOf pid
            have hpid_in_set : pid ∈ natSort (g.2.map (·.1)) := by
              rw [natSort_mem]
              exact List.mem_map_of_mem (f := fun t : Formulas.SlotItem (Fr p) G₁ => t.1) hgitem'
            have hℓlt : ℓ < (natSort (g.2.map (·.1))).length :=
              List.idxOf_lt_length_of_mem hpid_in_set
            have hS1len : S.1.length = (natSort (g.2.map (·.1))).length := by
              rw [hS1eq, List.length_map, htkey]
            have hℓS : ℓ < S.1.length := by rw [hS1len]; exact hℓlt
            have hpoint_at : S.1[ℓ]'hℓS = c.1 := by
              have h1 := List.getElem_of_eq hS1eq hℓS
              rw [h1]
              simp only [List.getElem_map]
              have hidx0 : t.1[ℓ]'(by rw [htkey]; exact hℓlt) = pid := by
                have h2 := List.getElem_of_eq htkey (by rw [htkey]; exact hℓlt)
                rw [h2, List.getElem_idxOf hℓlt]
              simpa [hidx0, c, pid] using hpidpt
            have hvals_get : vals.getD ℓ 0 = c.2.2 := by
              have hget := groupValues_getD_of_mem g.2
                (natSort (g.2.map (·.1))) vals hgvals hg_nd
                (clItem c pid) hgitem' hpid_in_set
              simpa [clItem, ℓ, c] using hget
            have hm_mem : (c.2.1, vals) ∈ S.2 := by
              change (c.2.1, vals) ∈ t.2
              exact htmem
            refine ⟨S, hS_mem, (c.2.1, vals), hm_mem, rfl, ℓ, hℓS, hpoint_at, ?_⟩
            exact hvals_get

private theorem claimsOf_commit_eq_of_slots_eq
    {vk : VerifyingKey (Fr p) G₁} {F : Features} {x : Fr p}
    {pr : Abs.Proof (Fr p) G₁} {linCom : G₁} {linEval : Fr p}
    {claims : List (Fr p × G₁ × Fr p)}
    (hq : Formulas.claimsOf vk F x pr linCom linEval = some claims)
    (i j : ℕ) (hi : i < claims.length) (hj : j < claims.length)
    (hslot : ((queryShape vk F).map (·.1)).getD i none =
      ((queryShape vk F).map (·.1)).getD j none) :
    (claims[i]'hi).2.1 = (claims[j]'hj).2.1 := by
  obtain ⟨hlenQ, hfacts⟩ := claimsOf_facts hq
  have hiQ : i < (queryShape vk F).length := by omega
  have hjQ : j < (queryShape vk F).length := by omega
  let si : QueryShape := (queryShape vk F)[i]'hiQ
  let sj : QueryShape := (queryShape vk F)[j]'hjQ
  have hsi? : (queryShape vk F)[i]? = some si := List.getElem?_eq_getElem hiQ
  have hsj? : (queryShape vk F)[j]? = some sj := List.getElem?_eq_getElem hjQ
  have hci? : claims[i]? = some (claims[i]'hi) := List.getElem?_eq_getElem hi
  have hcj? : claims[j]? = some (claims[j]'hj) := List.getElem?_eq_getElem hj
  have hfacti := hfacts i si (claims[i]'hi) hsi? hci?
  have hfactj := hfacts j sj (claims[j]'hj) hsj? hcj?
  have hsi0 : ((queryShape vk F).map (·.1)).getD i none = si.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hsi?]
    rfl
  have hsj0 : ((queryShape vk F).map (·.1)).getD j none = sj.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hsj?]
    rfl
  have hseq : si.1 = sj.1 := by
    rw [← hsi0, ← hsj0]
    exact hslot
  cases hssi : si.1 with
  | none =>
      have hssj : sj.1 = none := by rw [← hseq, hssi]
      have hci : (claims[i]'hi) = (vk.domain.rotateOmega x si.2, linCom, linEval) := by
        simpa [hssi] using hfacti
      have hcj : (claims[j]'hj) = (vk.domain.rotateOmega x sj.2, linCom, linEval) := by
        simpa [hssj] using hfactj
      rw [hci, hcj]
  | some slot =>
      have hssj : sj.1 = some slot := by rw [← hseq, hssi]
      have hfacti' : Formulas.slotCommitment vk F pr slot = some (claims[i]'hi).2.1 := by
        simpa [hssi] using hfacti
      have hfactj' : Formulas.slotCommitment vk F pr slot = some (claims[j]'hj).2.1 := by
        simpa [hssj] using hfactj
      exact Option.some.inj (hfacti'.symm.trans hfactj')

private theorem claimsTrue_eval_at_claim
    {E : VerifierEnv p G₁ G₂ Gₜ} {F : Features} {τ : Fr p} {vk : VerifyingKey (Fr p) G₁}
    {ch : Challenges (Fr p)} {inst : Array (Fr p)} {pr : Abs.Proof (Fr p) G₁}
    {V : Abs.Values (Fr p) G₁} {polyOf : G₁ → (Fr p)[X]}
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (hClaimsTrue : (Grouped.ofAbs V polyOf).ClaimsTrue)
    (k : ℕ) (hk : k < V.queries.length) :
    (polyOf (V.queries[k]'hk).2.1).eval (V.queries[k]'hk).1 = (V.queries[k]'hk).2.2 := by
  classical
  let slots := (queryShape vk F).map (·.1)
  have hCom : ∀ (i j : ℕ) (hi : i < V.queries.length) (hj : j < V.queries.length),
      slots.getD i none = slots.getD j none →
        (V.queries[i]'hi).2.1 = (V.queries[j]'hj).2.1 := by
    intro i j hi hj hslot
    exact claimsOf_commit_eq_of_slots_eq hA.queries i j hi hj hslot
  obtain ⟨S, hSmem, m, hmmem, hmcom, ℓ, hℓ, hpoint, hval⟩ :=
    setsOf_claim_member slots V.queries V.sets hA.grouped hCom k hk
  obtain ⟨i, hi, hSi⟩ := List.mem_iff_getElem.mp hSmem
  obtain ⟨j, hj, hmj⟩ := List.mem_iff_getElem.mp hmmem
  let iF : Fin V.sets.length := ⟨i, hi⟩
  have habs : absSet V iF = S := by
    change V.sets[i]'hi = S
    exact hSi
  have hnd : (absSet V iF).1.Nodup := by
    apply setsOf_points_nodup _ _ _ hA.grouped
    rw [habs]
    exact hSmem
  have hℓ' : ℓ < (absSet V iF).1.length := by simpa [habs] using hℓ
  have hpoint' : (absSet V iF).1[ℓ]'hℓ' = (V.queries[k]'hk).1 := by
    simpa [habs] using hpoint
  have hzmem : (V.queries[k]'hk).1 ∈ (Grouped.ofAbs V polyOf).pts iF := by
    rw [Grouped.ofAbs_pts]
    rw [← hpoint']
    exact List.mem_toFinset.mpr (List.getElem_mem hℓ')
  have hct := hClaimsTrue iF ⟨j, by simpa [habs] using hj⟩ ((V.queries[k]'hk).1) hzmem
  -- rewrite the member and the evaluation point
  have hpoly : (Grouped.ofAbs V polyOf).poly iF ⟨j, by simpa [habs] using hj⟩ =
      polyOf (V.queries[k]'hk).2.1 := by
    simp only [Grouped.ofAbs_poly]
    have hjabs : (absSet V iF).2[j]'(by simpa [habs] using hj) = m := by
      simpa [habs] using hmj
    rw [hjabs, hmcom]
  have hvalAt : (Grouped.ofAbs V polyOf).val iF ⟨j, by simpa [habs] using hj⟩
      ((V.queries[k]'hk).1) = (V.queries[k]'hk).2.2 := by
    have h1 := Grouped.ofAbs_val_of_getElem V polyOf iF hnd
      ⟨j, by simpa [habs] using hj⟩ ℓ hℓ'
    have hjabs : (absSet V iF).2[j]'(by simpa [habs] using hj) = m := by
      simpa [habs] using hmj
    have hget : m.2.getD ℓ 0 = (V.queries[k]'hk).2.2 := by
      simpa using hval
    rw [← hpoint']
    rw [h1, hjabs]
    exact hget
  rw [← hpoly, ← hvalAt]
  exact hct

private theorem getD_last_append_single {α : Type} (l : List α) (a d : α) :
    (l ++ [a]).getD ((l ++ [a]).length - 1) d = a := by
  rw [List.getD_eq_getElem?_getD]
  have hlen : (l ++ [a]).length - 1 = l.length := by simp
  rw [hlen]
  simp

private theorem getD_eq_getLastD {α : Type} (l : List α) (d : α) :
    l.getD (l.length - 1) d = l.getLastD d := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

private theorem queryShape_getD_last (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    (queryShape vk F).getD ((queryShape vk F).length - 1) (none, Rotation.cur) =
      (none, Rotation.cur) := by
  rw [getD_eq_getLastD]
  unfold queryShape
  simp

private theorem queryShape_length_pos (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    0 < (queryShape vk F).length := by
  unfold queryShape
  simp

/-- Equal commitments with equal assigned polynomials suffice to select the linearisation
    polynomial.  In particular, commitment uniqueness (`huniq` in the former C32 proposal) is not
    needed: an earlier claim may share the commitment, provided its polynomial is the same. -/
theorem claimPoly_linCom_of_congr
    {E : VerifierEnv p G₁ G₂ Gₜ} {F : Features} {τ : Fr p} {vk : VerifyingKey (Fr p) G₁}
    {C : Circuit (Fr p)} {ch : Challenges (Fr p)} {inst : Array (Fr p)}
    {pr : Abs.Proof (Fr p) G₁} {V : Abs.Values (Fr p) G₁}
    {N : ℕ} {ms : List (Msg (Fr p) G₁)} (ρ : Reps (P := P) τ N ms)
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (hCongr : ∀ (k k' : ℕ) (c c' : Fr p × G₁ × Fr p),
      V.queries[k]? = some c → V.queries[k']? = some c' →
      c.2.1 = c'.2.1 →
      queryPoly C F vk ch ρ.poly V.ids.toList k =
        queryPoly C F vk ch ρ.poly V.ids.toList k') :
    claimPoly V.queries
      (fun k => queryPoly C F vk ch ρ.poly V.ids.toList k) V.linCom =
      linPolyOf C F vk ch ρ.poly V.ids.toList := by
  classical
  obtain ⟨hlenQ, hfacts⟩ := claimsOf_facts hA.queries
  have hqpos : 0 < V.queries.length := by
    rw [← hlenQ]
    exact queryShape_length_pos vk F
  let last : ℕ := V.queries.length - 1
  have hlastlt : last < V.queries.length := by
    dsimp [last]; omega
  have hlastQlt : last < (queryShape vk F).length := by
    rw [hlenQ]; exact hlastlt
  have hshapeLast : (queryShape vk F)[last]'hlastQlt = (none, Rotation.cur) := by
    have hgetD := queryShape_getD_last vk F
    have hlen : (queryShape vk F).length - 1 = last := by
      dsimp [last]; omega
    rw [hlen, getD_eq_getElem_list' hlastQlt] at hgetD
    exact hgetD
  let cLast : Fr p × G₁ × Fr p := V.queries[last]'hlastlt
  have hcLast? : V.queries[last]? = some cLast := List.getElem?_eq_getElem hlastlt
  have hsLast? : (queryShape vk F)[last]? = some (none, Rotation.cur) := by
    rw [List.getElem?_eq_getElem hlastQlt, hshapeLast]
  have hfactLast := hfacts last (none, Rotation.cur) cLast hsLast? hcLast?
  have hlastClaim : cLast = (ch.x, V.linCom, V.linEval) := by
    have htmp : cLast = (vk.domain.rotateOmega ch.x Rotation.cur, V.linCom, V.linEval) := by
      simpa using hfactLast
    rw [htmp, Midfall.Reference.Schedule.rotateOmega_cur]
  have hlastCom : (V.queries[last]'hlastlt).2.1 = V.linCom := by
    have := congrArg (fun t : Fr p × G₁ × Fr p => t.2.1) hlastClaim
    simpa [cLast] using this
  have hqLast : queryPoly C F vk ch ρ.poly V.ids.toList last =
      linPolyOf C F vk ch ρ.poly V.ids.toList := by
    unfold queryPoly
    have hlen : (queryShape vk F).length - 1 = last := by
      dsimp [last]; omega
    have hgetD : (queryShape vk F).getD last (none, Rotation.cur) = (none, Rotation.cur) := by
      have := queryShape_getD_last vk F
      rwa [hlen] at this
    rw [hgetD]
  cases hfind : V.queries.findIdx? (fun c => decide (c.2.1 = V.linCom)) with
  | none =>
      have hmem : cLast ∈ V.queries := by
        simpa only [cLast] using List.getElem_mem hlastlt
      have hfalse := List.findIdx?_eq_none_iff.mp hfind cLast hmem
      rw [decide_eq_false_iff_not] at hfalse
      exact absurd (by simpa [cLast] using hlastCom) hfalse
  | some k =>
      obtain ⟨hk, hpred, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
      have hkCom : (V.queries[k]'hk).2.1 = V.linCom := by simpa using hpred
      have hkLast : queryPoly C F vk ch ρ.poly V.ids.toList k =
          queryPoly C F vk ch ρ.poly V.ids.toList last := by
        exact hCongr k last (V.queries[k]'hk) cLast (List.getElem?_eq_getElem hk) hcLast?
          (hkCom.trans hlastCom.symm)
      unfold claimPoly
      rw [hfind]
      exact hkLast.trans hqLast

/-- **`ClaimsTrue` determines the linearisation valuation under uniqueness of the linearisation
    commitment among the opening claims.** -/
theorem claimsTrue_linEval_of_no_earlier
    {E : VerifierEnv p G₁ G₂ Gₜ} {F : Features} {τ : Fr p} {vk : VerifyingKey (Fr p) G₁}
    {C : Circuit (Fr p)} {ch : Challenges (Fr p)} {inst : Array (Fr p)}
    {pr : Abs.Proof (Fr p) G₁} {V : Abs.Values (Fr p) G₁}
    {N : ℕ} {ms : List (Msg (Fr p) G₁)} (ρ : Reps (P := P) τ N ms)
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (hClaimsTrue : Grouped.ClaimsTrue
      (Grouped.ofAbs V (claimPoly V.queries
        (fun k => queryPoly C F vk ch ρ.poly V.ids.toList k))))
    (huniq : ∀ (k : ℕ) (hk : k < V.queries.length),
      k ≠ V.queries.length - 1 → (V.queries[k]'hk).2.1 ≠ V.linCom) :
    (linPolyOf C F vk ch ρ.poly V.ids.toList).eval ch.x = V.linEval := by
  classical
  obtain ⟨hlenQ, hfacts⟩ := claimsOf_facts hA.queries
  have hqpos : 0 < V.queries.length := by
    rw [← hlenQ]
    exact queryShape_length_pos vk F
  let last : ℕ := V.queries.length - 1
  have hlastlt : last < V.queries.length := by
    dsimp [last]; omega
  have hlastQlt : last < (queryShape vk F).length := by
    rw [hlenQ]; exact hlastlt
  have hshapeLast : (queryShape vk F)[last]'hlastQlt = (none, Rotation.cur) := by
    have hgetD := queryShape_getD_last vk F
    have hlen : (queryShape vk F).length - 1 = last := by
      dsimp [last]; omega
    rw [hlen, getD_eq_getElem_list' hlastQlt] at hgetD
    exact hgetD
  let cLast : Fr p × G₁ × Fr p := V.queries[last]'hlastlt
  have hcLast? : V.queries[last]? = some cLast := List.getElem?_eq_getElem hlastlt
  have hsLast? : (queryShape vk F)[last]? = some (none, Rotation.cur) := by
    rw [List.getElem?_eq_getElem hlastQlt, hshapeLast]
  have hfactLast := hfacts last (none, Rotation.cur) cLast hsLast? hcLast?
  have hlastClaim : cLast = (ch.x, V.linCom, V.linEval) := by
    -- hfactLast after simplifying the `none` branch
    have htmp : cLast = (vk.domain.rotateOmega ch.x Rotation.cur, V.linCom, V.linEval) := by
      simpa using hfactLast
    rw [htmp, Midfall.Reference.Schedule.rotateOmega_cur]
  have hlastCom : (V.queries[last]'hlastlt).2.1 = V.linCom := by
    have := congrArg (fun t : Fr p × G₁ × Fr p => t.2.1) hlastClaim
    simpa [cLast] using this
  have hlastDot : (V.queries[last]'hlastlt).1 = ch.x := by
    have := congrArg (fun t : Fr p × G₁ × Fr p => t.1) hlastClaim
    simpa [cLast] using this
  have hfind : V.queries.findIdx? (fun c => decide (c.2.1 = V.linCom)) = some last := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hlastlt, ?_, ?_⟩
    · simp [hlastCom]
    · intro j hj
      have hjlt : j < V.queries.length := lt_trans hj hlastlt
      have hne : j ≠ V.queries.length - 1 := by omega
      have hneq := huniq j hjlt hne
      simp [hneq]
  have hclaim : claimPoly V.queries
      (fun k => queryPoly C F vk ch ρ.poly V.ids.toList k) V.linCom =
      queryPoly C F vk ch ρ.poly V.ids.toList last := by
    unfold claimPoly
    rw [hfind]
  have hqLast : queryPoly C F vk ch ρ.poly V.ids.toList last =
      linPolyOf C F vk ch ρ.poly V.ids.toList := by
    unfold queryPoly
    have hlen : (queryShape vk F).length - 1 = last := by
      dsimp [last]; omega
    have hgetD : (queryShape vk F).getD last (none, Rotation.cur) = (none, Rotation.cur) := by
      have := queryShape_getD_last vk F
      rwa [hlen] at this
    rw [hgetD]
  have hv : (V.queries[last]'hlastlt).2.2 = V.linEval := by
    have := congrArg (fun t : Fr p × G₁ × Fr p => t.2.2) hlastClaim
    simpa [cLast] using this
  have hclaimLast := claimsTrue_eval_at_claim hA hClaimsTrue last hlastlt
  rw [hlastCom, hlastDot, hv] at hclaimLast
  rw [hclaim, hqLast] at hclaimLast
  exact hclaimLast

/-- **`ClaimsTrue` determines the linearisation valuation if the polynomial chosen for
    `V.linCom` is already the linearisation polynomial.** -/
theorem claimsTrue_linEval_of_polyEq
    {E : VerifierEnv p G₁ G₂ Gₜ} {F : Features} {τ : Fr p} {vk : VerifyingKey (Fr p) G₁}
    {C : Circuit (Fr p)} {ch : Challenges (Fr p)} {inst : Array (Fr p)}
    {pr : Abs.Proof (Fr p) G₁} {V : Abs.Values (Fr p) G₁}
    {N : ℕ} {ms : List (Msg (Fr p) G₁)} (ρ : Reps (P := P) τ N ms)
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (hClaimsTrue : Grouped.ClaimsTrue
      (Grouped.ofAbs V (claimPoly V.queries
        (fun k => queryPoly C F vk ch ρ.poly V.ids.toList k))))
    (hPolyEq : claimPoly V.queries
      (fun k => queryPoly C F vk ch ρ.poly V.ids.toList k) V.linCom =
      linPolyOf C F vk ch ρ.poly V.ids.toList) :
    (linPolyOf C F vk ch ρ.poly V.ids.toList).eval ch.x = V.linEval := by
  classical
  obtain ⟨hlenQ, hfacts⟩ := claimsOf_facts hA.queries
  have hqpos : 0 < V.queries.length := by
    rw [← hlenQ]
    exact queryShape_length_pos vk F
  let idx : ℕ := V.queries.length - 1
  have hidxlt : idx < V.queries.length := by dsimp [idx]; omega
  have hidxQlt : idx < (queryShape vk F).length := by rw [hlenQ]; exact hidxlt
  have hshapeLast : (queryShape vk F)[idx]'hidxQlt = (none, Rotation.cur) := by
    have hgetD := queryShape_getD_last vk F
    have hlen : (queryShape vk F).length - 1 = idx := by dsimp [idx]; omega
    rw [hlen, getD_eq_getElem_list' hidxQlt] at hgetD
    exact hgetD
  have hsLast? : (queryShape vk F)[idx]? = some (none, Rotation.cur) := by
    rw [List.getElem?_eq_getElem hidxQlt, hshapeLast]
  have hcLast? : V.queries[idx]? = some (V.queries[idx]'hidxlt) :=
    List.getElem?_eq_getElem hidxlt
  have hfactLast := hfacts idx (none, Rotation.cur) (V.queries[idx]'hidxlt) hsLast? hcLast?
  have htmp : V.queries[idx]'hidxlt =
      (vk.domain.rotateOmega ch.x Rotation.cur, V.linCom, V.linEval) := by
    simpa using hfactLast
  have hcomm : (V.queries[idx]'hidxlt).2.1 = V.linCom := by
    have := congrArg (fun t : Fr p × G₁ × Fr p => t.2.1) htmp
    simpa using this
  have hdot : (V.queries[idx]'hidxlt).1 = ch.x := by
    have := congrArg (fun t : Fr p × G₁ × Fr p => t.1) htmp
    rw [Midfall.Reference.Schedule.rotateOmega_cur] at this
    simpa using this
  have hval : (V.queries[idx]'hidxlt).2.2 = V.linEval := by
    exact congrArg (fun t : Fr p × G₁ × Fr p => t.2.2) htmp
  have hct := claimsTrue_eval_at_claim hA hClaimsTrue idx hidxlt
  rw [hcomm] at hct
  have h1 : (claimPoly V.queries
      (fun k => queryPoly C F vk ch ρ.poly V.ids.toList k) V.linCom).eval
      (V.queries[idx]'hidxlt).1 = (V.queries[idx]'hidxlt).2.2 := hct
  rw [hPolyEq, hdot, hval] at h1
  exact h1

/-! ## Concrete algebraic obstruction at `p = 7681` -/

section Obstruction7681

local instance : Fact (Nat.Prime 7681) := ⟨by norm_num⟩

/-- At `p = 7681`, two distinct polynomials can agree at `τ = 0` (hence have equal commitments
    under `commit`), while the second is zero at `x = 1` and the first is not.  This is the
    collision that lets an earlier claim with commitment `V.linCom` force `claimPoly` to choose
    a different polynomial from `linPolyOf`. -/
theorem obstruction_7681 :
    ∃ f g : (Fr 7681)[X], f ≠ g ∧ f.eval 0 = g.eval 0 ∧ g.eval 1 = 0 ∧ f.eval 1 ≠ 0 := by
  refine ⟨X, 0, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun p : (Fr 7681)[X] => p.eval 1) h
    simp at this
  · simp
  · simp
  · simp

end Obstruction7681

end Midfall.Security.Assembly
