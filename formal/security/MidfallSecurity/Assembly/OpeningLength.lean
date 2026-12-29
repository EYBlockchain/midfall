import MidfallSecurity.Assembly.AbsSound
import MidfallSecurity.Assembly.Explained
import MidfallSecurity.Opening.Code.Grouping
import Midfall.Proofs.Grouping.Model
import Midfall.Proofs.Algebra.Schedule.PointSets
import Mathlib.Data.List.Nodup

/-!
# Assembly.OpeningLength: the length of the opening evaluation vector

This file proves the length compatibility between the parsed opening evaluations and the abstract
verifier's point sets:

* `parse_qEvals_length`: `(Abs.parse vk F ms).qEvals.length = pointSetCount vk F` on a scheduled
  message list;
* `setsOf_length_eq_pointSetCount`: a successful grouping of the abstract verifier's claims has
  `pointSetCount vk F` sets;
* `qEvals_length_eq_sets`: under `Abs.AcceptsZS` and the key's `KeyOf`, the parsed `qEvals` has
  the same length as the abstract verifier's sets `V.sets`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs Midfall.Proofs.Grouping
open Midfall.Security Midfall.Security.Abstract Midfall.Security.Abstract.Formulas
open Midfall.Security.Opening Midfall.Security.Assembly

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ## The parsed opening evaluations -/

/-- `scalarsOf` of a list of scalar messages is the map of their scalars. -/
private theorem scalarsOf_map_fr (xs : List (Fr p)) :
    scalarsOf (G₁ := G₁) (xs.map fun s => (Msg.fr s : Msg (Fr p) G₁)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [scalarsOf, ih]

private theorem scalarsOf_length_map_fr (xs : List (Fr p)) :
    (scalarsOf (G₁ := G₁) (xs.map fun s => (Msg.fr s : Msg (Fr p) G₁))).length = xs.length := by
  rw [scalarsOf_map_fr]

private theorem split_schedule_ms' (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (ms : List (Msg (Fr p) G₁))
    (hms : ms.map Msg.slot = schedule vk F) :
    ∃ mC mE mO : List (Msg (Fr p) G₁),
      ms = mC ++ (mE ++ mO) ∧
      mC.map Msg.slot = commitReads vk F ∧
      mE.map Msg.slot = evalReads vk F ∧
      mO.map Msg.slot = openReads (pointSetCount vk F) ∧
      mC.length = (commitReads vk F).length ∧
      mE.length = (evalReads vk F).length := by
  have h := hms
  rw [schedule, List.append_assoc] at h
  obtain ⟨mC, mRest, rfl, hmC, hRest⟩ := List.map_eq_append_iff.mp h
  obtain ⟨mE, mO, rfl, hmE, hmO⟩ := List.map_eq_append_iff.mp hRest
  refine ⟨mC, mE, mO, rfl, hmC, hmE, hmO, ?_, ?_⟩
  · have := congrArg List.length hmC
    simpa using this
  · have := congrArg List.length hmE
    simpa using this

/-- **The parsed opening evaluations have the key's point-set count.** -/
theorem parse_qEvals_length (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (ms : List (Msg (Fr p) G₁)) (hms : ms.map Msg.slot = schedule vk F) :
    (Abs.parse vk F ms).qEvals.length = pointSetCount vk F := by
  obtain ⟨mC, mE, mO, hmsEq, hmC, hmE, hmO, hmCLen, hmELen⟩ := split_schedule_ms' vk F ms hms
  obtain ⟨fCom, qEvals, pi, hmOEq, hqLen⟩ :=
    split_openMsgs (p := p) (G := G₁) (pointSetCount vk F) mO hmO
  have hrest : ms.drop ((commitReads vk F).length + (evalReads vk F).length) = mO := by
    rw [hmsEq, ← hmCLen, ← hmELen]
    calc (mC ++ (mE ++ mO)).drop (mC.length + mE.length)
        = ((mC ++ mE) ++ mO).drop (mC ++ mE).length := by
          rw [List.append_assoc, List.length_append]
      _ = mO := List.drop_left
  have htake : (mO.drop 1).take (pointSetCount vk F) =
      qEvals.map fun s => (Msg.fr s : Msg (Fr p) G₁) := by
    rw [hmOEq, ← hqLen]
    rw [List.drop_succ_cons, List.drop_zero]
    rw [List.take_append_of_le_length (by simp)]
    simpa using List.take_length (l := qEvals.map fun s => (Msg.fr s : Msg (Fr p) G₁))
  show (scalarsOf ((ms.drop ((commitReads vk F).length + (evalReads vk F).length)).drop 1 |>.take
    (pointSetCount vk F))).length = pointSetCount vk F
  rw [hrest]
  change (scalarsOf ((mO.drop 1).take (pointSetCount vk F))).length = pointSetCount vk F
  rw [htake, scalarsOf_length_map_fr, hqLen]

private abbrev SlotGroup (p : ℕ) (G₁ : Type) : Type :=
  Formulas.SlotGroup (Fr p) G₁

private def groupPids (g : SlotGroup p G₁) : List ℕ := g.2.map (·.1)

private def groupPairs (gs : List (SlotGroup p G₁)) : List (Option CommitSlot × ℕ) :=
  gs.flatMap fun g => g.2.map fun t => (g.1, t.1)

private def GroupsGood (gs : List (SlotGroup p G₁)) : Prop :=
  (gs.map Prod.fst).Nodup ∧ ∀ g ∈ gs, (groupPids g).Nodup

private theorem mem_groupPairs_iff {gs : List (SlotGroup p G₁)} {e : Option CommitSlot × ℕ} :
    e ∈ groupPairs gs ↔ ∃ g ∈ gs, ∃ t ∈ g.2, e = (g.1, t.1) := by
  simp [groupPairs, List.mem_flatMap, List.mem_map, eq_comm]

private theorem mem_groupPairs_of_mem {g : SlotGroup p G₁} {gs : List (SlotGroup p G₁)}
    (hg : g ∈ gs) {t : SlotItem (Fr p) G₁} (ht : t ∈ g.2) :
    (g.1, t.1) ∈ groupPairs gs := by
  rw [mem_groupPairs_iff]
  exact ⟨g, hg, t, ht, rfl⟩

private theorem eq_of_mem_of_fst_eq {gs : List (SlotGroup p G₁)}
    (hkeys : (gs.map Prod.fst).Nodup) {g₁ g₂ : SlotGroup p G₁}
    (h₁ : g₁ ∈ gs) (h₂ : g₂ ∈ gs) (heq : g₁.1 = g₂.1) : g₁ = g₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
  have hi' : i < (gs.map Prod.fst).length := by simpa using hi
  have hj' : j < (gs.map Prod.fst).length := by simpa using hj
  have hmap : (gs.map Prod.fst)[i]'hi' = (gs.map Prod.fst)[j]'hj' := by
    simp only [List.getElem_map]
    exact heq
  have hij : i = j := (List.Nodup.getElem_inj_iff hkeys).mp hmap
  subst hij
  rfl

private theorem mem_set_of_getElem {α : Type} {l : List α} {i : ℕ} (hi : i < l.length)
    (a : α) : a ∈ l.set i a := by
  apply List.mem_iff_getElem.mpr
  refine ⟨i, by simpa [List.length_set] using hi, ?_⟩
  exact List.getElem_set_self (by simpa [List.length_set] using hi)

private theorem mem_groupPairs_set_append {gs : List (SlotGroup p G₁)} {i : ℕ}
    {s : Option CommitSlot} {item : SlotItem (Fr p) G₁} (hi : i < gs.length)
    (hsi : gs[i].1 = s) {e : Option CommitSlot × ℕ} (he : e ∈ groupPairs gs) :
    e ∈ groupPairs (gs.set i (s, gs[i].2 ++ [item])) := by
  rw [mem_groupPairs_iff] at he ⊢
  obtain ⟨g, hg, t, ht, rfl⟩ := he
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
  by_cases hki : k = i
  · subst hki
    refine ⟨(s, gs[k].2 ++ [item]), mem_set_of_getElem hk _, t, ?_, ?_⟩
    · rw [List.mem_append]; exact Or.inl ht
    · simp [hsi]
  · refine ⟨gs[k], ?_, t, ht, rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨k, by simpa [List.length_set] using hk, ?_⟩
    rw [List.getElem_set_ne (fun h => hki h.symm) (by simpa [List.length_set] using hk)]

private theorem slotGroupInsert_spec_good (s : Option CommitSlot) (item : SlotItem (Fr p) G₁)
    (gs gs' : List (SlotGroup p G₁))
    (hins : Formulas.slotGroupInsert s item gs = some gs')
    (hgood : GroupsGood gs) :
    GroupsGood gs' ∧
      (s, item.1) ∈ groupPairs gs' ∧
      (∀ e ∈ groupPairs gs, e ∈ groupPairs gs') ∧
      (s, item.1) ∉ groupPairs gs := by
  obtain ⟨hkeys, hpids⟩ := hgood
  unfold Formulas.slotGroupInsert at hins
  cases hf : gs.findIdx? (fun g => g.1 == s) with
  | none =>
    rw [hf] at hins
    simp only [Option.some.injEq] at hins
    subst hins
    have hnot : s ∉ gs.map Prod.fst := by
      intro hmem
      obtain ⟨g, hg, hgs⟩ := List.mem_map.mp hmem
      have hfalse := List.findIdx?_eq_none_iff.mp hf g hg
      rw [hgs] at hfalse
      simp at hfalse
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
      refine ⟨hkeys, by simp, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      intro heq
      exact hnot (heq ▸ ha)
    · intro g hg
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · exact hpids g hg
      · rw [List.mem_singleton] at hg
        subst hg
        simp [groupPids]
    · rw [mem_groupPairs_iff]
      exact ⟨(s, [item]), by simp, item, by simp, rfl⟩
    · intro e he
      rw [mem_groupPairs_iff] at he ⊢
      obtain ⟨g, hg, t, ht, rfl⟩ := he
      exact ⟨g, List.mem_append_left _ hg, t, ht, rfl⟩
    · intro he
      rw [mem_groupPairs_iff] at he
      obtain ⟨g, hg, t, ht, hte⟩ := he
      have hg1 : g.1 = s := by
        have := congrArg Prod.fst hte
        simpa using this.symm
      exact hnot (List.mem_map.mpr ⟨g, hg, hg1⟩)
  | some i =>
    rw [hf] at hins
    dsimp only at hins
    obtain ⟨hi, hcond, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
    have hsi : gs[i].1 = s := by
      have : (gs[i].1 == s) = true := by simpa using hcond
      exact beq_iff_eq.mp this
    have hgetD : gs.getD i (none, []) = gs[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    cases hany : (gs.getD i (none, [])).2.any (fun t => t.1 == item.1) with
    | true =>
      rw [if_pos hany] at hins
      cases hins
    | false =>
      have hnotcond : ¬ ((gs.getD i (none, [])).2.any (fun t => t.1 == item.1)) = true := by
        intro h; rw [h] at hany; cases hany
      rw [if_neg hnotcond] at hins
      simp only [Option.some.injEq] at hins
      subst hins
      rw [hgetD] at hany ⊢
      let newG : SlotGroup p G₁ := (s, gs[i].2 ++ [item])
      change GroupsGood (gs.set i newG) ∧
        (s, item.1) ∈ groupPairs (gs.set i newG) ∧
        (∀ e ∈ groupPairs gs, e ∈ groupPairs (gs.set i newG)) ∧
        (s, item.1) ∉ groupPairs gs
      have hany' : ∀ t ∈ gs[i].2, (t.1 == item.1) = false := by
        have := List.any_eq_false.mp hany
        intro t ht
        exact Bool.eq_false_iff.mpr (this t ht)
      have hitemnot : item.1 ∉ groupPids gs[i] := by
        intro hm
        obtain ⟨t, ht, hteq⟩ := List.mem_map.mp hm
        have := hany' t ht
        rw [hteq] at this
        simp at this
      have hnewpids : (groupPids newG).Nodup := by
        simp only [newG, groupPids, List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨hpids gs[i] (List.getElem_mem hi), by simp, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        intro heq
        exact hitemnot (heq ▸ ha)
      have hmem_new : newG ∈ gs.set i newG := mem_set_of_getElem hi newG
      have hnewslot : newG.1 = gs[i].1 := by simp [newG, hsi]
      have hkeys' : ((gs.set i newG).map Prod.fst).Nodup := by
        rw [List.map_set]
        have hget : (gs.map Prod.fst)[i]'(by simpa using hi) = newG.1 := by
          rw [List.getElem_map]; exact hnewslot.symm
        have hset : (gs.map Prod.fst).set i newG.1 = gs.map Prod.fst := by
          have := List.set_getElem_self (as := gs.map Prod.fst) (i := i) (by simpa using hi)
          rw [hget] at this
          exact this
        rw [hset]; exact hkeys
      refine ⟨⟨hkeys', ?_⟩, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_or_eq_of_mem_set hg with hgold | hgnew
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgold
          exact hpids gs[k] (List.getElem_mem hk)
        · subst hgnew
          exact hnewpids
      · rw [mem_groupPairs_iff]
        exact ⟨newG, hmem_new, item, by simp [newG], rfl⟩
      · intro e he
        exact mem_groupPairs_set_append hi hsi he
      · intro he
        rw [mem_groupPairs_iff] at he
        obtain ⟨g, hg, t, ht, hte⟩ := he
        have he1 : (s, item.1) = (g.1, t.1) := hte
        have hg1 : g.1 = s := (Prod.mk.inj he1).1.symm
        have ht1 : t.1 = item.1 := (Prod.mk.inj he1).2.symm
        have hgeq : g = gs[i] :=
          eq_of_mem_of_fst_eq hkeys hg (List.getElem_mem hi) (by rw [hsi]; exact hg1)
        subst hgeq
        have htmem : t.1 ∈ groupPids gs[i] := List.mem_map_of_mem ht
        have : item.1 ∈ groupPids gs[i] := by rwa [ht1] at htmem
        exact hitemnot this


private theorem slotGroups_go_spec_good :
    ∀ (slots : List (Option CommitSlot)) (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ)
      (gs res : List (SlotGroup p G₁)),
      Formulas.slotGroups.go slots claims pids gs = some res →
      GroupsGood gs →
      GroupsGood res ∧
        (∀ e ∈ groupPairs gs, e ∈ groupPairs res) ∧
        (∀ e ∈ slots.zip pids, e ∈ groupPairs res) ∧
        (∀ e ∈ slots.zip pids, e ∉ groupPairs gs) ∧
        (slots.zip pids).Nodup := by
  intro slots
  induction slots with
  | nil =>
    intro claims pids gs res h hgood
    match claims, pids with
    | [], [] =>
      simp only [Formulas.slotGroups.go] at h
      rw [Option.some.injEq] at h
      subst h
      refine ⟨hgood, fun e he => he, ?_, ?_, by simp⟩
      · simp
      · simp
    | [], _ :: _ => simp [Formulas.slotGroups.go] at h
    | _ :: _, [] => simp [Formulas.slotGroups.go] at h
    | _ :: _, _ :: _ => simp [Formulas.slotGroups.go] at h
  | cons s ss ih =>
    intro claims pids gs res h hgood
    match claims, pids with
    | [], _ => simp [Formulas.slotGroups.go] at h
    | _ :: _, [] => simp [Formulas.slotGroups.go] at h
    | c :: cs, i :: is =>
      simp only [Formulas.slotGroups.go] at h
      obtain ⟨gs1, hins, hgo⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hgood1, hpair1, hpres1, hnotmem⟩ :=
        slotGroupInsert_spec_good s (i, c.2.1, c.2.2) gs gs1 hins hgood
      obtain ⟨hgoodres, hpres2, hzipmem2, hdisj2, hnodup2⟩ :=
        ih cs is gs1 res hgo hgood1
      have hpair1' : (s, i) ∈ groupPairs gs1 := hpair1
      refine ⟨hgoodres, ?_, ?_, ?_, ?_⟩
      · intro e he
        exact hpres2 e (hpres1 e he)
      · intro e he
        rw [List.zip_cons_cons] at he
        rcases List.mem_cons.mp he with rfl | htail
        · exact hpres2 (s, i) hpair1'
        · exact hzipmem2 e htail
      · intro e he
        rw [List.zip_cons_cons] at he
        rcases List.mem_cons.mp he with rfl | htail
        · exact hnotmem
        · intro hmem
          exact hdisj2 e htail (hpres1 e hmem)
      · rw [List.zip_cons_cons, List.nodup_cons]
        refine ⟨?_, hnodup2⟩
        intro hmem
        exact hdisj2 (s, i) hmem hpair1'

private theorem slotGroups_nodup (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ)
    (gs : List (SlotGroup p G₁))
    (h : Formulas.slotGroups slots claims pids = some gs) :
    (slots.zip pids).Nodup := by
  unfold Formulas.slotGroups at h
  have hgood0 : GroupsGood ([] : List (SlotGroup p G₁)) := by simp [GroupsGood]
  exact (slotGroups_go_spec_good slots claims pids [] gs h hgood0).2.2.2.2

private theorem foldl_points_eq_firsts' (claims : List (Fr p × G₁ × Fr p)) :
    claims.foldl (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) [] =
      firsts (claims.map fun c => c.1) := by
  unfold firsts
  rw [List.foldl_map]
  refine congrArg (fun f => List.foldl f [] claims) ?_
  funext acc c
  unfold addNew
  by_cases h : c.1 ∈ acc <;> simp [h]

private theorem setsOf_zip_claims_nodup (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p))
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (h : Formulas.setsOf slots claims = some sets) :
    (slots.zip (claims.map fun c => c.1)).Nodup := by
  let pts : List (Fr p) := claims.foldl
    (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) []
  unfold Formulas.setsOf at h
  dsimp only at h
  simp only [List.contains_iff_mem] at h
  by_cases hlen : slots.length = claims.length
  swap
  · rw [ite_eq_right (by simpa using hlen)] at h
    simp at h
  rw [ite_eq_left (by simpa using hlen)] at h
  have hpts_eq : pts = firsts (claims.map fun c => c.1) := foldl_points_eq_firsts' claims
  have hpts_nd : pts.Nodup := by rw [hpts_eq]; exact firsts_nodup _
  cases hpids : List.mapM (fun c => List.findIdx? (fun q => q == c.1) pts) claims with
  | none =>
    rw [hpids] at h
    simp only [bind, Option.bind, pure] at h
    simp at h
  | some pids =>
    rw [hpids] at h
    simp only [bind, Option.bind, pure] at h
    obtain ⟨hpids_len, hpids_get⟩ := Midfall.Security.Assembly.mapM_option_get? claims hpids
    cases hgs : Formulas.slotGroups slots claims pids with
    | none =>
      rw [hgs] at h
      simp only [bind, Option.bind, pure] at h
      simp at h
    | some gs =>
      rw [hgs] at h
      have hzipPids : (slots.zip pids).Nodup := slotGroups_nodup slots claims pids gs hgs
      have hlenP : pids.length = claims.length := hpids_len.symm
      have hgetD_eq (l : List ℕ) (i : ℕ) (hi : i < l.length) :
          l.getD i 0 = l[i]'hi := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      have hpids_spec : ∀ i (hi : i < claims.length),
          ∃ pid, pids.getD i 0 = pid ∧ pid < pts.length ∧
            pts[pid]? = some claims[i].1 := by
        intro i hi
        have hip : i < pids.length := by rw [hlenP]; exact hi
        have hgi := hpids_get i hi
        have hfind : pts.findIdx? (fun q => q == claims[i].1) = some (pids[i]'hip) := by
          rw [hgi, List.getElem?_eq_getElem hip]
        obtain ⟨hlt, hcond, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
        have hbeq : (pts[pids[i]'hip]'hlt == claims[i].1) = true := by
          simpa using hcond
        refine ⟨pids[i]'hip, hgetD_eq pids i hip, hlt, ?_⟩
        rw [List.getElem?_eq_getElem hlt]
        exact beq_iff_eq.mp hbeq
      have hzip_len : (slots.zip pids).length = claims.length := by
        rw [List.length_zip, hlen, hlenP]; exact Nat.min_self _
      have hsecond_lt : ∀ e ∈ slots.zip pids, e.2 < pts.length := by
        intro e he
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
        have hi_c : i < claims.length := by rw [← hzip_len]; exact hi
        have hi_s : i < slots.length := by rw [hlen]; exact hi_c
        have hi_p : i < pids.length := by rw [hlenP]; exact hi_c
        have hget : (slots.zip pids)[i]'hi = (slots[i]'hi_s, pids[i]'hi_p) := by
          rw [List.getElem_zip]
        rw [hget]
        obtain ⟨pid, hgd, hlt, -⟩ := hpids_spec i hi_c
        have hpid_eq : pids[i]'hi_p = pid := by
          rw [← hgetD_eq pids i hi_p]; exact hgd
        rw [hpid_eq]; exact hlt
      have hmap_eq : (slots.zip pids).map (fun e => (e.1, pts.getD e.2 0)) =
          slots.zip (claims.map fun c => c.1) := by
        apply List.ext_getElem
        · simp [List.length_map, List.length_zip, hlen, hlenP]
        · intro i h1 h2
          have h1z : i < (slots.zip pids).length := by simpa using h1
          have h2z : i < (slots.zip (claims.map fun c => c.1)).length := by simpa using h2
          have hi_c : i < claims.length := by rw [← hzip_len]; exact h1z
          have hi_s : i < slots.length := by rw [hlen]; exact hi_c
          have hi_p : i < pids.length := by rw [hlenP]; exact hi_c
          rw [List.getElem_map]
          have hzipget : (slots.zip pids)[i]'h1z =
              (slots[i]'hi_s, pids[i]'hi_p) := by rw [List.getElem_zip]
          have hzipget2 : (slots.zip (claims.map fun c => c.1))[i]'h2z =
              (slots[i]'hi_s, claims[i].1) := by
            rw [List.getElem_zip]
            simp [List.getElem_map]
          rw [hzipget, hzipget2]
          obtain ⟨pid, hgd, hlt, hpt⟩ := hpids_spec i hi_c
          have hpid_eq : pids[i]'hi_p = pid := by
            rw [← hgetD_eq pids i hi_p]; exact hgd
          have hgetDpid : pts.getD pid 0 = claims[i].1 := by
            rw [List.getD_eq_getElem?_getD, hpt]; rfl
          rw [hpid_eq, hgetDpid]
      rw [← hmap_eq]
      refine hzipPids.map_on ?_
      intro a ha b hb heq
      have ha_lt : a.2 < pts.length := hsecond_lt a ha
      have hb_lt : b.2 < pts.length := hsecond_lt b hb
      have hpair := Prod.mk.inj heq
      have hfst : a.1 = b.1 := hpair.1
      have hsnd : pts.getD a.2 0 = pts.getD b.2 0 := hpair.2
      have hd1 : pts.getD a.2 0 = pts[a.2]'ha_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt]; rfl
      have hd2 : pts.getD b.2 0 = pts[b.2]'hb_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_lt]; rfl
      have hvals : pts[a.2]'ha_lt = pts[b.2]'hb_lt := by
        rw [← hd1, ← hd2]; exact hsnd
      have hid : a.2 = b.2 := (List.Nodup.getElem_inj_iff hpts_nd).mp hvals
      exact Prod.ext hfst hid

private theorem claimsOf_getElem_point {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {x : Fr p} {pr : Abs.Proof (Fr p) G₁} {linCom : G₁} {linEval : Fr p}
    {claims : List (Fr p × G₁ × Fr p)}
    (h : Formulas.claimsOf vk F x pr linCom linEval = some claims)
    {i : ℕ} {s : QueryShape} {c : Fr p × G₁ × Fr p}
    (hs : (queryShape vk F)[i]? = some s) (hc : claims[i]? = some c) :
    c.1 = vk.domain.rotateOmega x s.2 := by
  unfold Formulas.claimsOf at h
  have hm := mapM_option_get? (queryShape vk F) h
  obtain ⟨hi, hsi⟩ := List.getElem?_eq_some_iff.mp hs
  have hget := hm.2 i hi
  rw [hsi, hc] at hget
  cases hss : s.1 with
  | none =>
      by_cases hrot : s.2 == Rotation.cur
      · simp only [hss, hrot, ite_true, Option.some.injEq] at hget
        rw [← hget]
      · simp only [hss, hrot, ite_false] at hget
        cases hget
  | some slot =>
      simp only [hss] at hget
      cases hcom : slotCommitment vk F pr slot with
      | none =>
          rw [hcom] at hget
          simp at hget
      | some com =>
          rw [hcom] at hget
          cases hev : slotEval vk F pr.evals slot s.2 with
          | none =>
              rw [hev] at hget
              simp at hget
          | some ev =>
              rw [hev] at hget
              have hceq : c = (vk.domain.rotateOmega x s.2, com, ev) :=
                (Option.some.inj hget).symm
              rw [hceq]

private theorem queriesOfClaims_slots (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (x y : Fr p) (limbs : List G₁) (ids : Array (Option Nat × Fr p))
    (claims : List (Fr p × G₁ × Fr p))
    (hlen : (queryShape vk F).length = claims.length) :
    (queriesOfClaims vk F x y limbs ids claims).toList.map
        (fun q => Midfall.Reference.Schedule.slotOf q.commitment) =
      (queryShape vk F).map fun s => s.1 := by
  rw [show (queriesOfClaims vk F x y limbs ids claims).toList =
      List.zipWith (queryOfClaim vk x y limbs ids) (queryShape vk F) claims by
    simp [queriesOfClaims]]
  rw [List.map_zipWith]
  apply List.ext_getElem
  · simp [List.length_zipWith, hlen]
  · intro i h1 h2
    have h1z : i < (List.zipWith (fun s c =>
        Midfall.Reference.Schedule.slotOf (queryOfClaim vk x y limbs ids s c).commitment)
        (queryShape vk F) claims).length := by simpa using h1
    have hlenz : (List.zipWith (fun s c =>
        Midfall.Reference.Schedule.slotOf (queryOfClaim vk x y limbs ids s c).commitment)
        (queryShape vk F) claims).length =
        (queryShape vk F).length := by
      rw [List.length_zipWith, min_eq_left (le_of_eq hlen)]
    have hi_s : i < (queryShape vk F).length := by rw [← hlenz]; exact h1z
    have hi_c : i < claims.length := by rw [← hlen]; exact hi_s
    rw [List.getElem_zipWith (h := h1z)]
    simp only [List.getElem_map]
    change Midfall.Reference.Schedule.slotOf (queryOfClaim vk x y limbs ids (queryShape vk F)[i] claims[i]).commitment =
      ((queryShape vk F)[i]).1
    cases (queryShape vk F)[i] with
    | mk sl rot =>
      cases sl <;> rfl

private theorem queriesOfClaims_points (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (x y : Fr p) (limbs : List G₁) (ids : Array (Option Nat × Fr p))
    (pr : Abs.Proof (Fr p) G₁) (linCom : G₁) (linEval : Fr p)
    (claims : List (Fr p × G₁ × Fr p))
    (hqueries : Formulas.claimsOf vk F x pr linCom linEval = some claims)
    (halen : (queryShape vk F).length = claims.length) :
    (queriesOfClaims vk F x y limbs ids claims).toList.map (fun q => q.point) =
      (queryShape vk F).map fun s => vk.domain.rotateOmega x s.2 := by
  have hlen := halen
  rw [show (queriesOfClaims vk F x y limbs ids claims).toList =
      List.zipWith (queryOfClaim vk x y limbs ids) (queryShape vk F) claims by
    simp [queriesOfClaims]]
  rw [List.map_zipWith]
  apply List.ext_getElem
  · simp [List.length_zipWith, hlen]
  · intro i h1 h2
    have h1z : i < (List.zipWith (fun s c =>
        (queryOfClaim vk x y limbs ids s c).point)
        (queryShape vk F) claims).length := by simpa using h1
    have hlenz : (List.zipWith (fun s c =>
        (queryOfClaim vk x y limbs ids s c).point)
        (queryShape vk F) claims).length =
        (queryShape vk F).length := by
      rw [List.length_zipWith, min_eq_left (le_of_eq hlen)]
    have hi_s : i < (queryShape vk F).length := by rw [← hlenz]; exact h1z
    have hi_c : i < claims.length := by rw [← hlen]; exact hi_s
    have hs : (queryShape vk F)[i]? = some ((queryShape vk F)[i]) :=
      List.getElem?_eq_getElem hi_s
    have hc : claims[i]? = some (claims[i]) := List.getElem?_eq_getElem hi_c
    rw [List.getElem_zipWith (h := h1z)]
    simp only [List.getElem_map]
    change (queryOfClaim vk x y limbs ids ((queryShape vk F)[i]) (claims[i])).point =
      vk.domain.rotateOmega x ((queryShape vk F)[i]).2
    have hpt := claimsOf_getElem_point hqueries hs hc
    cases hss : ((queryShape vk F)[i]).1 with
    | none =>
        simp [queryOfClaim, hss]
        exact hpt
    | some slot =>
        simp [queryOfClaim, hss]
        exact hpt

private theorem queriesOfClaims_mem_facts (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (x y : Fr p) (limbs : List G₁) (ids : Array (Option Nat × Fr p))
    (claims : List (Fr p × G₁ × Fr p))
    (hlen : (queryShape vk F).length = claims.length)
    {q : VerifierQuery (Fr p) G₁}
    (hq : q ∈ (queriesOfClaims vk F x y limbs ids claims).toList) :
    ∃ (i : ℕ) (s : QueryShape) (c : Fr p × G₁ × Fr p),
      (queryShape vk F)[i]? = some s ∧ claims[i]? = some c ∧
        q = queryOfClaim vk x y limbs ids s c := by
  obtain ⟨k, hk⟩ := Midfall.Security.Opening.exists_index hq
  obtain ⟨s, c, hs, hc, hval⟩ := queriesOfClaims_getElem? (vk := vk) (F := F)
    (x := x) (y := y) (limbs := limbs) (ids := ids) (claims := claims) hlen k
  exact ⟨k.1, s, c, hs, hc, hk.symm.trans hval⟩

private theorem rotateOmega_eq_rotPoint (vk : VerifyingKey (Fr p) G₁) (x : Fr p)
    (rot : Rotation) :
    vk.domain.rotateOmega x rot = rotPoint vk x rot.int := by
  unfold rotPoint
  cases rot <;> rfl

private theorem rename_shapeNames_eq_shapeAt (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (x : Fr p) :
    rename (rotPoint vk x) (shapeNames (queryShape vk F)) =
      (queryShape vk F).map (shapeAt vk x) := by
  unfold rename shapeNames shapeAt
  rw [List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp [Function.comp_def, rotateOmega_eq_rotPoint]

theorem setsOf_length_eq_pointSetCount
    {G₂ Gₜ : Type} [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₂)] [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ]
    (vk : VerifyingKey (Fr p) G₁) (F : Features) (x y : Fr p)
    (limbs : List G₁) (ids : Array (Option Nat × Fr p))
    (pr : Abs.Proof (Fr p) G₁) (linCom : G₁) (linEval : Fr p)
    (claims : List (Fr p × G₁ × Fr p))
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (hqueries : Formulas.claimsOf vk F x pr linCom linEval = some claims)
    (hlin : linCom = Abs.linComOf vk x y limbs ids)
    (hgrouped : Formulas.setsOf ((queryShape vk F).map (·.1)) claims = some sets)
    (hF : PointSetsFixed vk F) :
    sets.length = pointSetCount vk F := by
  obtain ⟨hlen_queries, hqueries_facts⟩ := claimsOf_facts hqueries
  let Qs := queriesOfClaims vk F x y limbs ids claims
  have hlen : (queryShape vk F).length = claims.length := hlen_queries
  -- (1) the names of the reconstructed queries are distinct, from `hgrouped`
  have hzip := setsOf_zip_claims_nodup ((queryShape vk F).map fun s => s.1)
    claims sets hgrouped
  have hshape_nodup :
      ((queryShape vk F).map fun s => (s.1, vk.domain.rotateOmega x s.2)).Nodup := by
    have hzipEq : ((queryShape vk F).map fun s => s.1).zip
        (claims.map fun c => c.1) =
        (queryShape vk F).map fun s => (s.1, vk.domain.rotateOmega x s.2) := by
      apply List.ext_getElem
      · simp [List.length_zip, hlen]
      · intro i h1 h2
        have h1z : i < (((queryShape vk F).map fun s => s.1).zip
            (claims.map fun c => c.1)).length := h1
        have hi_s : i < (queryShape vk F).length := by
          have := h1z
          rw [List.length_zip, List.length_map, List.length_map, min_eq_left (le_of_eq hlen)] at this
          exact this
        have hi_c : i < claims.length := by rw [← hlen]; exact hi_s
        have hs : (queryShape vk F)[i]? = some ((queryShape vk F)[i]) :=
          List.getElem?_eq_getElem hi_s
        have hc : claims[i]? = some (claims[i]) := List.getElem?_eq_getElem hi_c
        have hpt := claimsOf_getElem_point hqueries hs hc
        rw [List.getElem_zip, List.getElem_map, List.getElem_map]
        simp only [List.getElem_map]
        exact Prod.ext rfl hpt
    rw [← hzipEq]
    exact hzip
  have hslots := queriesOfClaims_slots vk F x y limbs ids claims hlen
  have hpoints := queriesOfClaims_points vk F x y limbs ids pr linCom linEval claims hqueries hlen
  have hnames : names Midfall.Reference.Schedule.slotOf Qs.toList =
      (queryShape vk F).map fun s => (s.1, vk.domain.rotateOmega x s.2) := by
    unfold names
    apply List.ext_getElem
    · simp [Qs, queriesOfClaims, List.length_zipWith, hlen]
    · intro i h1 h2
      have h1q : i < Qs.toList.length := by
        simpa [List.length_map] using h1
      have h1s : i < (Qs.toList.map fun q => Midfall.Reference.Schedule.slotOf q.commitment).length := by
        simp only [List.length_map]; exact h1q
      have h1p : i < (Qs.toList.map fun q => q.point).length := by
        simp only [List.length_map]; exact h1q
      have hsi := List.getElem_of_eq hslots h1s
      have hpi := List.getElem_of_eq hpoints h1p
      simp only [List.getElem_map] at hsi hpi
      simp only [List.getElem_map]
      exact Prod.ext hsi hpi
  have hnodup_names : (names Midfall.Reference.Schedule.slotOf Qs.toList).Nodup := by
    rw [hnames]; exact hshape_nodup
  -- (2) the comparison and equal-slot value conditions for `grouping_setsOf`
  have hcomValue_claims : ∀ (i : ℕ) (s : QueryShape) (c : Fr p × G₁ × Fr p),
      (queryShape vk F)[i]? = some s → claims[i]? = some c → s.1 = none →
      c.2.1 = Abs.linComOf vk x y limbs ids := by
    intro i s c hs hc hsn
    have hcf := hqueries_facts i s c hs hc
    rw [hsn] at hcf
    rw [hcf]
    exact hlin
  have hclaims_map : (Qs.toList).map
      (fun q => (q.point, refVal q.commitment, q.eval)) = claims := by
    have hmap_com := map_comValue_queriesOfClaims (vk := vk) (F := F) (x := x) (y := y)
      (limbs := limbs) (ids := ids) (claims := claims) hlen hcomValue_claims
    rw [← hmap_com]
    apply List.map_congr_left
    intro q _
    simp [comValue_eq_refVal]
  have hbeq : ∀ a ∈ Qs.toList, ∀ b ∈ Qs.toList,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) a.commitment b.commitment =
        decide (Midfall.Reference.Schedule.slotOf a.commitment = Midfall.Reference.Schedule.slotOf b.commitment) := by
    intro a ha b hb
    obtain ⟨i1, s1, c1, hs1, hc1, ha'⟩ :=
      queriesOfClaims_mem_facts vk F x y limbs ids claims hlen ha
    obtain ⟨i2, s2, c2, hs2, hc2, hb'⟩ :=
      queriesOfClaims_mem_facts vk F x y limbs ids claims hlen hb
    rw [ha', hb']
    cases hss1 : s1.1 with
    | some sl1 =>
      cases hss2 : s2.1 with
      | some sl2 =>
        simp [queryOfClaim, hss1, hss2, kzgCommitBeq, Midfall.Reference.Schedule.slotOf, linearRef]
        exact beq_eq_decide sl1 sl2
      | none =>
        simp [queryOfClaim, hss1, hss2, kzgCommitBeq, Midfall.Reference.Schedule.slotOf, linearRef]
    | none =>
      cases hss2 : s2.1 with
      | some sl2 =>
        simp [queryOfClaim, hss1, hss2, kzgCommitBeq, Midfall.Reference.Schedule.slotOf, linearRef]
      | none =>
        simp only [queryOfClaim, hss1, hss2, Midfall.Reference.Schedule.slotOf, reduceCtorEq, decide_true]
        have hk : kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) (linearRef vk x y limbs ids)
            (linearRef vk x y limbs ids) = true := by
          simpa [linearRef] using
            (kzgCommitBeq_linear (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
              _ _ _)
        exact hk
  have hcom : ∀ q1 ∈ Qs.toList, ∀ q2 ∈ Qs.toList,
      Midfall.Reference.Schedule.slotOf q1.commitment = Midfall.Reference.Schedule.slotOf q2.commitment →
      refVal q1.commitment = refVal q2.commitment := by
    intro q1 hq1 q2 hq2 hslot
    obtain ⟨i1, s1, c1, hs1, hc1, hq1'⟩ :=
      queriesOfClaims_mem_facts vk F x y limbs ids claims hlen hq1
    obtain ⟨i2, s2, c2, hs2, hc2, hq2'⟩ :=
      queriesOfClaims_mem_facts vk F x y limbs ids claims hlen hq2
    rw [hq1', hq2'] at hslot ⊢
    cases hss1 : s1.1 with
    | some sl1 =>
      cases hss2 : s2.1 with
      | some sl2 =>
        simp [queryOfClaim, hss1, hss2, Midfall.Reference.Schedule.slotOf, linearRef] at hslot
        have hsl : sl1 = sl2 := hslot
        have hf1 := hqueries_facts i1 s1 c1 hs1 hc1
        have hf2 := hqueries_facts i2 s2 c2 hs2 hc2
        rw [hss1] at hf1
        rw [hss2] at hf2
        rw [← hsl] at hf2
        have hceq : c1.2.1 = c2.2.1 := Option.some.inj (hf1.symm.trans hf2)
        simp [queryOfClaim, hss1, hss2, refVal, hceq]
      | none =>
        simp [queryOfClaim, hss1, hss2, Midfall.Reference.Schedule.slotOf, linearRef] at hslot
    | none =>
      cases hss2 : s2.1 with
      | some sl2 =>
        simp [queryOfClaim, hss1, hss2, Midfall.Reference.Schedule.slotOf, linearRef] at hslot
      | none =>
        simp [queryOfClaim, hss1, hss2, refVal]
  -- (3) obtain the concrete grouping and match its point sets with `setsOf`
  obtain ⟨cm, ps, hrun, hG⟩ :=
    Proofs.Grouping.grouping_ok (eqC := kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ))
      (key := Midfall.Reference.Schedule.slotOf) hbeq hnodup_names
  have hgrouping := Opening.grouping_setsOf (G₂ := G₂) (Gₜ := Gₜ) (P := P)
    Qs cm ps hrun hbeq hcom
  have hgrouped_eq : Formulas.setsOf ((queryShape vk F).map (·.1)) claims =
      some (groupingSets cm ps) := by
    have h := hgrouping
    rw [hslots, hclaims_map] at h
    exact h
  have hVeq : sets = groupingSets cm ps := by
    have h := hgrouped
    rw [hgrouped_eq] at h
    exact (Option.some.inj h).symm
  have hVlen : sets.length = ps.size := by
    rw [hVeq]
    simp [groupingSets]
  -- (4) the number of sets of the grouping is `pointSetCount`
  have hshapeAt_rename := rename_shapeNames_eq_shapeAt vk F x
  have hrename_nodup :
      (rename (rotPoint vk x) (shapeNames (queryShape vk F))).Nodup := by
    rw [hshapeAt_rename]
    change ((queryShape vk F).map fun s => (s.1, vk.domain.rotateOmega x s.2)).Nodup
    exact hshape_nodup
  have hpsize : ps.size =
      (Proofs.Grouping.sets (rename (rotPoint vk x) (shapeNames (queryShape vk F)))).length := by
    rw [hG.size_eq, hnames, hshapeAt_rename]
    congr 1
  have hpsAt : pointSetsAt vk F x = some ps.size := by
    have h := pointSetsAt_sets vk F x hrename_nodup
    rw [← hpsize] at h
    exact h
  have hpsCount : ps.size = pointSetCount vk F :=
    pointSetsAt_eq_count (Or.inr hF) hpsAt
  exact hVlen.trans hpsCount


/-! ## The opening evaluation length compatibility -/

/-- **The parsed opening evaluations have as many entries as the abstract verifier's point
    sets**, under `Abs.AcceptsZS`, the scheduled message list, the parsed proof and the key's
    `PointSetsFixed` (inside `KeyOf.shape`). -/
theorem qEvals_length_eq_sets
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    (E : VerifierEnv p G₁ G₂ Gₜ)
    (vk : VerifyingKey (Fr p) G₁) (ch : Challenges (Fr p))
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁)
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (hms : ms.map Msg.slot = schedule vk F)
    (hpr : pr = Abs.parse vk F ms)
    (hK : KeyOf (P := P) C F τ N vk) :
    pr.qEvals.length = V.sets.length := by
  have hlin : V.linCom = Abs.linComOf vk ch.x ch.y pr.limbs V.ids := by
    unfold Abs.linComOf
    exact hA.linCom
  have hslen : V.sets.length = pointSetCount vk F :=
    setsOf_length_eq_pointSetCount (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      vk F ch.x ch.y pr.limbs V.ids pr V.linCom V.linEval V.queries V.sets
      hA.queries hlin hA.grouped hK.shape.pointSets
  have hqlen : pr.qEvals.length = pointSetCount vk F := by
    rw [hpr]
    exact parse_qEvals_length vk F ms hms
  exact hqlen.trans hslen.symm

end Midfall.Security.Assembly
