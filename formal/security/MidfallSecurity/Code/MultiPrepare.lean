import MidfallSecurity.Code.Safe
import MidfallSecurity.Code.Queries
import MidfallSecurity.Opening.Code.Grouping
import MidfallSecurity.Opening.Code.Final
import MidfallSecurity.Opening.Code.Interp

/-!
# Code.MultiPrepare: the multi-open stage never panics except at `kzg/mod.rs:479`

Stage 4 of `Code/NoPanic.lean` (`J-code.md` §5, rows 4a-4c).
-/

set_option autoImplicit false

namespace Midfall.Security.Code

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Security
open Midfall.Proofs.Grouping

variable {p : ℕ} [Fact (Nat.Prime p)]

/-! ### The grouping pass never panics -/

/-- The first pass of `constructIntermediateSets` never panics. -/
theorem pass1_noPanic {F C : Type} [Field F] [BEq F] [LawfulBEq F]
    (eqC : CommitmentReference F C → CommitmentReference F C → Bool) :
    ∀ (qs : List (VerifierQuery F C)) (pts : List F) (cms : List (CD F C)),
      SafeE (fun _ => False) (fun _ => True)
        (constructIntermediateSets.pass1 eqC qs pts cms)
  | [], pts, cms => by
      simp [constructIntermediateSets.pass1]
      trivial
  | q :: qs, pts, cms => by
      rw [Midfall.Proofs.Grouping.pass1_cons]
      cases h : cms.findIdx? (fun cd => eqC cd.commitment q.commitment) with
      | none =>
          simpa only [h] using pass1_noPanic eqC qs (addNew pts q.point)
            (cms ++ [{ CommitmentData.new q.commitment q.commitmentLabel with
              pointIndices := #[(addNew pts q.point).idxOf q.point] }])
      | some pos =>
          have hpos : pos < cms.length := (List.findIdx?_eq_some_iff_getElem.mp h).1
          have hget : cms[pos]? = some cms[pos] := List.getElem?_eq_getElem hpos
          simpa only [h, hget] using by
            split
            · exact trivial
            · exact pass1_noPanic eqC qs _ _

/-- If the first pass succeeds, the names of the queries are distinct and its result satisfies
    the first-pass invariant. -/
theorem pass1_ok_spec {K F C : Type} [DecidableEq K] [Field F] [BEq F] [LawfulBEq F]
    {eqC : CommitmentReference F C → CommitmentReference F C → Bool}
    {key : CommitmentReference F C → K} {qs : List (VerifierQuery F C)}
    (hkey : ∀ a ∈ qs, ∀ b ∈ qs, eqC a.commitment b.commitment =
      decide (key a.commitment = key b.commitment))
    {pts' : List F} {cms' : List (CD F C)}
    (h : constructIntermediateSets.pass1 eqC qs [] [] = .ok (pts', cms')) :
    Inv1 key qs pts' cms' ∧ (names key qs).Nodup := by
  rcases pass1_spec (eqC := eqC) (key := key) qs [] [] [] hkey
      ⟨rfl, rfl, by simp⟩ List.nodup_nil with
    ⟨pts, cms, h1, hI, hn⟩ | ⟨e, he, -⟩
  · rw [h] at h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
    exact ⟨hI, hn⟩
  · rw [h] at he
    cases he

/-- **The grouping never panics**: when the commitment comparison is equality of names on the
    queries, `constructIntermediateSets` either succeeds or returns an ordinary error. -/
theorem constructIntermediateSets_noPanic {K F C : Type} [DecidableEq K] [Field F] [BEq F]
    [LawfulBEq F] {eqC : CommitmentReference F C → CommitmentReference F C → Bool}
    {key : CommitmentReference F C → K} (qs : Array (VerifierQuery F C))
    (hkey : ∀ a ∈ qs.toList, ∀ b ∈ qs.toList, eqC a.commitment b.commitment =
      decide (key a.commitment = key b.commitment)) :
    SafeE (fun _ => False) (fun _ => True)
      (constructIntermediateSets eqC qs) := by
  cases h : constructIntermediateSets.pass1 eqC qs.toList [] [] with
  | error e =>
      unfold constructIntermediateSets
      rw [h]
      simp only [bind, Except.bind]
      cases e with
      | panic s =>
          have hs := pass1_noPanic eqC qs.toList [] []
          rw [h] at hs
          exact absurd hs id
      | error err => trivial
  | ok x =>
      have hspec := pass1_ok_spec (eqC := eqC) (key := key) (qs := qs.toList)
        (by simpa using hkey) h
      obtain ⟨cm, ps, hfull, -⟩ := grouping_ok (key := key) hkey hspec.2
      rw [hfull]
      trivial

section MultiOpen
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

open Midfall.Security.Opening in
private theorem except_mapM_ok_of_forall_exists {α β : Type} {F : α → Except Fault β} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ b, F x = .ok b) → ∃ bs, l.mapM F = .ok bs
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨b, hb⟩ := h x (by simp)
    obtain ⟨bs, hbs⟩ := except_mapM_ok_of_forall_exists (l := l)
      (fun z hz => h z (by simp [hz]))
    refine ⟨b :: bs, ?_⟩
    rw [List.mapM_cons, hb, hbs]
    rfl

open Midfall.Security.Opening in
private theorem evalsInnerProduct_go_ok
    (l : List (Array (Fr p) × Fr p)) (first : Array (Fr p)) :
    (∀ x ∈ l, first.size ≤ x.1.size) →
    ∀ acc : Array (Fr p), acc.size = first.size →
      ∃ res, evalsInnerProduct.go acc l = .ok res ∧ res.size = first.size := by
  induction l with
  | nil =>
    intro _ acc hacc
    refine ⟨acc, ?_, hacc⟩
    rw [evalsInnerProduct.go]
  | cons x rest ih =>
    intro hb acc hacc
    have hx := hb x (by simp)
    have hnot : ¬ x.1.size < acc.size := by omega
    rw [evalsInnerProduct.go, if_neg hnot]
    let summed : Array (Fr p) :=
      (List.zipWith (fun a b => a + b * x.2) acc.toList x.1.toList).toArray
    have hlen : (List.zipWith (fun a b => a + b * x.2) acc.toList x.1.toList).length = first.size := by
      rw [List.length_zipWith, Array.length_toList, Array.length_toList, hacc]
      exact Nat.min_eq_left hx
    have hsize : summed.size = first.size := by
      simpa [summed] using hlen
    obtain ⟨res, hres, hresSize⟩ := ih (fun y hy => hb y (by simp [hy])) summed hsize
    exact ⟨res, hres, hresSize⟩

private theorem evalsInnerProduct_ok_of_const
    (evs : Array (Array (Fr p))) (pw : List (Fr p))
    (hpos : 0 < evs.size)
    (hconst : ∀ a ∈ evs.toList, ∀ b ∈ evs.toList, a.size = b.size) :
    ∃ res, evalsInnerProduct evs pw = .ok res := by
  unfold evalsInnerProduct
  have h0 : evs[0]? = some (evs[0]'hpos) := Array.getElem?_eq_getElem hpos
  rw [h0]
  dsimp only
  have hfirst : evs[0]'hpos ∈ evs.toList := by
    simpa using Array.getElem_mem_toList (h := hpos)
  have hb : ∀ x ∈ List.zip evs.toList pw, (evs[0]'hpos).size ≤ x.1.size := by
    intro x hx
    have hmem := (List.of_mem_zip hx).1
    have := hconst x.1 hmem (evs[0]'hpos) hfirst
    omega
  have hacc : ((List.replicate (evs[0]'hpos).size (0 : Fr p)).toArray).size =
      (evs[0]'hpos).size := by simp
  obtain ⟨res, hres, -⟩ := evalsInnerProduct_go_ok (List.zip evs.toList pw)
    (evs[0]'hpos) hb ((List.replicate (evs[0]'hpos).size (0 : Fr p)).toArray) hacc
  exact ⟨res, hres⟩

private theorem buildQ_step_ok
    (ps : Array (Array (Fr p)))
    (st : Array (Array (MSMKZG (Fr p) G₁)) × Array (Array (Array (Fr p))))
    {cd : CD (Fr p) G₁}
    (hterm : ∃ terms, cd.commitment.asTerms = .ok terms)
    (hidx : cd.setIndex < ps.size)
    (hsz1 : st.1.size = ps.size) (hsz2 : st.2.size = ps.size)
    (heq : ∀ i < ps.size, (st.1.getD i #[]).size = (st.2.getD i #[]).size)
    (hwf : ∀ i, ∀ m ∈ (st.1.getD i #[]).toList, m.Wf) :
    ∃ st', Midfall.Security.Opening.BuildQAux.step st cd = .ok st' ∧
      st'.1.size = ps.size ∧ st'.2.size = ps.size ∧
      (∀ i < ps.size, (st'.1.getD i #[]).size = (st'.2.getD i #[]).size) ∧
      (∀ i, ∀ m ∈ (st'.1.getD i #[]).toList, m.Wf) ∧
      ∀ s, (st'.2.getD s #[]).toList =
        (st.2.getD s #[]).toList ++ (if cd.setIndex = s then [cd.evals] else []) := by
  obtain ⟨terms, hterms⟩ := hterm
  have hi1 : cd.setIndex < st.1.size := by rw [hsz1]; exact hidx
  have hi2 : cd.setIndex < st.2.size := by rw [hsz2]; exact hidx
  let st' : Array (Array (MSMKZG (Fr p) G₁)) × Array (Array (Array (Fr p))) :=
    (arraySetD st.1 cd.setIndex ((st.1.getD cd.setIndex #[]).push
        (Midfall.Security.Opening.BuildQAux.msmOf cd terms)),
      arraySetD st.2 cd.setIndex ((st.2.getD cd.setIndex #[]).push cd.evals))
  refine ⟨st', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Midfall.Security.Opening.BuildQAux.step
    rw [hterms]
    simp only [bind, Except.bind]
    rw [if_pos hi1]
    rfl
  · simp [st', Midfall.Security.Opening.BuildQAux.size_arraySetD, hsz1]
  · simp [st', Midfall.Security.Opening.BuildQAux.size_arraySetD, hsz2]
  · intro i hi
    simp only [st', Midfall.Security.Opening.BuildQAux.getD_arraySetD _ _ _ _ hi1,
      Midfall.Security.Opening.BuildQAux.getD_arraySetD _ _ _ _ hi2]
    by_cases hci : cd.setIndex = i
    · simp only [hci, if_true, Array.size_push]
      exact congrArg (· + 1) (heq i hi)
    · simp only [hci, if_false]
      exact heq i hi
  · intro i m hm
    rw [Midfall.Security.Opening.BuildQAux.getD_arraySetD _ _ _ _ hi1] at hm
    by_cases hci : cd.setIndex = i
    · simp only [hci, if_true, Array.toList_push, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hwf i m hm
      · exact (Midfall.Security.Opening.BuildQAux.foldl_wf_eval _).1
    · simp only [hci, if_false] at hm
      exact hwf i m hm
  · intro s
    simp only [st', Midfall.Security.Opening.BuildQAux.getD_arraySetD _ _ _ _ hi2]
    by_cases hcs : cd.setIndex = s
    · simp only [hcs, if_true, Array.toList_push, List.append_assoc, List.singleton_append]
    · simp only [hcs, if_false, List.append_nil]

private theorem fold_buildQ_ok
    (ps : Array (Array (Fr p))) (l : List (CD (Fr p) G₁))
    (st : Array (Array (MSMKZG (Fr p) G₁)) × Array (Array (Array (Fr p))))
    (hterm : ∀ cd ∈ l, ∃ terms, cd.commitment.asTerms = .ok terms)
    (hidx : ∀ cd ∈ l, cd.setIndex < ps.size)
    (hsz1 : st.1.size = ps.size) (hsz2 : st.2.size = ps.size)
    (heq : ∀ i < ps.size, (st.1.getD i #[]).size = (st.2.getD i #[]).size)
    (hwf : ∀ i, ∀ m ∈ (st.1.getD i #[]).toList, m.Wf) :
    ∃ st', l.foldlM Midfall.Security.Opening.BuildQAux.step st = .ok st' ∧
      st'.1.size = ps.size ∧ st'.2.size = ps.size ∧
      (∀ i < ps.size, (st'.1.getD i #[]).size = (st'.2.getD i #[]).size) ∧
      (∀ i, ∀ m ∈ (st'.1.getD i #[]).toList, m.Wf) ∧
      ∀ s, (st'.2.getD s #[]).toList =
        (st.2.getD s #[]).toList ++ (l.filter (fun cd => cd.setIndex == s)).map (·.evals) := by
  induction l generalizing st with
  | nil =>
    exact ⟨st, rfl, hsz1, hsz2, heq, hwf, fun s => by simp⟩
  | cons cd rest ih =>
    obtain ⟨st1, hstep, hs1, hs2, heq1, hwf1, hget1⟩ :=
      buildQ_step_ok ps st (hterm cd (by simp)) (hidx cd (by simp)) hsz1 hsz2 heq hwf
    obtain ⟨st2, hrest, hs1', hs2', heq2, hwf2, hget2⟩ :=
      ih st1 (fun c hc => hterm c (by simp [hc])) (fun c hc => hidx c (by simp [hc]))
        hs1 hs2 heq1 hwf1
    refine ⟨st2, ?_, hs1', hs2', heq2, hwf2, fun s => ?_⟩
    · rw [List.foldlM_cons, hstep]
      simp only [bind, Except.bind]
      exact hrest
    · rw [hget2 s, hget1 s]
      by_cases hcs : cd.setIndex = s <;> simp [hcs]


private theorem evalsInnerProduct_result_size
    {evs : Array (Array (Fr p))} {pw : List (Fr p)} {res : Array (Fr p)}
    (h : evalsInnerProduct evs pw = .ok res) (hpos : 0 < evs.size) :
    res.size = (evs[0]'hpos).size := by
  unfold evalsInnerProduct at h
  rw [Array.getElem?_eq_getElem hpos] at h
  dsimp only at h
  have hgo := Midfall.Security.Opening.BuildQAux.go_sound _ _ res h
  simpa using hgo.1

private theorem buildQ_ok_of_grouping
    {K : Type} [DecidableEq K] (key : CommitmentReference (Fr p) G₁ → K)
    (F : Features) (fc : FieldConsts (Fr p)) (x1 : Fr p)
    (qs : Array (VerifierQuery (Fr p) G₁)) (cm : Array (CD (Fr p) G₁))
    (ps : Array (Array (Fr p)))
    (hnd : (Midfall.Proofs.Grouping.names key qs.toList).Nodup)
    (hG : Midfall.Proofs.Grouping.IsGrouping key qs.toList cm ps)
    (hterm : ∀ cd ∈ cm.toList, ∃ terms, cd.commitment.asTerms = .ok terms) :
    ∃ qc qe pts,
      MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F fc x1 cm ps = .ok (qc, qe, pts) ∧
      qc.size = ps.size ∧ qe.size = ps.size ∧ pts.size = ps.size ∧
      (∀ m ∈ qc.toList, m.Wf) ∧
      (∀ i < ps.size, (qe.getD i #[]).size = (pts.getD i #[]).size) ∧
      (∀ i < ps.size, (pts.getD i #[]).toList.Nodup) := by
  classical
  let L := Midfall.Proofs.Grouping.names key qs.toList
  have hsetseq : cm.toList.map (fun cd => key cd.commitment) =
      Midfall.Proofs.Grouping.keys L := hG.keys
  have hidx : ∀ cd ∈ cm.toList, cd.setIndex < ps.size := by
    intro cd hcd
    have hk : key cd.commitment ∈ Midfall.Proofs.Grouping.keys L := by
      rw [← hsetseq]
      exact List.mem_map_of_mem hcd
    have hmem := Midfall.Proofs.Grouping.numbers_mem_sets hk
    have hidxlt : (Midfall.Proofs.Grouping.sets L).idxOf
        (Midfall.Proofs.Grouping.numbers L (key cd.commitment)) <
        (Midfall.Proofs.Grouping.sets L).length :=
      List.idxOf_lt_length_of_mem hmem
    rw [hG.index cd hcd, hG.size_eq]
    simpa [L] using hidxlt
  have hset_nd : (Midfall.Proofs.Grouping.sets L).Nodup :=
    Midfall.Proofs.Grouping.firsts_nodup _
  have hslot_nonempty : ∀ s < ps.size,
      ∃ cd ∈ cm.toList, cd.setIndex = s := by
    intro s hs
    have hslen : s < (Midfall.Proofs.Grouping.sets L).length := by
      rw [← hG.size_eq]; exact hs
    let st : List ℕ := (Midfall.Proofs.Grouping.sets L)[s]'hslen
    have hstmem : st ∈ Midfall.Proofs.Grouping.sets L := List.getElem_mem hslen
    have hstfirst : st ∈ Midfall.Proofs.Grouping.firsts
        ((Midfall.Proofs.Grouping.keys L).map (Midfall.Proofs.Grouping.numbers L)) := by
      simpa [Midfall.Proofs.Grouping.sets] using hstmem
    have hstmap := (Midfall.Proofs.Grouping.mem_firsts).mp hstfirst
    obtain ⟨k, hk, hkst⟩ := List.mem_map.mp hstmap
    have hkimg : k ∈ cm.toList.map (fun cd => key cd.commitment) := by
      rw [hsetseq]; exact hk
    obtain ⟨cd, hcd, hcdk⟩ := List.mem_map.mp hkimg
    refine ⟨cd, hcd, ?_⟩
    rw [hG.index cd hcd]
    have hnum_eq : Midfall.Proofs.Grouping.numbers L (key cd.commitment) = st := by
      rw [hcdk]; exact hkst
    rw [hnum_eq]
    subst st
    exact hset_nd.idxOf_getElem s hslen
  have hmem_size_eq : ∀ cd1 ∈ cm.toList, ∀ cd2 ∈ cm.toList,
      cd1.setIndex = cd2.setIndex → cd1.evals.size = cd2.evals.size := by
    intro cd1 hcd1 cd2 hcd2 hs
    rw [hG.size cd1 hcd1, hG.size cd2 hcd2]
    have hk1 : Midfall.Proofs.Grouping.numbers L (key cd1.commitment) ∈
        Midfall.Proofs.Grouping.sets L :=
      Midfall.Proofs.Grouping.numbers_mem_sets (by
        rw [← hsetseq]; exact List.mem_map_of_mem hcd1)
    have hk2 : Midfall.Proofs.Grouping.numbers L (key cd2.commitment) ∈
        Midfall.Proofs.Grouping.sets L :=
      Midfall.Proofs.Grouping.numbers_mem_sets (by
        rw [← hsetseq]; exact List.mem_map_of_mem hcd2)
    have hidx1 := hG.index cd1 hcd1
    have hidx2 := hG.index cd2 hcd2
    have hget' : (Midfall.Proofs.Grouping.sets L).idxOf
        (Midfall.Proofs.Grouping.numbers L (key cd1.commitment)) =
        (Midfall.Proofs.Grouping.sets L).idxOf
        (Midfall.Proofs.Grouping.numbers L (key cd2.commitment)) :=
      hidx1.symm.trans (hs.trans hidx2)
    calc (Midfall.Proofs.Grouping.numbers L (key cd1.commitment)).length
        = ((Midfall.Proofs.Grouping.sets L).getD
            ((Midfall.Proofs.Grouping.sets L).idxOf
              (Midfall.Proofs.Grouping.numbers L (key cd1.commitment))) []).length := by
            rw [Midfall.Proofs.Grouping.getD_idxOf (d := []) hk1]
      _ = ((Midfall.Proofs.Grouping.sets L).getD
            ((Midfall.Proofs.Grouping.sets L).idxOf
              (Midfall.Proofs.Grouping.numbers L (key cd2.commitment))) []).length := by
            rw [hget']
      _ = (Midfall.Proofs.Grouping.numbers L (key cd2.commitment)).length := by
            rw [Midfall.Proofs.Grouping.getD_idxOf (d := []) hk2]
  have hps_nodup : ∀ s < ps.size, (ps.getD s #[]).toList.Nodup := by
    intro s hs
    have hs_ord : s ∈ Midfall.Proofs.Grouping.order L := by
      rw [Midfall.Proofs.Grouping.mem_order]
      have : s < (Midfall.Proofs.Grouping.sets L).length := by
        rw [← hG.size_eq]; exact hs
      exact this
    obtain ⟨e, he, hk, hpt⟩ := Midfall.Proofs.Grouping.group_nonempty (L := L) hs_ord
    have hgp : (Midfall.Proofs.Grouping.groupPoints L s).Nodup :=
      (Midfall.Proofs.Grouping.groupPoints_of_key hnd hk).1
    have hget : ps.getD s #[] = (Midfall.Proofs.Grouping.groupPoints L s).toArray :=
      hG.getD s
    rw [hget]
    simpa using hgp
  let st0 : Array (Array (MSMKZG (Fr p) G₁)) × Array (Array (Array (Fr p))) :=
    (arrayReplicate ps.size (#[] : Array (MSMKZG (Fr p) G₁)),
     arrayReplicate ps.size (#[] : Array (Array (Fr p))))
  have hsz0_1 : st0.1.size = ps.size := by simp [st0, arrayReplicate]
  have hsz0_2 : st0.2.size = ps.size := by simp [st0, arrayReplicate]
  have hget0_1 : ∀ i, st0.1.getD i #[] = #[] := fun i => by
    simpa [st0] using (Midfall.Security.Opening.BuildQAux.getD_replicate (A := MSMKZG (Fr p) G₁) ps.size i)
  have hget0_2 : ∀ i, st0.2.getD i #[] = #[] := fun i => by
    simpa [st0] using (Midfall.Security.Opening.BuildQAux.getD_replicate (A := Array (Fr p)) ps.size i)
  have heq0 : ∀ i < ps.size, (st0.1.getD i #[]).size = (st0.2.getD i #[]).size := by
    intro i hi
    rw [hget0_1 i, hget0_2 i]
    rfl
  have hwf0 : ∀ i, ∀ m ∈ (st0.1.getD i #[]).toList, m.Wf := by
    intro i m hm
    rw [hget0_1 i] at hm
    simp at hm
  obtain ⟨st', hfold, hsz1, hsz2, heq, hwf', hget⟩ :=
    fold_buildQ_ok ps cm.toList st0 hterm hidx hsz0_1 hsz0_2 heq0 hwf0
  simp only [hget0_2, Array.toList_empty, List.nil_append] at hget
  let n : ℕ := (st'.1.toList.map fun v => v.size).foldl (init := 0) max
  have hsize_lists : st'.1.toList.map (fun v => v.size) =
      st'.2.toList.map (fun v => v.size) := by
    apply List.ext_getElem
    · simp [hsz1, hsz2]
    · intro i h1 h2
      have hi : i < ps.size := by
        have := h2
        simp only [List.length_map, Array.length_toList, hsz2] at this
        exact this
      simp only [List.getElem_map]
      have hi1 : i < st'.1.size := by rw [hsz1]; exact hi
      have hi2 : i < st'.2.size := by rw [hsz2]; exact hi
      have e1 : st'.1.toList[i] = st'.1.getD i #[] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1, Option.getD_some]
        rfl
      have e2 : st'.2.toList[i] = st'.2.getD i #[] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi2, Option.getD_some]
        rfl
      rw [e1, e2]
      exact heq i hi
  have hmax : n = (st'.2.toList.map fun v => v.size).foldl (init := 0) max := by
    simp [n, hsize_lists]
  have hguard : n ≥ (st'.2.toList.map fun v => v.size).foldl (init := 0) max := by
    rw [← hmax]
  let w : ℕ → Fr p := fun j => Midfall.Security.Opening.weight F fc x1 j
  let pw : List (Fr p) := (List.range n).map w
  have hpow_eq : (if F.truncatedChallenges then truncatedPowers fc.numBits x1 n
      else powers x1 n) = pw := by
    simpa [pw, w] using Midfall.Security.Opening.BuildQAux.weights_list F fc x1 n
  have hmapM : ∃ E, st'.2.toList.mapM (fun evs => evalsInnerProduct evs pw) = .ok E := by
    apply except_mapM_ok_of_forall_exists
    intro evs hevs
    obtain ⟨i, hi, heq_i⟩ := List.mem_iff_getElem.mp hevs
    have hi_ps : i < ps.size := by
      have := hi
      simp only [Array.length_toList, hsz2] at this
      exact this
    have hi2 : i < st'.2.size := by rw [hsz2]; exact hi_ps
    have hgetD_eq : evs = st'.2.getD i #[] := by
      rw [← heq_i]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi2, Option.getD_some]
      rfl
    subst hgetD_eq
    obtain ⟨cd0, hcd0, hcd0idx⟩ := hslot_nonempty i hi_ps
    have hmem_nonempty : (cm.toList.filter (fun cd => cd.setIndex == i)).map (·.evals) ≠ [] := by
      intro hnil
      have hmemmap : cd0.evals ∈ (cm.toList.filter (fun cd => cd.setIndex == i)).map (·.evals) := by
        apply List.mem_map.mpr
        refine ⟨cd0, ?_, rfl⟩
        rw [List.mem_filter]
        exact ⟨hcd0, by simp [hcd0idx]⟩
      rw [hnil] at hmemmap
      exact List.not_mem_nil hmemmap
    have hget_i : (st'.2.getD i #[]).toList =
        (cm.toList.filter (fun cd => cd.setIndex == i)).map (·.evals) := by
      simpa using hget i
    have hpos : 0 < (st'.2.getD i #[]).size := by
      have hposlen : 0 < ((cm.toList.filter (fun cd => cd.setIndex == i)).map (·.evals)).length :=
        List.length_pos_iff_ne_nil.mpr hmem_nonempty
      have := congrArg List.length hget_i
      rw [Array.length_toList] at this
      omega
    have hconst : ∀ a ∈ (st'.2.getD i #[]).toList, ∀ b ∈ (st'.2.getD i #[]).toList,
        a.size = b.size := by
      intro a ha b hb
      rw [hget_i] at ha hb
      obtain ⟨cda, hcda, rfl⟩ := List.mem_map.mp ha
      obtain ⟨cdb, hcdb, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_filter] at hcda hcdb
      have h1 : cda.setIndex = i := by simpa using hcda.2
      have h2 : cdb.setIndex = i := by simpa using hcdb.2
      exact hmem_size_eq cda hcda.1 cdb hcdb.1 (h1.trans h2.symm)
    exact evalsInnerProduct_ok_of_const (st'.2.getD i #[]) pw hpos hconst
  obtain ⟨E, hE⟩ := hmapM
  let pwA : Array (Fr p) := pw.toArray
  let xs1 : Array (MSMKZG (Fr p) G₁) :=
    st'.1.map fun msms => msmInnerProduct msms pwA
  let qc := ((Midfall.Security.Opening.setOrder ps).filterMap fun i => xs1[i]?).toArray
  let qe := ((Midfall.Security.Opening.setOrder ps).filterMap fun i => E.toArray[i]?).toArray
  let pts := ((Midfall.Security.Opening.setOrder ps).filterMap fun i => ps[i]?).toArray
  have hElen : E.length = ps.size := by
    calc E.length = st'.2.toList.length :=
          (Midfall.Security.Opening.BuildQAux.mapM_sound hE).length_eq.symm
      _ = ps.size := by rw [Array.length_toList, hsz2]
  have hxs1size : xs1.size = ps.size := by simp [xs1, hsz1]
  have hqcs : qc.size = ps.size := by
    simpa [qc, hxs1size] using
      (Midfall.Security.Opening.BuildQAux.perm_spec ps xs1 hxs1size MSMKZG.init).1
  have hqes : qe.size = ps.size := by
    simpa [qe, hElen] using
      (Midfall.Security.Opening.BuildQAux.perm_spec ps E.toArray (by simp [hElen]) #[]).1
  have hpss : pts.size = ps.size := by
    simpa [pts] using
      (Midfall.Security.Opening.BuildQAux.perm_spec ps ps rfl #[]).1
  have hbuild : MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F fc x1 cm ps = .ok (qc, qe, pts) := by
    unfold MultiPrepare.buildQ
    extract_lets stp order perm
    have hstep : stp = Midfall.Security.Opening.BuildQAux.step := by
      funext st cd
      obtain ⟨lab, com, si, pi, ev⟩ := cd
      cases com <;> rfl
    have hperm : ∀ {α : Type} (xs : Array α),
        perm xs = ((Midfall.Security.Opening.setOrder ps).filterMap fun i => xs[i]?).toArray :=
      fun _ => rfl
    have hcond : List.foldl max 0 (List.map (fun v => v.size) st'.1.toList) ≥
        List.foldl max 0 (List.map (fun v => v.size) st'.2.toList) := by
      change n ≥ List.foldl max 0 (List.map (fun v => v.size) st'.2.toList)
      rw [← hmax]
    rw [hstep, hfold]
    simp only [bind, Except.bind, hcond, ↓reduceIte]
    have hM : List.mapM (fun evs =>
        evalsInnerProduct evs (if F.truncatedChallenges then
          truncatedPowers fc.numBits x1 n else powers x1 n)) st'.2.toList = .ok E := by
      rw [hpow_eq]
      exact hE
    rw [hM]
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · have hpow_inline : (if F.truncatedChallenges then
          truncatedPowers fc.numBits x1
            (List.foldl max 0 (List.map (fun v => v.size) st'.1.toList))
        else powers x1
            (List.foldl max 0 (List.map (fun v => v.size) st'.1.toList))) = pw := by
        simpa [n, pw] using hpow_eq
      simp [qc, xs1, pwA, hperm, hpow_inline]
    · simp [qe, hperm]
    · simp [pts, hperm]
  -- Wf of every output MSM
  have hqcWf : ∀ m ∈ qc.toList, m.Wf := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have hk' : k < qc.size := by simpa using hk
    have hkp : k < ps.size := by rw [← hqcs]; exact hk'
    have hklist : k < qc.toList.length := by simpa using hk'
    have hgetq : qc.getD k MSMKZG.init = qc.toList[k] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk']
      rw [Array.getElem_toList (h := hklist)]
      simp
    have hpermq := (Midfall.Security.Opening.BuildQAux.perm_spec ps xs1 hxs1size
      MSMKZG.init).2 k hkp
    have hqget : qc.getD k MSMKZG.init = xs1.getD ((Midfall.Security.Opening.setOrder ps).getD k 0) MSMKZG.init := by
      simpa [qc] using hpermq
    rw [← hgetq, hqget]
    rw [Midfall.Security.Opening.BuildQAux.getD_map_of_lt st'.1
      (fun msms => msmInnerProduct msms pwA) (#[]) MSMKZG.init
      (by rw [hsz1]; exact Midfall.Security.Opening.BuildQAux.setOrder_getD_lt ps hkp)]
    exact (Midfall.Security.Opening.msmInnerProduct_eval (st'.1.getD _ #[]) pwA (fun m hm => hwf' _ m hm)).1
  -- sizes of the batched evaluation vectors
  have hqeSize : ∀ i < ps.size, (qe.getD i #[]).size = (pts.getD i #[]).size := by
    intro i hi
    set s := (Midfall.Security.Opening.setOrder ps).getD i 0 with hsdef
    have hs : s < ps.size := Midfall.Security.Opening.BuildQAux.setOrder_getD_lt ps hi
    have hsE : s < E.length := by rw [hElen]; exact hs
    have hsToList : s < st'.2.toList.length := by
      rw [Array.length_toList, hsz2]; exact hs
    have hpermE := (Midfall.Security.Opening.BuildQAux.perm_spec ps E.toArray
      (by simp [hElen]) #[]).2 i hi
    have hpermP := (Midfall.Security.Opening.BuildQAux.perm_spec ps ps rfl #[]).2 i hi
    have hqesD : qe.getD i #[] = E.toArray.getD s #[] := by
      simpa [qe, hsdef] using hpermE
    have hptsD : pts.getD i #[] = ps.getD s #[] := by
      simpa [pts, hsdef] using hpermP
    have hEget : E.toArray.getD s #[] = E.get ⟨s, hsE⟩ := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hsE)]
      simp [List.get_eq_getElem]
    obtain ⟨cd0, hcd0, hcd0idx⟩ := hslot_nonempty s hs
    have hmem_ne : (cm.toList.filter (fun cd => cd.setIndex == s)).map (·.evals) ≠ [] := by
      intro hnil
      have hmem : cd0.evals ∈ (cm.toList.filter (fun cd => cd.setIndex == s)).map (·.evals) := by
        apply List.mem_map.mpr
        refine ⟨cd0, ?_, rfl⟩
        rw [List.mem_filter]
        exact ⟨hcd0, by simp [hcd0idx]⟩
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
    have hslot_arr : st'.2.toList.get ⟨s, hsToList⟩ = st'.2.getD s #[] := by
      simp [Array.getD_eq_getD_getElem?, List.get_eq_getElem, Array.getElem?_eq_getElem
        (by rw [hsz2]; exact hs)]
    have hslot_toList : (st'.2.toList.get ⟨s, hsToList⟩).toList =
        (cm.toList.filter (fun cd => cd.setIndex == s)).map (·.evals) := by
      rw [hslot_arr]
      exact hget s
    have hslot_ne : (st'.2.toList.get ⟨s, hsToList⟩).toList ≠ [] := by
      rw [hslot_toList]
      exact hmem_ne
    have hslot_pos : 0 < (st'.2.toList.get ⟨s, hsToList⟩).size := by
      rw [← Array.length_toList]
      exact List.length_pos_iff_ne_nil.mpr hslot_ne
    have hslot_eval_size : ∀ cd ∈ cm.toList, cd.setIndex = s →
        cd.evals.size = (ps.getD s #[]).size := by
      intro cd hcd hcds
      have hkeymem : key cd.commitment ∈ Midfall.Proofs.Grouping.keys L := by
        rw [← hsetseq]
        exact List.mem_map_of_mem hcd
      have hnums := Midfall.Proofs.Grouping.numbers_mem_sets hkeymem
      have hidx_eq : s = (Midfall.Proofs.Grouping.sets L).idxOf
          (Midfall.Proofs.Grouping.numbers L (key cd.commitment)) := by
        rw [← hcds, hG.index cd hcd]
      have hgetset : (Midfall.Proofs.Grouping.sets L).getD s [] =
          Midfall.Proofs.Grouping.numbers L (key cd.commitment) := by
        rw [hidx_eq]
        exact Midfall.Proofs.Grouping.getD_idxOf (d := []) hnums
      have hps_size : (ps.getD s #[]).size =
          (Midfall.Proofs.Grouping.groupPoints L s).length := by
        rw [show ps.getD s #[] =
          (Midfall.Proofs.Grouping.groupPoints L s).toArray from hG.getD s]
        simp
      rw [hps_size, Midfall.Proofs.Grouping.groupPoints_length, hgetset]
      simpa [L] using hG.size cd hcd
    have hfirst_mem : (st'.2.toList.get ⟨s, hsToList⟩)[0]'hslot_pos ∈
        (st'.2.toList.get ⟨s, hsToList⟩).toList :=
      Array.getElem_mem_toList (h := hslot_pos)
    rw [hslot_toList] at hfirst_mem
    obtain ⟨cdf, hcdf_mem, hcdf_eq⟩ := List.mem_map.mp hfirst_mem
    rw [List.mem_filter] at hcdf_mem
    have hcdfs : cdf.setIndex = s := by simpa using hcdf_mem.2
    have hfirst_size : ((st'.2.toList.get ⟨s, hsToList⟩)[0]'hslot_pos).size =
        (ps.getD s #[]).size := by
      rw [← hcdf_eq]
      exact hslot_eval_size cdf hcdf_mem.1 hcdfs
    have hrel := (Midfall.Security.Opening.BuildQAux.mapM_sound hE).get hsToList hsE
    have hres_size : (E.get ⟨s, hsE⟩).size = (ps.getD s #[]).size := by
      rw [evalsInnerProduct_result_size hrel hslot_pos, hfirst_size]
    rw [hqesD, hEget, hptsD]
    exact hres_size
  have hptsNodup : ∀ i < ps.size, (pts.getD i #[]).toList.Nodup := by
    intro i hi
    have hpermP := (Midfall.Security.Opening.BuildQAux.perm_spec ps ps rfl #[]).2 i hi
    have hptsD : pts.getD i #[] = ps.getD ((Midfall.Security.Opening.setOrder ps).getD i 0) #[] := by
      simpa [pts] using hpermP
    rw [hptsD]
    exact hps_nodup _ (Midfall.Security.Opening.BuildQAux.setOrder_getD_lt ps hi)
  exact ⟨qc, qe, pts, hbuild, hqcs, hqes, hpss, hqcWf, hqeSize, hptsNodup⟩


private theorem asTerms_ok_of_queryWf {F C : Type} [One F] {q : VerifierQuery F C}
    (h : QueryWf q) : ∃ terms, q.commitment.asTerms = .ok terms := by
  cases hc : q.commitment with
  | onePiece slot com =>
      refine ⟨#[(1, com)], ?_⟩
      simp [CommitmentReference.asTerms, hc]
  | linear pts scs labels =>
      have hsz : pts.size = scs.size := by
        simpa [QueryWf, hc] using h
      have hne : (pts.size != scs.size) = false := by simp [hsz]
      refine ⟨((List.zip pts.toList scs.toList).map fun (p, s) => (s, p)).toArray, ?_⟩
      simp [CommitmentReference.asTerms, hc, hne]

open Classical in
private theorem constructIntermediateSets_safe_with_grouping
    (queries : Array (VerifierQuery (Fr p) G₁)) :
    SafeE (fun _ => False)
      (fun cmps => (Midfall.Proofs.Grouping.names
          (Midfall.Security.Opening.comKey (G₁ := G₁)) queries.toList).Nodup ∧
        Midfall.Proofs.Grouping.IsGrouping
          (Midfall.Security.Opening.comKey (G₁ := G₁)) queries.toList cmps.1 cmps.2)
      (constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) queries) := by
  have hkey : ∀ a ∈ queries.toList, ∀ b ∈ queries.toList,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) a.commitment b.commitment =
        decide (Midfall.Security.Opening.comKey (G₁ := G₁) a.commitment =
          Midfall.Security.Opening.comKey (G₁ := G₁) b.commitment) :=
    fun a _ b _ => Midfall.Security.Opening.kzgCommitBeq_eq_decide _ _
  cases h : constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) queries with
  | error e =>
      cases e with
      | panic s =>
          have hs := constructIntermediateSets_noPanic
            (key := Midfall.Security.Opening.comKey (G₁ := G₁)) queries hkey
          rw [h] at hs
          exact absurd hs id
      | error err => trivial
  | ok cmps =>
      exact Midfall.Security.Opening.grouping_sound queries cmps.1 cmps.2 h

private theorem lagrangeInterpolate_ok_of_nodup (points evals : Array (Fr p))
    (hsize : points.size = evals.size) (hnd : points.toList.Nodup) :
    ∃ c, lagrangeInterpolate points evals = .ok c := by
  rcases Nat.eq_zero_or_pos points.size with h0 | hn
  · have hp0 : points = #[] := Array.eq_empty_of_size_eq_zero h0
    have he0 : evals = #[] := Array.eq_empty_of_size_eq_zero (by omega)
    subst hp0
    subst he0
    refine ⟨#[], ?_⟩
    simp [lagrangeInterpolate, lagrangeGo, batchInvert, lagrangeReshape]
  · let ptFn : ℕ → Fr p := fun k => points.getD k 0
    let evFn : ℕ → Fr p := fun k => evals.getD k 0
    have hp_eq : ((List.range points.size).map ptFn).toArray = points :=
      Midfall.Security.Opening.interp_array_eq_range points
    have he_eq : ((List.range points.size).map evFn).toArray = evals := by
      rw [hsize]
      exact Midfall.Security.Opening.interp_array_eq_range evals
    have hp_list : (List.range points.size).map ptFn = points.toList := by
      have := congrArg Array.toList hp_eq
      simpa using this
    have hd : ((List.range points.size).map ptFn).Nodup := by
      rw [hp_list]
      exact hnd
    obtain ⟨c, hlag, -⟩ := Midfall.Proofs.Algebra.interp_eval points.size hn ptFn evFn 0 hd
    refine ⟨c, ?_⟩
    rw [hp_eq, he_eq] at hlag
    exact hlag

private theorem evalPolynomial_numThreads_ok (poly : Array (Fr p)) (x : Fr p) :
    ∃ y, evalPolynomial numThreads poly x = .ok y := by
  unfold evalPolynomial
  simp only [numThreads]
  by_cases h : poly.size * 2 < 1
  · exact ⟨evaluate poly x, by simp [h, pure, Except.pure]⟩
  · simp only [h, ↓reduceIte, Nat.one_ne_zero, pure, Except.pure]
    exact ⟨_, rfl⟩

private theorem fEval_step_safe (points evals : Array (Fr p)) (x2 x3 proofEval acc : Fr p)
    (hsize : points.size = evals.size) (hnd : points.toList.Nodup) :
    SafeE (· = "proofs/src/poly/kzg/mod.rs:479") (fun _ => True)
      (do
        let rPoly ← lagrangeInterpolate points evals
        let rEval ← evalPolynomial numThreads rPoly x3
        let den := points.foldl (init := 1) fun a p => a * (x3 - p)
        match invert den with
        | none => throw (Fault.panic "proofs/src/poly/kzg/mod.rs:479")
        | some denInv => pure (acc * x2 + (proofEval - rEval) * denInv)) := by
  obtain ⟨c, hc⟩ := lagrangeInterpolate_ok_of_nodup points evals hsize hnd
  obtain ⟨rEval, hr⟩ := evalPolynomial_numThreads_ok c x3
  rw [hc]
  simp only [bind, Except.bind]
  rw [hr]
  simp only [bind, Except.bind]
  set den := points.foldl (init := 1) fun a p => a * (x3 - p)
  by_cases hden : den = 0
  · have hinv : invert den = none := by simp [invert, hden]
    rw [hinv]
    simp [throw, throwThe, MonadExceptOf.throw, SafeE]
  · have hinv : invert den = some den⁻¹ := by simp [invert, hden]
    rw [hinv]
    simp [pure, Except.pure, SafeE]

private theorem fEval_safe (pts qe : Array (Array (Fr p))) (us : List (Fr p)) (x2 x3 : Fr p)
    (hq : qe.size = pts.size)
    (hsize : ∀ i < pts.size, (qe.getD i #[]).size = (pts.getD i #[]).size)
    (hnd : ∀ i < pts.size, (pts.getD i #[]).toList.Nodup) :
    SafeE (· = "proofs/src/poly/kzg/mod.rs:479") (fun _ => True)
      (MultiPrepare.fEval pts qe us x2 x3) := by
  unfold MultiPrepare.fEval
  refine SafeE.foldlM (l := ((pts.toList.zip qe.toList).zip us).reverse) (init := (0 : Fr p))
    (I := fun _ _ => True) (h0 := trivial) ?_
  intro pre x b hx _
  rw [List.mem_reverse] at hx
  rcases x with ⟨⟨points, evals⟩, proofEval⟩
  obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hx
  have hlen := hk
  simp only [List.length_zip, Array.length_toList, hq, Nat.min_self] at hlen
  have hk' : k < pts.size := by omega
  have hkq : k < qe.size := by omega
  have huk : k < us.length := by omega
  have hget : ((pts.toList.zip qe.toList).zip us)[k]'hk =
      ((pts[k]'hk', qe[k]'hkq), us[k]'huk) := by
    rw [List.getElem_zip]
    rw [List.getElem_zip]
    simp only [Array.getElem_toList]
  have hgetD : ((pts.getD k #[], qe.getD k #[]), us.getD k 0) =
      ((pts[k]'hk', qe[k]'hkq), us[k]'huk) := by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
      Array.getElem?_eq_getElem hk', Array.getElem?_eq_getElem hkq,
      List.getElem?_eq_getElem huk]
  have hxval : ((points, evals), proofEval) =
      ((pts.getD k #[], qe.getD k #[]), us.getD k 0) := by
    rw [← hgetk, hget, hgetD.symm]
  have hpt : points = pts.getD k #[] :=
    congrArg (fun z : (Array (Fr p) × Array (Fr p)) × Fr p => z.1.1) hxval
  have hev : evals = qe.getD k #[] :=
    congrArg (fun z : (Array (Fr p) × Array (Fr p)) × Fr p => z.1.2) hxval
  have hpe : proofEval = us.getD k 0 :=
    congrArg (fun z : (Array (Fr p) × Array (Fr p)) × Fr p => z.2) hxval
  subst hpt
  subst hev
  subst hpe
  exact fEval_step_safe (pts.getD k #[]) (qe.getD k #[]) x2 x3 (us.getD k 0) b
    (hsize k hk').symm (hnd k hk')

private theorem finalCom_ok (F : Features) (fc : FieldConsts (Fr p)) (x4 : Fr p)
    (qc : Array (MSMKZG (Fr p) G₁)) (fCom : G₁)
    (hw : ∀ m ∈ qc.toList, m.Wf) :
    ∃ C, MultiPrepare.finalCom F fc qc fCom x4 = .ok C ∧ C.Wf := by
  let fm : MSMKZG (Fr p) G₁ := MSMKZG.appendTerm MSMKZG.init 1 fCom .noLabel
  have hfmw : fm.Wf := ⟨rfl, rfl⟩
  unfold MultiPrepare.finalCom
  cases hb : F.truncatedChallenges
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
    let ps : List (Fr p) := powers x4 (qc.size + 1)
    let C := msmInnerProduct (qc.toList ++ [fm]).toArray ps.toArray
    refine ⟨C, rfl, ?_⟩
    have hw' : ∀ m ∈ (qc.toList ++ [fm]).toArray.toList, m.Wf := by
      intro m hm
      simp only [List.toList_toArray, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hw m hm
      · rw [List.mem_singleton] at hm
        subst hm
        exact hfmw
    exact (Midfall.Security.Opening.msmInnerProduct_eval _ _ hw').1
  · simp only [hb, ↓reduceIte]
    obtain ⟨l', hcoll, hl'w, -⟩ := Midfall.Security.Opening.final_collapseSkip1_ok qc.toList hw
    rw [hcoll]
    simp only [bind, Except.bind, pure, Except.pure]
    let ps : List (Fr p) := truncatedPowers fc.numBits x4 (qc.size + 1)
    let C := msmInnerProduct (l' ++ [fm]).toArray ps.toArray
    refine ⟨C, rfl, ?_⟩
    have hw' : ∀ m ∈ (l' ++ [fm]).toArray.toList, m.Wf := by
      intro m hm
      simp only [List.toList_toArray, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hl'w m hm
      · rw [List.mem_singleton] at hm
        subst hm
        exact hfmw
    exact (Midfall.Security.Opening.msmInnerProduct_eval _ _ hw').1

private theorem vCalc_ok (F : Features) (fc : FieldConsts (Fr p))
    (us : List (Fr p)) (fe x4 : Fr p) :
    ∃ v, MultiPrepare.vCalc F fc us fe x4 = .ok v := by
  let evs : List (Fr p) := us ++ [fe]
  let ps : List (Fr p) :=
    if F.truncatedChallenges then truncatedPowers fc.numBits x4 evs.toArray.size
    else powers x4 evs.toArray.size
  have hto : evs.toArray.size = evs.length := by simp
  have hps : ps.length = evs.length := by
    simp only [ps, Midfall.Security.Opening.final_powers_eq, List.length_map,
      List.length_range, hto]
  have hne : (List.zip evs ps).map (fun (a, b) => a * b) ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_map, List.length_zip, List.length_nil] at hlen
    have hev : 0 < evs.length := by simp [evs]
    have hmin : min evs.length ps.length = evs.length := by
      rw [hps]
      exact Nat.min_self _
    omega
  have hne' : (List.zip evs
      (if F.truncatedChallenges then truncatedPowers fc.numBits x4 evs.toArray.size
       else powers x4 evs.toArray.size)).map (fun x : Fr p × Fr p => x.1 * x.2) ≠ [] := by
    simpa [ps] using hne
  unfold MultiPrepare.vCalc innerProduct
  dsimp only
  cases hmap : (List.zip evs
      (if F.truncatedChallenges then truncatedPowers fc.numBits x4 evs.toArray.size
       else powers x4 evs.toArray.size)).map (fun x : Fr p × Fr p => x.1 * x.2) with
  | nil => exact absurd hmap hne'
  | cons t rest =>
      exact ⟨rest.foldl (fun acc x => acc + x) t, rfl⟩

private theorem buildQ_safe_of_grouping
    {K : Type} [DecidableEq K] (key : CommitmentReference (Fr p) G₁ → K)
    (F : Features) (fc : FieldConsts (Fr p)) (x1 : Fr p)
    (qs : Array (VerifierQuery (Fr p) G₁)) (cm : Array (CD (Fr p) G₁))
    (ps : Array (Array (Fr p)))
    (hnd : (Midfall.Proofs.Grouping.names key qs.toList).Nodup)
    (hG : Midfall.Proofs.Grouping.IsGrouping key qs.toList cm ps)
    (hq : ∀ q ∈ qs.toList, QueryWf q) :
    SafeE (fun _ => False)
      (fun res =>
        (∀ m ∈ res.1.toList, m.Wf) ∧
        res.2.1.size = res.2.2.size ∧
        (∀ i < res.2.2.size,
          (res.2.1.getD i #[]).size = (res.2.2.getD i #[]).size) ∧
        (∀ i < res.2.2.size, (res.2.2.getD i #[]).toList.Nodup))
      (MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F fc x1 cm ps) := by
  have hterm : ∀ cd ∈ cm.toList, ∃ terms, cd.commitment.asTerms = .ok terms := by
    intro cd hcd
    obtain ⟨q, hq_mem, hq_com⟩ := hG.src cd hcd
    rw [hq_com]
    exact asTerms_ok_of_queryWf (hq q hq_mem)
  obtain ⟨qc, qe, pts, hbuild, hqcs, hqes, hpss, hwf, hsize, hnodup⟩ :=
    buildQ_ok_of_grouping (G₂ := G₂) (Gₜ := Gₜ) (P := P) key F fc x1 qs cm ps hnd hG hterm
  rw [hbuild]
  change (∀ m ∈ qc.toList, m.Wf) ∧ qe.size = pts.size ∧
    (∀ i < pts.size, (qe.getD i #[]).size = (pts.getD i #[]).size) ∧
    (∀ i < pts.size, (pts.getD i #[]).toList.Nodup)
  refine ⟨hwf, ?_, ?_, ?_⟩
  · rw [hqes, hpss]
  · intro i hi
    have hi_ps : i < ps.size := by rwa [hpss] at hi
    exact hsize i hi_ps
  · intro i hi
    have hi_ps : i < ps.size := by rwa [hpss] at hi
    exact hnodup i hi_ps


private def PhaseAPost {p : ℕ} {G₁ : Type} [Group G₁]
    (a : MultiPrepare.PhaseA (Fr p) G₁) : Prop :=
  (∀ m ∈ a.qComs.toList, m.Wf) ∧
  a.qEvalSets.size = a.pointSets.size ∧
  (∀ i < a.pointSets.size,
    (a.qEvalSets.getD i #[]).size = (a.pointSets.getD i #[]).size) ∧
  (∀ i < a.pointSets.size, (a.pointSets.getD i #[]).toList.Nodup)

private theorem phaseA_safe (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (queries : Array (VerifierQuery (Fr p) G₁))
    (hq : ∀ q ∈ queries.toList, QueryWf q) :
    Safe (· = "proofs/src/poly/kzg/mod.rs:479")
      (phaseA (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat false queries)
      (fun a => PhaseAPost a) := by
  classical
  unfold phaseA
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Safe.bind (Q₁ := fun q : Array (VerifierQuery (Fr p) G₁) => q = queries)
    (Safe.pure' rfl) ?_
  intro queries' hq'
  subst queries'
  refine Safe.bind (Q₁ := fun _ : Fr p => True) (Safe.squeeze) ?_
  intro x1 _
  refine Safe.bind (Q₁ := fun _ : Fr p => True) (Safe.squeeze) ?_
  intro x2 _
  refine Safe.bind (Q₁ := fun cmps =>
      (Midfall.Proofs.Grouping.names
        (Midfall.Security.Opening.comKey (G₁ := G₁)) queries.toList).Nodup ∧
      Midfall.Proofs.Grouping.IsGrouping
        (Midfall.Security.Opening.comKey (G₁ := G₁)) queries.toList cmps.1 cmps.2)
    (Safe.lift ?_) ?_
  · exact (constructIntermediateSets_safe_with_grouping (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      queries).imp (fun s h => absurd h id) (fun cmps h => h)
  intro cmps hcmps
  refine Safe.bind (Q₁ := fun res =>
      (∀ m ∈ res.1.toList, m.Wf) ∧
      res.2.1.size = res.2.2.size ∧
      (∀ i < res.2.2.size,
        (res.2.1.getD i #[]).size = (res.2.2.getD i #[]).size) ∧
      (∀ i < res.2.2.size, (res.2.2.getD i #[]).toList.Nodup))
    (Safe.lift ?_) ?_
  · refine (buildQ_safe_of_grouping (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      (key := Midfall.Security.Opening.comKey (G₁ := G₁)) feat fc x1
      queries cmps.1 cmps.2 hcmps.1 hcmps.2 hq).imp
      (fun s h => absurd h id) (fun res h => h)
  intro res hres
  exact Safe.pure' hres

private theorem phaseB_safe (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (ha : PhaseAPost a) :
    Safe (· = "proofs/src/poly/kzg/mod.rs:479")
      (phaseB g1 fc feat a) (fun _ => True) := by
  unfold phaseB
  refine Safe.bind (Q₁ := fun _ : G₁ => True) (Safe.read (hashableG1 g1)) ?_
  intro fCom _
  refine Safe.bind (Q₁ := fun _ : Fr p => True) (Safe.squeeze) ?_
  intro x3raw _
  dsimp only
  refine Safe.bind (Q₁ := fun _ : List (Fr p) => True)
    ((Safe.mapM (l := List.range a.qEvalSets.size) (R := fun _ _ => True)
      (fun _ _ => Safe.read (hashableFr (p := p)))).imp
      (fun _ h => h) (fun _ _ => trivial)) ?_
  intro qEvalsOnX3 _
  refine Safe.bind (Q₁ := fun _ : Fr p => True) (Safe.lift ?_) ?_
  · exact fEval_safe a.pointSets a.qEvalSets qEvalsOnX3 a.x2
      (if feat.truncatedChallenges then truncate fc.numBits x3raw else x3raw)
      ha.2.1 ha.2.2.1 ha.2.2.2
  intro fEval _
  exact Safe.pure' trivial

private theorem phaseC_safe (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (ha : PhaseAPost a) :
    Safe (· = "proofs/src/poly/kzg/mod.rs:479")
      (phaseC (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat a b) (fun _ => True) := by
  unfold phaseC
  refine Safe.bind (Q₁ := fun _ : Fr p => True) (Safe.squeeze) ?_
  intro x4 _
  refine Safe.bind (Q₁ := fun _ : MSMKZG (Fr p) G₁ => True) (Safe.lift ?_) ?_
  · obtain ⟨C, hC, -⟩ := finalCom_ok feat fc x4 a.qComs b.fCom ha.1
    rw [hC]
    exact SafeE.ok trivial
  intro finalCom _
  refine Safe.bind (Q₁ := fun _ : Fr p => True) (Safe.lift ?_) ?_
  · obtain ⟨v, hv⟩ := vCalc_ok feat fc b.qEvalsOnX3 b.fEval x4
    rw [hv]
    exact SafeE.ok trivial
  intro v _
  refine Safe.bind (Q₁ := fun _ : G₁ => True) (Safe.read (hashableG1 g1)) ?_
  intro pi _
  exact Safe.pure' trivial

theorem multiPrepare_safe_of_false (g1 : G1Codec G₁) (fc : FieldConsts (Fr p))
    (feat : Features) (queries : Array (VerifierQuery (Fr p) G₁))
    (hq : ∀ q ∈ queries.toList, QueryWf q) :
    Safe (· = "proofs/src/poly/kzg/mod.rs:479")
      (Midfall.Halo2.multiPrepare (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat false queries)
      (fun _ => True) := by
  unfold Midfall.Halo2.multiPrepare
  refine Safe.bind (Q₁ := fun a => PhaseAPost a)
    (phaseA_safe (G₂ := G₂) (Gₜ := Gₜ) (P := P) g1 fc feat queries hq) ?_
  intro a ha
  refine Safe.bind (Q₁ := fun _ : MultiPrepare.PhaseB (Fr p) G₁ => True)
    (phaseB_safe g1 fc feat a ha) ?_
  intro b _
  refine Safe.bind (Q₁ := fun _ : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ => True)
    (phaseC_safe g1 fc feat a b ha) ?_
  intro c _
  exact Safe.pure' trivial


end MultiOpen

end Midfall.Security.Code
