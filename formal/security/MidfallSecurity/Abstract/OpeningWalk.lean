import MidfallSecurity.Abstract.Run
import MidfallSecurity.Opening.Code.FEval
import MidfallSecurity.Opening.Code.Final
import MidfallSecurity.Opening.Code.Grouping
import Midfall.Proofs.Algebra.Schedule.Opening

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

theorem tm_bind_ok {A B : Type} {m : TranscriptM A} {f : A → TranscriptM B}
    {t t' : Transcript} {b : B} (h : (m >>= f).run t = .ok (b, t')) :
    ∃ a t₁, m.run t = .ok (a, t₁) ∧ (f a).run t₁ = .ok (b, t') := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, t₁⟩, h1, h2⟩ := Midfall.Proofs.bind_ok h
  exact ⟨a, t₁, h1, h2⟩

theorem tm_lift_bind_ok {A B : Type} {m : Except Fault A} {f : A → TranscriptM B}
    {t t' : Transcript} {b : B} (h : (StateT.lift m >>= f).run t = .ok (b, t')) :
    ∃ a, m = .ok a ∧ (f a).run t = .ok (b, t') := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem tm_pure_ok {A : Type} {x a : A} {t t' : Transcript}
    (h : (pure x : TranscriptM A).run t = .ok (a, t')) : x = a := by
  cases h
  rfl

theorem tm_mapM_length {α β : Type} {f : α → TranscriptM β} :
    ∀ {l : List α} {t t' : Transcript} {bs : List β},
      (l.mapM f).run t = .ok (bs, t') → bs.length = l.length
  | [], t, t', bs, h => by
      rw [List.mapM_nil] at h
      cases tm_pure_ok h
      rfl
  | x :: l, t, t', bs, h => by
      rw [List.mapM_cons] at h
      obtain ⟨b, t₁, -, h⟩ := tm_bind_ok h
      obtain ⟨bs', t₂, h2, h⟩ := tm_bind_ok h
      cases tm_pure_ok h
      simp [tm_mapM_length h2]

theorem phaseA_parts (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (F : Features)
    (qs : Array (VerifierQuery (Fr p) G₁)) (a : MultiPrepare.PhaseA (Fr p) G₁)
    (t t' : Transcript)
    (h : (phaseA (G₂ := G₂) (Gₜ := Gₜ) g1 fc F false qs).run t = .ok (a, t')) :
    ∃ cm ps, constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .ok (cm, ps) ∧
      MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F fc a.x1 cm ps =
        .ok (a.qComs, a.qEvalSets, a.pointSets) := by
  unfold phaseA at h
  simp only [Bool.false_eq_true, ite_false, pure_bind] at h
  obtain ⟨x1, t1, -, h⟩ := tm_bind_ok h
  obtain ⟨x2, t2, -, h⟩ := tm_bind_ok h
  obtain ⟨⟨cm, ps⟩, h1, h⟩ := tm_lift_bind_ok h
  obtain ⟨⟨qc, qe, ps'⟩, h2, h⟩ := tm_lift_bind_ok h
  cases tm_pure_ok h
  exact ⟨cm, ps, h1, h2⟩

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
theorem phaseB_parts (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (F : Features)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁) (t t' : Transcript)
    (h : (phaseB g1 fc F a).run t = .ok (b, t')) :
    b.qEvalsOnX3.length = a.qEvalSets.size ∧
      MultiPrepare.fEval a.pointSets a.qEvalSets b.qEvalsOnX3 a.x2 b.x3 = .ok b.fEval := by
  unfold phaseB at h
  obtain ⟨fCom, t1, -, h⟩ := tm_bind_ok h
  obtain ⟨x3raw, t2, -, h⟩ := tm_bind_ok h
  obtain ⟨us, t3, hus, h⟩ := tm_bind_ok h
  obtain ⟨fe, hfe, h⟩ := tm_lift_bind_ok h
  cases tm_pure_ok h
  exact ⟨by simpa using tm_mapM_length hus, hfe⟩

theorem phaseC_parts (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (F : Features)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ) (t t' : Transcript)
    (h : (phaseC (G₂ := G₂) (Gₜ := Gₜ) g1 fc F a b).run t = .ok (c, t')) :
    MultiPrepare.finalCom F fc a.qComs b.fCom c.x4 = .ok c.finalCom ∧
      MultiPrepare.vCalc F fc b.qEvalsOnX3 b.fEval c.x4 = .ok c.v := by
  unfold phaseC at h
  obtain ⟨x4, t1, -, h⟩ := tm_bind_ok h
  obtain ⟨C, hC, h⟩ := tm_lift_bind_ok h
  obtain ⟨v, hv, h⟩ := tm_lift_bind_ok h
  obtain ⟨pi, t2, -, h⟩ := tm_bind_ok h
  cases tm_pure_ok h
  exact ⟨hC, hv⟩

theorem weights_list (F : Features) (fc : FieldConsts (Fr p)) (c : Fr p) (n : ℕ) :
    (if F.truncatedChallenges then truncatedPowers fc.numBits c n else powers c n) =
      (List.range n).map (Opening.weight F fc c) := by
  have hpow : powers c n = (List.range n).map fun i => c ^ i := by
    rw [powers, Opening.powers_go_eq]
    simp
  unfold Opening.weight truncatedPowers
  cases F.truncatedChallenges <;> simp [hpow]

theorem wf_appendTerm {m : MSMKZG (Fr p) G₁} (hm : m.Wf) (s : Fr p) (g : G₁)
    (l : CommitmentLabel) : (MSMKZG.appendTerm m s g l).Wf :=
  ⟨by simp [MSMKZG.appendTerm, hm.1], by simp [MSMKZG.appendTerm, hm.2]⟩

omit [Fact (Nat.Prime p)] [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
theorem foldl_wf {X : Type} (f : MSMKZG (Fr p) G₁ → X → MSMKZG (Fr p) G₁)
    (hf : ∀ m x, m.Wf → (f m x).Wf) :
    ∀ (l : List X) (m : MSMKZG (Fr p) G₁), m.Wf → (l.foldl f m).Wf
  | [], _, hm => hm
  | x :: l, m, hm => foldl_wf f hf l (f m x) (hf m x hm)

theorem mem_arraySetD {A : Type} {a : Array A} {i : ℕ} {v w : A}
    (h : w ∈ (arraySetD a i v).toList) : w ∈ a.toList ∨ w = v := by
  unfold arraySetD at h
  split at h
  · rw [Array.toList_set] at h
    exact List.mem_or_eq_of_mem_set h
  · exact Or.inl h

theorem prod_zip_take (w : ℕ → Fr p) (v : List (MSMKZG (Fr p) G₁)) (nb : ℕ) :
    ((v.zip ((List.range nb).map w)).map fun x => gsmul x.2 x.1.eval).prod =
      msm ((List.range ((v.take nb).map MSMKZG.eval).length).map w)
        ((v.take nb).map MSMKZG.eval) := by
  unfold msm
  refine congrArg List.prod (List.ext_getElem (by simp [Nat.min_comm]) fun k h1 h2 => ?_)
  simp

omit [Fact (Nat.Prime p)] [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
theorem perm_toList {A : Type} (xs : Array A) (d : A) :
    ∀ (o : List ℕ), (∀ i ∈ o, i < xs.size) →
      o.filterMap (fun i => xs[i]?) = o.map fun i => xs.getD i d
  | [], _ => rfl
  | i :: o, h => by
    have hi := h i List.mem_cons_self
    rw [List.filterMap_cons, Array.getElem?_eq_getElem hi, List.map_cons,
      perm_toList xs d o fun j hj => h j (List.mem_cons_of_mem i hj)]
    simp [Array.getD_eq_getD_getElem?, hi]

theorem buildQ_walk (F : Features) (fc : FieldConsts (Fr p)) (x1 : Fr p)
    (cm : Array (CD (Fr p) G₁)) (ps : Array (Array (Fr p)))
    (qc : Array (MSMKZG (Fr p) G₁)) (qe ps' : Array (Array (Fr p)))
    (h : MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F fc x1 cm ps = .ok (qc, qe, ps')) :
    qc.size = ps.size ∧ ps'.size = ps.size ∧
      (∀ j < ps.size, ∃ i < ps.size, ps'.getD i #[] = ps.getD j #[]) ∧
      ∀ m ∈ qc.toList, m.Wf ∧ ∃ gs : List G₁,
        m.eval = msm ((List.range gs.length).map (Opening.weight F fc x1)) gs := by
  unfold MultiPrepare.buildQ at h
  obtain ⟨⟨qC, qE⟩, hfold, h⟩ := Midfall.Proofs.bind_ok h
  have hinv : qC.size = ps.size ∧ ∀ v ∈ qC.toList, ∀ m ∈ v.toList, m.Wf := by
    refine Schedule.foldlM_keeps (I := fun st => st.1.size = ps.size ∧
      ∀ v ∈ st.1.toList, ∀ m ∈ v.toList, m.Wf) _ ?_ ?_ hfold
    · rintro ⟨b1, b2⟩ cd b' ⟨hb1, hb2⟩ hr
      obtain ⟨terms, -, hr⟩ := Midfall.Proofs.bind_ok hr
      dsimp only at hr
      split at hr
      · rename_i hlt
        cases hr
        refine ⟨by rw [Midfall.Proofs.Grouping.size_arraySetD]; exact hb1, fun v hv m hm => ?_⟩
        rcases mem_arraySetD hv with hv | rfl
        · exact hb2 v hv m hm
        · rw [Array.toList_push, List.mem_append] at hm
          rcases hm with hm | hm
          · exact hb2 _ (Array.getElem_mem_toList (xs := b1) hlt) m hm
          · rw [List.mem_singleton] at hm
            subst hm
            exact foldl_wf _ (fun m x hm => wf_appendTerm hm _ _ _) _ _ ⟨rfl, rfl⟩
      · cases hr
    · refine ⟨by simp [arrayReplicate], ?_⟩
      intro v hv m hm
      simp [arrayReplicate] at hv
      obtain ⟨-, rfl⟩ := hv
      simp at hm
  dsimp only at h
  split at h
  · obtain ⟨qe', hmap, h⟩ := Midfall.Proofs.bind_ok h
    cases h
    set o := MultiPrepare.sortById (fun i => ((ps.getD i #[]).size, i)) (List.range ps.size)
      with ho
    have hop : o.Perm (List.range ps.size) := Midfall.Proofs.sortById_perm _ _
    have hlt : ∀ i ∈ o, i < ps.size := fun i hi => List.mem_range.mp (hop.mem_iff.mp hi)
    have hlen : o.length = ps.size := by rw [hop.length_eq, List.length_range]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.size_toArray, perm_toList _ MSMKZG.init o (by simpa [hinv.1] using hlt),
        List.length_map, hlen]
    · rw [List.size_toArray, perm_toList _ #[] o hlt, List.length_map, hlen]
    · intro j hj
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem (hop.mem_iff.mpr (List.mem_range.mpr hj))
      refine ⟨i, hlen ▸ hi, ?_⟩
      rw [perm_toList _ #[] o hlt]
      simp [Array.getD_eq_getD_getElem?, hi, e]
    · intro m hm
      rw [List.toList_toArray] at hm
      obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp hm
      obtain ⟨v, hv, rfl⟩ := Array.mem_map.mp (Array.mem_of_getElem? hi)
      obtain ⟨hw, he⟩ := Opening.msmInnerProduct_eval v _
        (hinv.2 v (Array.mem_toList_iff.mpr hv))
      simp only [weights_list] at he hw ⊢
      exact ⟨hw, _, he.trans (prod_zip_take _ _ _)⟩
  · cases h

theorem weights_eq (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (c : Fr p) (n : ℕ) :
    weights E F c n = (List.range n).map (Opening.weight F E.field c) :=
  weights_list F E.field c n

theorem weights_succ (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (c : Fr p) (n : ℕ) :
    weights E F c (n + 1) =
      (List.range n).map (Opening.weight F E.field c) ++ [Opening.weight F E.field c n] := by
  rw [weights_eq, List.range_succ, List.map_append, List.map_singleton]

theorem msm_append_single {ws : List (Fr p)} {gs : List G₁} (h : ws.length = gs.length)
    (w : Fr p) (g : G₁) : msm (ws ++ [w]) (gs ++ [g]) = msm ws gs * gsmul w g := by
  unfold msm
  rw [List.zip_append h, List.map_append, List.prod_append]
  simp

theorem msm_range (w : ℕ → Fr p) (f : ℕ → G₁) (n : ℕ) :
    msm ((List.range n).map w) ((List.range n).map f) =
      ((List.range n).map fun i => gsmul (w i) (f i)).prod := by
  unfold msm
  refine congrArg List.prod (List.ext_getElem (by simp) fun k h1 h2 => ?_)
  simp

theorem list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n,
      Finset.sum_range_succ]
    simp

theorem foldl_dot (a : Fr p) : ∀ l : List (Fr p × Fr p),
    l.foldl (fun acc e => acc + e.1 * e.2) a = a + (l.map fun e => e.1 * e.2).sum
  | [] => by simp
  | e :: l => by
    rw [List.foldl_cons, foldl_dot _ l, List.map_cons, List.sum_cons]
    ring

end Midfall.Security.Abstract
