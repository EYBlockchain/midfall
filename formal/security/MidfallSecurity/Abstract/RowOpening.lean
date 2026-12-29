import MidfallSecurity.Abstract.OpeningWalk

/-!
# Rows M9a to M9d of T1: the multi-open (layer A)

* What this file is: `opening_rows`: the three phases of `multi_prepare` group the claims into
  point sets that `x3` avoids, compute `f(x3)` by the interpolation formula, and the final
  commitment and value by the batching weights.
* What it is for: fields `grouped`, `x3Fresh`, `fEval`, `finalCom`, `v` of `Abs.AcceptsZS`.
* Where it sits: imports `Abstract/Run`; used by `Abstract/Refinement`.
* Main declarations: `opening_rows`.
* How to read it: the point sets are existential; they are the run's `pointSets` with, per set,
  its claims in the order `buildQ` batches them.
* What it does not do: say which challenges these are (`challenge_eq_open`).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs.Algebra.Stages

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- `Abs.comValue` is `Opening.refVal` (the same definition on commitment references). -/
private theorem abs_comValue_eq_refVal (com : CommitmentReference (Fr p) G₁) :
    Abs.comValue com = Opening.refVal com := by
  cases com with
  | onePiece _ c => rfl
  | linear pts scs ls =>
      show msm scs.toList pts.toList = msmSpecific scs pts
      rw [msmSpecific_eq_prod]
      rfl

/-- A weighted sum of positions is a list sum over the range of positions. -/
private theorem sum_mapIdx_weight (w : ℕ → Fr p) :
    ∀ (l : List (Fr p)), (l.mapIdx fun i u => w i * u).sum =
      ((List.range l.length).map fun i => w i * l.getD i 0).sum
  | [] => rfl
  | u :: us => by
      rw [List.mapIdx_cons, List.sum_cons, List.length_cons, List.range_succ_eq_map,
        List.map_cons, List.sum_cons, List.map_map]
      have htail : List.map ((fun i => w i * (u :: us).getD i 0) ∘ Nat.succ)
          (List.range us.length) =
          List.map (fun i => w (i + 1) * us.getD i 0) (List.range us.length) := by
        refine List.map_congr_left fun i _ => ?_
        simp [Function.comp_def, List.getD_cons_succ]
      rw [htail, ← sum_mapIdx_weight (fun i => w (i + 1)) us]
      simp [List.getD_cons_zero]

/-- The map of a range zipped with a list of the same length is the weighted list. -/
private theorem zip_range_weight_map (w : ℕ → Fr p) (l : List (Fr p)) :
    (((List.range l.length).map w).zip l).map (fun e => e.1 * e.2) =
      (List.range l.length).map fun i => w i * l.getD i 0 := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  have hi : i < l.length := by simpa using hi2
  rw [List.getElem_map, List.getElem_zip]
  simp [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- The weighted foldl of `vCalc` is the sum of the weighted evaluations and `f_eval`. -/
private theorem foldl_weights_eq_sum_mapIdx (w : ℕ → Fr p) (us : List (Fr p)) (fe : Fr p) :
    (((List.range (us.length + 1)).map w).zip (us ++ [fe])).foldl
        (fun acc e => acc + e.1 * e.2) 0 =
      (us.mapIdx fun i u => w i * u).sum + w us.length * fe := by
  rw [foldl_dot, zero_add]
  rw [List.range_succ, List.map_append, List.map_singleton, List.zip_append (by simp),
    List.map_append, List.sum_append]
  congr 1
  · rw [zip_range_weight_map w us, ← sum_mapIdx_weight w us]
  · simp

/-- A weighted product of mapped positions is the MSM of the mapped list. -/
private theorem prod_mapIdx_gsmul_map {α : Type} (f : α → G₁) :
    ∀ (w : ℕ → Fr p) (l : List α),
      (l.mapIdx fun i x => gsmul (w i) (f x)).prod =
        msm ((List.range l.length).map w) (l.map f) := by
  intro w l
  induction l generalizing w with
  | nil => simp [msm]
  | cons a as ih =>
    rw [List.mapIdx_cons, List.prod_cons, ih (fun i => w (i + 1)),
      List.length_cons, List.map_cons]
    have hrange : List.range (as.length + 1) =
        0 :: List.map Nat.succ (List.range as.length) := List.range_succ_eq_map
    rw [hrange, List.map_cons]
    have hcomp : List.map w (List.map Nat.succ (List.range as.length)) =
        List.map (fun i => w (i + 1)) (List.range as.length) := by
      rw [List.map_map]; rfl
    rw [hcomp]
    simp [msm, List.zip_cons_cons, List.prod_cons]

/-- A weighted `mapIdx` over any list. -/
private theorem sum_mapIdx_mul (w : ℕ → Fr p) {α : Type} (v : α → Fr p) :
    ∀ (l : List α), (l.mapIdx fun i x => w i * v x).sum =
      ((List.range l.length).map fun i =>
        w i * (match l[i]? with | some x => v x | none => 0)).sum
  | [] => rfl
  | a :: as => by
      rw [List.mapIdx_cons, List.sum_cons, List.length_cons, List.range_succ_eq_map,
        List.map_cons, List.sum_cons, List.map_map]
      have htail : List.map
          ((fun i => w i * (match (a :: as)[i]? with | some x => v x | none => 0)) ∘
            Nat.succ) (List.range as.length) =
          List.map (fun i => w (i + 1) * (match as[i]? with | some x => v x | none => 0))
            (List.range as.length) := by
        refine List.map_congr_left fun i _ => ?_
        simp [Function.comp_def]
      rw [htail, ← sum_mapIdx_mul (fun i => w (i + 1)) v as]
      simp

/-- `getD` of an array agrees with `getD` of its list of entries. -/
private theorem array_getD_toList {α : Type} (a : Array α) (i : ℕ) (d : α) :
    (a.toList).getD i d = a.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-- The `weights` of `x1` are the `Opening.weight`s. -/
private theorem weights_getD (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (c : Fr p) (n j : ℕ) (hj : j < n) :
    (weights E F c n).getD j 0 = Opening.weight F E.field c j := by
  rw [weights_eq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hj), Option.map_some, Option.getD_some]
  simp [List.getElem_range]

/-- `interpAt` equals the own formula `Formulas.interp` when the point list is `S.1` and the
    values agree on the range of indices. -/
private theorem eval_interpAt_eq_interp (ws : List (Fr p))
    (pv ev : Array (Fr p)) (S : List (Fr p) × List (G₁ × List (Fr p))) (x : Fr p)
    (hpts : pv.toList = S.1)
    (hval : ∀ j < pv.size, ev.getD j 0 =
      ((List.range S.2.length).map fun k => ws.getD k 0 *
        (match S.2[k]? with | some m => m.2.getD j 0 | none => 0)).sum) :
    Opening.interpAt pv ev x = (Formulas.interp ws S).eval x := by
  unfold Opening.interpAt Formulas.interp
  have hps : pv.size = S.1.length := by
    have := congrArg List.length hpts
    simpa [Array.length_toList] using this
  have hv : (fun k => pv.getD k 0) = (fun j => S.1.getD j 0) := by
    funext j
    rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    have hlist : pv.toList[j]? = S.1[j]? := by rw [hpts]
    rw [Array.getElem?_toList] at hlist
    rw [hlist]
  rw [hps, hv]
  congr 1
  rw [Lagrange.interpolate_apply, Lagrange.interpolate_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < pv.size := by rw [hps]; exact Finset.mem_range.mp hi
  rw [hval i hi']
  rfl
/-- **M9a to M9d (proposal C12 / P1 form). In words.** If the three phases of `multi_prepare`
    succeed on the queries `qs` (no dummy queries), and the run's claims are the own formula
    `Formulas.claimsOf` (with the slot list of `queryShape`, the slot comparison and the slot
    determination of commitment values), then there are point sets `sets` with
    `Formulas.setsOf ((queryShape vk F).map (·.1)) (Abs.claimsOf qs) = some sets`; `x3` is no
    point of a set; `f(x3)` is the formula of `Formulas.interp` with the `x1` weights; the final
    commitment and value are the batches of the `x4` weights; and `c.finalCom` is well formed.
    **Hypotheses.** `hE` (no dummy queries); `vk`, `x`, `pr`, `linCom`, `linEval` and
    `hclaims` (the claims of the run are `claimsOf`); `hslots` (the query slots are the
    `queryShape` slots); `hbeq` (the slot comparison is `kzgCommitBeq`); `hcom` (a commitment
    value depends only on its slot); `hlab` (`LabelsCover` for every query); the three phase runs.
    **Does not say** anything about the linearisation's own formulas (`RowLinearize`). -/
theorem opening_rows (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (hE : EnvOk E F)
    (vk : VerifyingKey (Fr p) G₁) (x : Fr p) (pr : Abs.Proof (Fr p) G₁)
    (linCom : G₁) (linEval : Fr p)
    (qs : Array (VerifierQuery (Fr p) G₁)) (a : MultiPrepare.PhaseA (Fr p) G₁)
    (b : MultiPrepare.PhaseB (Fr p) G₁) (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (t₁ t₂ t₃ t₄ : Transcript)
    (hA : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t₁ = .ok (a, t₂))
    (hB : (phaseB E.g1 E.field F a).run t₂ = .ok (b, t₃))
    (hC : (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run t₃ = .ok (c, t₄))
    (hclaims : Formulas.claimsOf vk F x pr linCom linEval = some (Abs.claimsOf qs))
    (hslots : qs.toList.map (fun q => slotOf q.commitment) =
      (queryShape vk F).map (·.1))
    (hbeq : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) q1.commitment q2.commitment =
        decide (slotOf q1.commitment = slotOf q2.commitment))
    (hcom : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      slotOf q1.commitment = slotOf q2.commitment →
      Opening.refVal q1.commitment = Opening.refVal q2.commitment)
    (hlab : ∀ q ∈ qs.toList, Opening.LabelsCover q.commitment) :
    ∃ sets : List (List (Fr p) × List (G₁ × List (Fr p))),
      Formulas.setsOf ((queryShape vk F).map (·.1)) (Abs.claimsOf qs) = some sets ∧
      sets.length = a.qComs.size ∧
      (∀ S ∈ sets, ∀ s ∈ S.1, b.x3 ≠ s) ∧
      b.fEval = ((List.range sets.length).map fun i =>
        let S := sets.getD i ([], [])
        a.x2 ^ i * (b.qEvalsOnX3.getD i 0 -
          (Formulas.interp (weights E F a.x1 S.2.length) S).eval b.x3) /
            ((S.1.map fun s => b.x3 - s).prod)).sum ∧
      c.finalCom.eval = msm (weights E F c.x4 (sets.length + 1))
        ((sets.map fun S => msm (weights E F a.x1 S.2.length) (S.2.map (·.1))) ++ [b.fCom]) ∧
      c.v = ((weights E F c.x4 (sets.length + 1)).zip
        (b.qEvalsOnX3 ++ [b.fEval])).foldl (fun acc e => acc + e.1 * e.2) 0 ∧
      c.finalCom.Wf := by
  classical
  rw [hE.dummy] at hA
  obtain ⟨cm, ps, h1, h2⟩ := phaseA_parts E.g1 E.field F qs a t₁ t₂ hA
  obtain ⟨hulen, hfe⟩ := phaseB_parts E.g1 E.field F a b t₂ t₃ hB
  obtain ⟨hfc, hv⟩ := phaseC_parts E.g1 E.field F a b c t₃ t₄ hC
  -- `IsGrouping slotOf` from `grouping_ok` (for sizes of evaluations of members)
  have hnd_slot : (Proofs.Grouping.names slotOf qs.toList).Nodup := by
    by_contra hn
    obtain ⟨e, he⟩ := Proofs.Grouping.grouping_err hbeq hn
    rw [h1] at he
    cases he
  obtain ⟨cm', ps', h1', hGslot⟩ := Proofs.Grouping.grouping_ok hbeq hnd_slot
  rw [h1] at h1'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1')
  have hlab_cm : ∀ cd ∈ cm.toList, Opening.LabelsCover cd.commitment := by
    intro cd hcd
    obtain ⟨q, hq, hqc⟩ := hGslot.src cd hcd
    rw [hqc]
    exact hlab q hq
  obtain ⟨hqcs, hqes, hpss, hbi⟩ :=
    Opening.buildQ_sound F E.field a.x1 cm ps a.qComs a.qEvalSets a.pointSets h2 hlab_cm
  -- claims and sets
  have hAbs : Abs.claimsOf qs =
      qs.toList.map fun q => (q.point, Opening.refVal q.commitment, q.eval) := by
    simp [Abs.claimsOf, abs_comValue_eq_refVal]
  have hclaims' : Formulas.claimsOf vk F x pr linCom linEval =
      some (qs.toList.map fun q => (q.point, Opening.refVal q.commitment, q.eval)) := by
    rw [hAbs] at hclaims
    exact hclaims
  have hsets_triple : Formulas.setsOf ((queryShape vk F).map fun s => s.1)
      (qs.toList.map fun q => (q.point, Opening.refVal q.commitment, q.eval)) =
      some (Opening.groupingSets cm ps) := by
    rw [← hslots]
    exact Opening.grouping_setsOf qs cm ps h1 hbeq hcom
  have hsets : Formulas.setsOf ((queryShape vk F).map fun s => s.1) (Abs.claimsOf qs) =
      some (Opening.groupingSets cm ps) := by
    rw [hAbs]
    exact hsets_triple
  set sets := Opening.groupingSets cm ps with hsets_def
  have hsets_len : sets.length = ps.size := by simp [sets, Opening.groupingSets]
  have hsets_len_qc : sets.length = a.qComs.size := by rw [hsets_len, hqcs]
  -- fEval's soundness
  have hqlen : a.qEvalSets.size = a.pointSets.size := hqes.trans hpss.symm
  have hulen' : b.qEvalsOnX3.length = a.pointSets.size := hulen.trans hqlen
  obtain ⟨hQpts, hfeq⟩ :=
    Opening.fEval_sound a.pointSets a.qEvalSets b.qEvalsOnX3 a.x2 b.x3 b.fEval
      hqlen hulen' hfe
  -- the sets read as the sets of buildQ's order
  have hget_sets : ∀ i < ps.size,
      sets.getD i ([], []) =
        ((ps.getD ((Opening.setOrder ps).getD i 0) #[]).toList,
          (Opening.members cm ((Opening.setOrder ps).getD i 0)).map fun cd =>
            (Opening.refVal cd.commitment, cd.evals.toList)) := by
    intro i hi
    simp only [sets, Opening.groupingSets]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simpa using hi), Option.map_some, Option.getD_some]
    simp [List.getElem_range]
  -- x3 is fresh
  have hfresh : ∀ S ∈ sets, ∀ s ∈ S.1, b.x3 ≠ s := by
    intro S hS s hs
    obtain ⟨i, hi, hSe⟩ := List.mem_iff_getElem.mp hS
    have hip : i < ps.size := by simpa [hsets_len] using hi
    have hltp : i < a.pointSets.size := by rw [hpss]; exact hip
    let s0 := (Opening.setOrder ps).getD i 0
    have hgeti : sets.getD i ([], []) = sets[i]'hi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hSval : S = ((ps.getD s0 #[]).toList,
        (Opening.members cm s0).map fun cd => (Opening.refVal cd.commitment, cd.evals.toList)) := by
      rw [← hSe, ← hgeti, hget_sets i hip]
    have hs_mem : s ∈ (ps.getD s0 #[]).toList := by
      have := hs
      rw [hSval] at this
      exact this
    have hnot := (hQpts i hltp).1
    rw [(hbi i hip).1] at hnot
    intro heq
    exact hnot (heq ▸ hs_mem)
  -- interpolation formula for fEval
  have hfe_formula : b.fEval = ((List.range sets.length).map fun i =>
        let S := sets.getD i ([], [])
        a.x2 ^ i * (b.qEvalsOnX3.getD i 0 -
          (Formulas.interp (weights E F a.x1 S.2.length) S).eval b.x3) /
            ((S.1.map fun s => b.x3 - s).prod)).sum := by
    rw [hfeq, hpss, show sets.length = ps.size from hsets_len]
    have hlist : ((List.range ps.size).map fun i =>
        let S := sets.getD i ([], [])
        a.x2 ^ i * (b.qEvalsOnX3.getD i 0 -
          (Formulas.interp (weights E F a.x1 S.2.length) S).eval b.x3) /
            ((S.1.map fun s => b.x3 - s).prod)).sum =
        ∑ i ∈ Finset.range ps.size, (let S := sets.getD i ([], [])
          a.x2 ^ i * (b.qEvalsOnX3.getD i 0 -
            (Formulas.interp (weights E F a.x1 S.2.length) S).eval b.x3) /
              ((S.1.map fun s => b.x3 - s).prod)) :=
      list_sum_range (fun i => let S := sets.getD i ([], [])
        a.x2 ^ i * (b.qEvalsOnX3.getD i 0 -
          (Formulas.interp (weights E F a.x1 S.2.length) S).eval b.x3) /
            ((S.1.map fun s => b.x3 - s).prod)) ps.size
    rw [hlist]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hip : i < ps.size := Finset.mem_range.mp hi
    let s0 := (Opening.setOrder ps).getD i 0
    have hSget := hget_sets i hip
    have hpv : a.pointSets.getD i #[] = ps.getD s0 #[] := (hbi i hip).1
    have hSval : sets.getD i ([], []) =
        ((ps.getD s0 #[]).toList,
          (Opening.members cm s0).map fun cd => (Opening.refVal cd.commitment, cd.evals.toList)) :=
      hSget
    have hpts : (a.pointSets.getD i #[]).toList = (sets.getD i ([], [])).1 := by
      rw [hSval, hpv]
    have hvals : ∀ j < (a.pointSets.getD i #[]).size,
        (a.qEvalSets.getD i #[]).getD j 0 =
          ((List.range (sets.getD i ([], [])).2.length).map fun k =>
            (weights E F a.x1 (sets.getD i ([], [])).2.length).getD k 0 *
              (match (sets.getD i ([], [])).2[k]? with
                | some m => m.2.getD j 0 | none => 0)).sum := by
      intro j hj
      have hqsize : j < (a.qEvalSets.getD i #[]).size :=
        (hQpts i (by rw [hpss]; exact hip)).2.2 ▸ hj
      set mem : List (CD (Fr p) G₁) := Opening.members cm s0 with hmem
      have hbi_j : (a.qEvalSets.getD i #[]).getD j 0 =
          ((Opening.members cm s0).mapIdx fun k cd =>
            Opening.weight F E.field a.x1 k * cd.evals.getD j 0).sum := by
        simpa [s0] using (hbi i hip).2.2.2 j hqsize
      rw [hbi_j, hSval, ← hmem]
      rw [List.length_map]
      rw [sum_mapIdx_mul (fun k => Opening.weight F E.field a.x1 k)
        (fun cd => cd.evals.getD j 0) mem]
      apply congrArg List.sum
      apply List.map_congr_left
      intro k hk
      have hk' : k < mem.length := List.mem_range.mp hk
      have hmapopt : (mem.map (fun cd =>
          (Opening.refVal cd.commitment, cd.evals.toList)))[k]? =
          some (Opening.refVal (mem[k]'hk').commitment, (mem[k]'hk').evals.toList) := by
        simp [List.getElem?_eq_getElem (by simpa using hk'), List.getElem_map]
      have hmemopt : mem[k]? = some (mem[k]'hk') := by
        simp [List.getElem?_eq_getElem hk']
      rw [weights_getD E F a.x1 mem.length k hk', hmemopt, hmapopt]
      simp [array_getD_toList]
    have hinterp : Opening.interpAt (a.pointSets.getD i #[])
        (a.qEvalSets.getD i #[]) b.x3 =
        (Formulas.interp (weights E F a.x1 (sets.getD i ([], [])).2.length)
          (sets.getD i ([], []))).eval b.x3 :=
      eval_interpAt_eq_interp (weights E F a.x1 (sets.getD i ([], [])).2.length)
        (a.pointSets.getD i #[]) (a.qEvalSets.getD i #[])
        (sets.getD i ([], [])) b.x3 hpts hvals
    have hS1 : (sets.getD i ([], [])).1 = (a.pointSets.getD i #[]).toList := hpts.symm
    simp only [hinterp, hS1]
    rw [div_eq_mul_inv]
    ring
  -- final commitment
  have hw' : ∀ m ∈ a.qComs.toList, m.Wf := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi' : i < ps.size := by simpa [hqcs] using hi
    have h1w := (hbi i hi').2.1
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi)] using h1w
  obtain ⟨hCw, hCe⟩ := Opening.finalCom_sound F E.field a.qComs b.fCom c.x4 c.finalCom hw' hfc
  have hq_eval : ∀ i < ps.size,
      (a.qComs.getD i MSMKZG.init).eval =
        msm (weights E F a.x1 (sets.getD i ([], [])).2.length)
          ((sets.getD i ([], [])).2.map (·.1)) := by
    intro i hi
    let s0 := (Opening.setOrder ps).getD i 0
    let mem := Opening.members cm s0
    have hS := hget_sets i hi
    have hev : (a.qComs.getD i MSMKZG.init).eval =
        (mem.mapIdx fun j cd =>
          gsmul (Opening.weight F E.field a.x1 j) (Opening.refVal cd.commitment)).prod := by
      simpa [s0, mem] using (hbi i hi).2.2.1
    have hprod := prod_mapIdx_gsmul_map (fun cd : CD (Fr p) G₁ =>
        Opening.refVal cd.commitment)
      (fun k => Opening.weight F E.field a.x1 k) mem
    rw [hS]
    simp only [List.length_map, List.map_map, Function.comp_def, Prod.fst]
    rw [hev, hprod]
    rw [weights_eq]
  -- final commitment
  have hmap_eval : a.qComs.toList.map MSMKZG.eval =
      sets.map fun S => msm (weights E F a.x1 S.2.length) (S.2.map (·.1)) := by
    apply List.ext_getElem
    · simp [hsets_len_qc]
    · intro i hi1 hi2
      have hiq : i < a.qComs.size := by simpa using hi1
      have hip : i < ps.size := by simpa [hsets_len, hqcs] using hiq
      have hi1' : i < a.qComs.toList.length := by simpa using hi1
      have hmap_get : (a.qComs.toList.map MSMKZG.eval)[i]'hi1 =
          MSMKZG.eval (a.qComs.toList[i]'hi1') := by
        simp only [List.getElem_map]
      have hi2' : i < sets.length := by simpa using hi2
      have hmap_s : (sets.map fun S => msm (weights E F a.x1 S.2.length)
          (S.2.map (·.1)))[i]'hi2 =
          msm (weights E F a.x1 (sets[i]'hi2').2.length)
            ((sets[i]'hi2').2.map (·.1)) := by
        simp only [List.getElem_map]
      rw [hmap_get, hmap_s]
      have hget_q : a.qComs.toList[i]'hi1' = a.qComs.getD i MSMKZG.init := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hiq, Option.getD_some]
        simp [Array.getElem_toList]
      have hget_s : sets[i]'hi2' = sets.getD i ([], []) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2', Option.getD_some]
      rw [hget_q, hq_eval i hip, ← hget_s]
  have heval_prod : (a.qComs.toList.mapIdx fun i m =>
        gsmul (Opening.weight F E.field c.x4 i) m.eval).prod =
      msm ((List.range a.qComs.size).map (fun k => Opening.weight F E.field c.x4 k))
        (sets.map fun S => msm (weights E F a.x1 S.2.length) (S.2.map (·.1))) := by
    rw [prod_mapIdx_gsmul_map (fun m : MSMKZG (Fr p) G₁ => m.eval)
      (fun k => Opening.weight F E.field c.x4 k) a.qComs.toList]
    rw [Array.length_toList, hmap_eval]
  have hfinal : c.finalCom.eval =
      msm (weights E F c.x4 (sets.length + 1))
        ((sets.map fun S => msm (weights E F a.x1 S.2.length) (S.2.map (·.1))) ++ [b.fCom]) := by
    rw [hCe, heval_prod, ← hsets_len_qc, weights_succ]
    have hlen : ((List.range sets.length).map (fun k => Opening.weight F E.field c.x4 k)).length =
        (sets.map fun S => msm (weights E F a.x1 S.2.length) (S.2.map (·.1))).length := by
      simp
    rw [msm_append_single hlen]
  have hv_sound : c.v = (b.qEvalsOnX3.mapIdx fun i u =>
      Opening.weight F E.field c.x4 i * u).sum +
        Opening.weight F E.field c.x4 b.qEvalsOnX3.length * b.fEval :=
    Opening.vCalc_sound F E.field b.qEvalsOnX3 b.fEval c.x4 c.v hv
  have hlen_us : b.qEvalsOnX3.length = sets.length := by
    rw [hulen, hqes, ← hsets_len]
  have hv_out : c.v = ((weights E F c.x4 (sets.length + 1)).zip
      (b.qEvalsOnX3 ++ [b.fEval])).foldl (fun acc e => acc + e.1 * e.2) 0 := by
    rw [hlen_us] at hv_sound
    rw [hv_sound, weights_eq]
    have hf := foldl_weights_eq_sum_mapIdx (fun i => Opening.weight F E.field c.x4 i)
      b.qEvalsOnX3 b.fEval
    rw [hlen_us] at hf
    exact hf.symm
  refine ⟨sets, hsets, hsets_len_qc, hfresh, hfe_formula, hfinal, hv_out, hCw⟩

end Midfall.Security.Abstract
