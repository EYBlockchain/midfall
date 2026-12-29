import MidfallSecurity.Abstract.Run
import MidfallSecurity.Abstract.RowLagrange
import Midfall.Proofs.Algebra.Stages.TranscriptVEvals

/-!
# Rows M2 to M6 of T1: the record `algebraOf` holds the own split of the evaluations (layer A)

* What this file is: `algebraOf_named`: the evaluation arrays of the main package's
  `algebraOf` (the Reference's `AlgebraRead` made by name from typed reads, equal to the run's
  by `FirstHalf.algebra`) are the own split `Formulas.splitEvals` of the same evaluations.
* What it is for: the hypotheses of `identities_eq` (`Abstract/RowIdentities`), from the run.
* Where it sits: imports `Abstract/Run`; used by `Abstract/Refinement`.
* Main declarations: `algebraOf_named`.
* How to read it: `algebraOf` names each evaluation by its position in the plan's list
  `(ProtocolPlan.ofKey vk F).evals` (`Reads.evalNamed`); the own split cuts the list by the
  counts of `evalReads`. Under `TraceKey` (plan of the key, no repeated evaluation,
  `CountsAgree`, instance queries at rotation 0) the two agree.
* What it does not do: anything about the transcript (the typed reads are given).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule Midfall.Gen
open Midfall.Proofs.Algebra.Stages

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- Local copy of `map_getD_idxOf`. -/
theorem map_getD_idxOf' {N T : Type} [BEq N] [LawfulBEq N] {ns : List N} (h : ns.Nodup) {vs : List T}
    (hl : vs.length = ns.length) (d : T) : ns.map (fun n => vs.getD (ns.idxOf n) d) = vs := by
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  simp [h.idxOf_getElem, h2]

/-- Slicing commutes with mapping. -/
theorem map_slice_eq {α β : Type} (f : α → β) {L : List α} {R : List β}
    (h : L.map f = R) (o n : ℕ) :
    ((L.drop o).take n).map f = (R.drop o).take n := by
  rw [← h, List.map_take, List.map_drop]

/-- Dropping the lengths of two segments from a right-associated concatenation leaves the rest. -/
theorem drop_two_append {α : Type} (A B C : List α) :
    (A ++ (B ++ C)).drop (A.length + B.length) = C := by
  rw [← List.append_assoc, ← List.length_append, List.drop_left]

/-- The length of `ProtocolPlan.permEvals`. -/
theorem permEvals_length (P : ProtocolPlan) : ∀ (i n : ℕ),
    (P.permEvals i n).length = 3 * n - 1
  | i, 0 => by rfl
  | i, n + 1 => by
    rw [ProtocolPlan.permEvals]
    by_cases hn : n = 0
    · subst hn; simp [ProtocolPlan.permEvals]
    · simp [hn, permEvals_length P (i + 1) n]
      omega

/-- The length of `ProtocolPlan.lookupEvals`. -/
theorem lookupEvals_length (l : ℕ) : ∀ (ns : List ℕ),
    (ProtocolPlan.lookupEvals l ns).length = (ns.map (· + 3)).sum
  | [] => by simp [ProtocolPlan.lookupEvals]
  | n :: ns => by
    rw [ProtocolPlan.lookupEvals]
    simp [lookupEvals_length (l + 1) ns]
    omega


/-- A walk over the fixed queries that consumes the non-simple ones from `read` is the map of
    the verifier's fixed evaluations. -/
theorem fixedEvalsOf_go_eq_map (cs : ConstraintSystem (Fr p))
    (f : Column × Rotation → Fr p) :
    ∀ (qs : List (Column × Rotation)) (read : List (Fr p)),
      read = (qs.filter (fun q => !cs.hasSimpleSelectorCol q.1.index)).map f →
      qs.map (fun q => if cs.hasSimpleSelectorCol q.1.index then 1 else f q) =
        Formulas.fixedEvalsOf.go cs qs read
  | [], read, _ => by rfl
  | q :: qs, read, h => by
    unfold Formulas.fixedEvalsOf.go
    by_cases hq : cs.hasSimpleSelectorCol q.1.index
    · have h' : read = (qs.filter (fun q => !cs.hasSimpleSelectorCol q.1.index)).map f := by
        simpa [hq] using h
      simp [hq, fixedEvalsOf_go_eq_map cs f qs read h']
    · have h' : read = f q :: (qs.filter (fun q => !cs.hasSimpleSelectorCol q.1.index)).map f := by
        simpa [hq] using h
      have hhead : read.head?.getD 0 = f q := by rw [h']; rfl
      have htail : read.tail = (qs.filter (fun q => !cs.hasSimpleSelectorCol q.1.index)).map f := by
        rw [h']; rfl
      simp [hq, htail, fixedEvalsOf_go_eq_map cs f qs read.tail htail]
      exact hhead.symm


/-- The instance walk consumes the committed evaluations in order and computes the public ones
    by the public formula; with all query indices below 2, it is the map of the verifier. -/
theorem instanceEvalsOf_go_eq_map (d : EvaluationDomain (Fr p)) (inst : Array (Fr p)) (x : Fr p)
    (f pub : Column × Rotation → Fr p) :
    ∀ (qs : List (Column × Rotation)) (read : List (Fr p)),
      read = (qs.filter (fun q => decide (q.1.index < 1))).map f →
      (∀ q ∈ qs, q.1.index < 2) →
      (∀ q ∈ qs, ¬ q.1.index < 1 → pub q =
        ((List.range inst.size).map fun j =>
          inst.getD j 0 * Formulas.lag d x ((j : Int) - q.2.int)).sum) →
      Formulas.instanceEvalsOf.go d inst x qs read =
        some (qs.map fun q => if q.1.index < 1 then f q else pub q)
  | [], read, _, _, _ => by simp [Formulas.instanceEvalsOf.go]
  | q :: qs, read, hread, hknown, hpub => by
    unfold Formulas.instanceEvalsOf.go
    have hq2 := hknown q (by simp)
    by_cases h1 : q.1.index < 1
    · have hq0 : q.1.index = 0 := by omega
      have h' : read = f q :: (qs.filter (fun q => decide (q.1.index < 1))).map f := by
        simpa [hq0] using hread
      have htail : read.tail = (qs.filter (fun q => decide (q.1.index < 1))).map f := by
        rw [h']; rfl
      have hhead : read.head? = some (f q) := by rw [h']; rfl
      rw [h']; dsimp only
      rw [ite_eq_left h1, ← htail]
      rw [instanceEvalsOf_go_eq_map d inst x f pub qs read.tail htail
        (fun q' hq' => hknown q' (by simp [hq']))
        (fun q' hq' hq1 => hpub q' (by simp [hq']) hq1)]
      simp only [Option.map_some, List.map_cons, List.cons.injEq, true_and]
      rw [ite_eq_left h1]
    · have hq0 : q.1.index ≠ 0 := by omega
      have h' : read = (qs.filter (fun q => decide (q.1.index < 1))).map f := by
        simpa [hq0] using hread
      have hqeq : q.1.index = 1 := by omega
      have hpubq := hpub q (by simp) h1
      rw [ite_eq_right h1, ite_eq_left hqeq]
      rw [instanceEvalsOf_go_eq_map d inst x f pub qs read h'
        (fun q' hq' => hknown q' (by simp [hq']))
        (fun q' hq' hq1 => hpub q' (by simp [hq']) hq1)]
      simp only [Option.map_some, List.map_cons]
      rw [ite_eq_right h1, hpubq]

/-- Value by name within a segment. -/
theorem evalNamed_eq_getD_segment (P : ProtocolPlan) (rd : Reads (Fr p) G₁)
    {B : List (CommitSlot × Int)} {bs : List (Fr p)}
    (hseg : B.map (fun e => rd.evalNamed P e.1 e.2) = bs)
    {x : CommitSlot × Int} (hx : x ∈ B) :
    rd.evalNamed P x.1 x.2 = bs.getD (B.idxOf x) 0 := by
  have hi := List.idxOf_lt_length_of_mem hx
  have hlen : B.idxOf x < (B.map (fun e => rd.evalNamed P e.1 e.2)).length := by
    simp [hi]
  rw [← hseg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp only [Option.getD_some, List.getElem_map, List.getElem_idxOf hi]

/-- Converse of `ofKey` pieces for evals. -/
theorem evals_map_evalNamed (P : ProtocolPlan) (rd : Reads (Fr p) G₁)
    (h : P.evals.Nodup) (hl : rd.evals.length = P.evals.length) :
    P.evals.map (fun e => rd.evalNamed P e.1 e.2) = rd.evals := by
  unfold Reads.evalNamed
  exact map_getD_idxOf' h hl 0


/-- A left fold over `zip` that adds products is the sum of the products at the same positions. -/
theorem foldl_zip_add_mul (a b : List (Fr p)) (h : a.length = b.length) :
    (List.zip a b).foldl (fun acc e => acc + e.1 * e.2) 0 =
      ((List.range a.length).map fun j => a.getD j 0 * b.getD j 0).sum := by
  have hlen : (List.zip a b).length = a.length := by
    simp [List.length_zip, h]
  rw [List.sum_eq_foldl, ← List.foldl_map]
  congr 1
  refine List.ext_getElem ?_ ?_
  · simp [hlen]
  · intro i h1 h2
    have hi1 : i < a.length := by simpa [hlen] using h1
    have hi2 : i < b.length := by rw [← h]; exact hi1
    simp [List.getElem_zip, List.getD_eq_getElem?_getD, hi1, hi2]

/-- Flattening a map that gives singletons is a map. -/
theorem flatMap_singleton_eq_map {α β : Type} (g : α → β) : ∀ (l : List α),
    List.flatMap (fun a => [g a]) l = l.map g
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, flatMap_singleton_eq_map g l]

/-- The Reference's evaluation of the public inputs at `x` is the own Lagrange formula. -/
theorem publicEvalOf_eq (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (x : Fr p) :
    publicEvalOf vk inst x =
      ((List.range inst.size).map fun j =>
        inst.getD j 0 * Formulas.lag vk.domain x (j : Int)).sum := by
  unfold publicEvalOf instLagrange
  rw [VerifyingKey.n, lIRange_eq_lag]
  simp only [List.map_id', List.bind_eq_flatMap, List.pure_def, flatMap_singleton_eq_map]
  change List.foldl (fun a e => a + e.1 * e.2) 0
    (inst.toList.zip (((List.range inst.size).map fun i : ℕ => (i : Int)).map
      (Formulas.lag vk.domain x))) = _
  have hlen : inst.toList.length =
      (((List.range inst.size).map fun i : ℕ => (i : Int)).map
        (Formulas.lag vk.domain x)).length := by simp
  rw [foldl_zip_add_mul inst.toList
    (((List.range inst.size).map fun i : ℕ => (i : Int)).map (Formulas.lag vk.domain x)) hlen]
  have hb : ∀ j < inst.size,
      (((List.range inst.size).map fun i : ℕ => (i : Int)).map
        (Formulas.lag vk.domain x)).getD j 0 = Formulas.lag vk.domain x (j : Int) := by
    intro j hj
    have hgt : j < (((List.range inst.size).map fun i : ℕ => (i : Int)).map
        (Formulas.lag vk.domain x)).length := by simp [hj]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgt]
    simp [List.getElem_map, List.getElem_range, hj]
  rw [Array.length_toList]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj' : j < inst.size := List.mem_range.mp hj
  have ha : inst.toList.getD j 0 = inst.getD j 0 := by
    have hilt : j < inst.toList.length := by simpa using hj'
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
      Array.getElem?_eq_getElem (by simpa using hj'), List.getElem?_eq_getElem hilt]
  rw [ha, hb j hj']


/-- The second of three distinct elements has index 1. -/
theorem idxOf_second_of_ne {α : Type} [BEq α] [LawfulBEq α] {x y : α} {rest : List α}
    (hxy : x ≠ y) : List.idxOf y (x :: y :: rest) = 1 := by
  rw [List.idxOf_cons_ne _ hxy, List.idxOf_cons_self]

/-- The third of three distinct elements has index 2. -/
theorem idxOf_third_of_ne {α : Type} [BEq α] [LawfulBEq α] {x y z : α} {rest : List α}
    (hxz : x ≠ z) (hyz : y ≠ z) :
    List.idxOf z (x :: y :: z :: rest) = 2 := by
  rw [List.idxOf_cons_ne _ hxz, List.idxOf_cons_ne _ hyz, List.idxOf_cons_self]

/-- The positions of the three rotation names of a permutation product in `permEvals`. -/
theorem permEvals_idxOf (P : ProtocolPlan) (hpos : 0 < P.rotationLast) :
    ∀ (n i j : ℕ), j < n →
      let L := P.permEvals i n
      L.idxOf (.permProduct 0 (i + j), 0) = 3 * j ∧
      L.idxOf (.permProduct 0 (i + j), 1) = 3 * j + 1 ∧
      (j + 1 < n →
        L.idxOf (.permProduct 0 (i + j), -(P.rotationLast : Int)) = 3 * j + 2)
  | 0, _, _, hj => by omega
  | 1, i, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp [ProtocolPlan.permEvals]
  | n + 2, i, j, hj => by
    have hstep : P.permEvals i (n + 2) =
        [(CommitSlot.permProduct 0 i, 0), (CommitSlot.permProduct 0 i, 1),
          (CommitSlot.permProduct 0 i, -(P.rotationLast : Int))] ++
        P.permEvals (i + 1) (n + 1) := by
      rw [ProtocolPlan.permEvals]
      simp
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep]; simp
      · rw [hstep]
        simp only [List.cons_append, List.nil_append]
        exact idxOf_second_of_ne (by
          intro h; injection h with _ hr; omega)
      · intro _
        rw [hstep]
        simp only [List.cons_append, List.nil_append]
        exact idxOf_third_of_ne
          (by intro h; injection h with _ hr; omega)
          (by intro h; injection h with _ hr; omega)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hj' : j' < n + 1 := by omega
      have hlt := permEvals_idxOf P hpos (n + 1) (i + 1) j' hj'
      have eidx : i + (j' + 1) = i + 1 + j' := by omega
      rw [eidx]
      have hneq : CommitSlot.permProduct 0 (i + 1 + j') ≠ CommitSlot.permProduct 0 i := by
        intro heq
        injection heq with _ hnat
        omega
      have hnot : ∀ r : Int, (CommitSlot.permProduct 0 (i + 1 + j'), r) ∉
          [(CommitSlot.permProduct 0 i, (0 : Int)), (CommitSlot.permProduct 0 i, 1),
            (CommitSlot.permProduct 0 i, -(P.rotationLast : Int))] := by
        intro r hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with h | h | h
        · exact hneq h.1
        · exact hneq h.1
        · exact hneq h.1
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep, List.idxOf_append_of_notMem (hnot 0)]
        simp only [List.length_cons, List.length_nil]
        rw [hlt.1]
        omega
      · rw [hstep, List.idxOf_append_of_notMem (hnot 1)]
        simp only [List.length_cons, List.length_nil]
        rw [hlt.2.1]
        omega
      · intro hcond
        rw [hstep, List.idxOf_append_of_notMem (hnot _)]
        simp only [List.length_cons, List.length_nil]
        rw [hlt.2.2 (by omega)]
        omega


/-- Cutting a concatenation by segment sizes whose sum is the first part's length ignores the
    tail. -/
theorem cut_append_eq_of_sum_length {α : Type} (sizes : List ℕ) (vals extra : List α)
    (h : sizes.sum = vals.length) : Formulas.cut sizes (vals ++ extra) = Formulas.cut sizes vals := by
  induction sizes generalizing vals with
  | nil => rfl
  | cons k ks ih =>
    simp only [Formulas.cut, List.sum_cons] at h ⊢
    have hk : k ≤ vals.length := by omega
    rw [List.take_append_of_le_length hk, List.drop_append_of_le_length hk]
    congr 1
    refine ih (vals.drop k) ?_
    rw [List.length_drop]
    omega

/-- The length of `lookupEvalNames`. -/
theorem lookupEvalNames_length (l n : ℕ) :
    (lookupEvalNames l n).length = n + 3 := by
  simp [lookupEvalNames]

/-- Cutting a flattened list of lookup blocks by their sizes gives the blocks. -/
theorem cut_mapIdx_lookupEvalNames (ns : List ℕ) (l : ℕ)
    (f : CommitSlot × Int → Fr p) :
    Formulas.cut (ns.map (· + 3))
      (((ns.mapIdx fun i n => lookupEvalNames (l + i) n).map (List.map f)).flatten) =
      (ns.mapIdx fun i n => (lookupEvalNames (l + i) n).map f) := by
  induction ns generalizing l with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.mapIdx_cons, List.map_cons, List.flatten_cons, Nat.add_zero, Formulas.cut]
    rw [List.cons.injEq]
    refine ⟨?_, ?_⟩
    · have hlen : ((lookupEvalNames l n).map f).length = n + 3 := by
        simp [lookupEvalNames_length]
      rw [List.take_append_of_le_length (i := n + 3) (l₁ := (lookupEvalNames l n).map f)
        (l₂ := List.flatten (List.map (List.map f)
          (List.mapIdx (fun i n => lookupEvalNames (l + (i + 1)) n) ns))) (by rw [hlen])]
      rw [← hlen, List.take_length]
    · have hlen : ((lookupEvalNames l n).map f).length = n + 3 := by
        simp [lookupEvalNames_length]
      rw [List.drop_append_of_le_length (i := n + 3) (l₁ := (lookupEvalNames l n).map f)
        (l₂ := List.flatten (List.map (List.map f)
          (List.mapIdx (fun i n => lookupEvalNames (l + (i + 1)) n) ns))) (by rw [hlen])]
      rw [← hlen, List.drop_length, List.nil_append]
      have hmap : (fun i n => lookupEvalNames (l + (i + 1)) n) =
          (fun i n => lookupEvalNames ((l + 1) + i) n) := by
        funext i n
        have h : l + (i + 1) = (l + 1) + i := by omega
        rw [h]
      have hmap2 : (fun i n => List.map f (lookupEvalNames (l + (i + 1)) n)) =
          (fun i n => List.map f (lookupEvalNames ((l + 1) + i) n)) := by
        funext i n
        have h : l + (i + 1) = (l + 1) + i := by omega
        rw [h]
      rw [hmap, hmap2]
      exact ih (l + 1)


/-- Mapping after `mapIdx` applies the map to each value. -/
theorem map_mapIdx {α β γ : Type} (g : β → γ) (f : ℕ → α → β) :
    ∀ (l : List α), (l.mapIdx f).map g = l.mapIdx (fun i a => g (f i a))
  | [] => rfl
  | a :: l => by
    simp only [List.mapIdx_cons, List.map_cons, map_mapIdx g (fun i => f (i + 1)) l]

theorem block_tuple_eq_lookupSetOf (l n : ℕ) (f : CommitSlot × Int → Fr p) :
    let b := (lookupEvalNames l n).map f
    (⟨b.getD 0 0, ((b.drop 1).take n).toArray, b.getD (n + 1) 0, b.getD (n + 2) 0⟩ :
      Logup.Evals (Fr p)) = lookupSetOf l n f := by
  dsimp only
  unfold lookupSetOf
  rw [Logup.Evals.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- multiplicities at x
    simp [lookupEvalNames, List.getD_eq_getElem?_getD]
  · -- helper evaluations
    congr 1
    simp [lookupEvalNames, List.getD_eq_getElem?_getD, List.drop_append, List.take_append,
      List.map_map, Function.comp_def]
  · -- accumulator at x
    simp only [lookupEvalNames, List.map_append, List.getD_eq_getElem?_getD]
    simp only [List.getElem?_append, List.length_map, List.length_range,
      List.length_singleton, List.length_cons, List.length_nil, List.length_append]
    simp
  · -- accumulator at next row
    simp only [lookupEvalNames, List.map_append, List.getD_eq_getElem?_getD]
    simp only [List.getElem?_append, List.length_map, List.length_range,
      List.length_singleton, List.length_cons, List.length_nil, List.length_append]
    simp

/-- **In words.** For typed reads `rd` with as many evaluations as the plan names, the arrays of
    `algebraOf` are the own split of `rd.evals`: fixed values with the simple selectors back-filled
    by 1, the instance values (committed ones read, the public one `Σ inst_j·L_j(x)`), advice,
    sigma, permutation sets (`permSetsOf`), lookups and trash.
    **Hypotheses.** `hk` (Core's `KeyShape`), `hlen`.
    **Does not say** anything about `x`, the limbs or the challenges.
    **Proof.** `ProtocolPlan.ofKey` lists the evaluations in reading order (the order of
    `evalReads`); with `TraceKey.evals` (`Nodup`) the position of a name is its place in that
    order; `fixedEvalsOf` is the back-fill under `CountsAgree`; the public value uses
    `lIRange = lag` (as in `lagrangeTriple_eq`). -/
theorem algebraOf_named (vk : VerifyingKey (Fr p) G₁) (F : Features) (inst : Array (Fr p))
    (hk : KeyShape vk F) (rd : Reads (Fr p) G₁)
    (hlen : rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length) :
    let alg := algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd
    let e := Formulas.splitEvals vk F rd.evals
    alg.fixedEvals.toList = Formulas.fixedEvalsOf vk.cs e.fixedRead ∧
    (∃ ie : Array (Fr p), alg.instanceEvals = #[ie] ∧
      Formulas.instanceEvalsOf vk.cs vk.domain inst rd.x e.committed = some ie.toList) ∧
    alg.adviceEvals = #[e.advice.toArray] ∧
    alg.permutationsCommon.permutationEvals.toList = e.sigma ∧
    alg.permutationsEvaluated.map (·.sets) = #[(permSetsOf e.perm (permSets vk)).toArray] ∧
    alg.lookupsEvaluated.map (·.map (·.evaluated)) =
      #[(e.lookups.map fun ev => (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ :
        Logup.Evals (Fr p))).toArray] ∧
    alg.trashcansEvaluated.map (·.map (·.evaluated)) =
      #[(e.trash.map fun t => (⟨t⟩ : Trash.Eval (Fr p))).toArray] := by

  let P := ProtocolPlan.ofKey vk F
  let f : CommitSlot × Int → Fr p := fun e => rd.evalNamed P e.1 e.2
  have hmap : P.evals.map f = rd.evals := evals_map_evalNamed P rd hk.trace.evals hlen
  have hcomm : F.committedInstances = true := hk.trace.committed
  have hcounts : CountsAgree vk F := hk.trace.counts
  let cs := vk.cs
  let S1 := P.instanceQueries.map (fun q => (CommitSlot.instance_ 0 q.1, q.2))
  let S2 := P.adviceQueries.map (fun q => (CommitSlot.advice 0 q.1, q.2))
  let S3 := P.fixedQueries.map (fun q => (CommitSlot.fixed q.1, q.2))
  let S4 := (List.range P.permColumns).map (fun i => (CommitSlot.sigma i, (0 : Int)))
  let S5 := P.permEvals 0 P.permSets
  let S6 := ProtocolPlan.lookupEvals 0 P.helpers
  let S7 := (List.range P.trash).map (fun i => (CommitSlot.trash 0 i, (0 : Int)))
  have hE : P.evals = S1 ++ S2 ++ S3 ++ S4 ++ S5 ++ S6 ++ S7 := rfl
  have hEright : P.evals =
      S1 ++ (S2 ++ (S3 ++ (S4 ++ (S5 ++ (S6 ++ S7))))) := by
    rw [hE]; simp only [List.append_assoc]
  -- try lengths by simp
  have hlen1 : S1.length = committedInstanceEvals vk F := by
    simp [S1, P, ProtocolPlan.ofKey, queryKeys, committedInstanceEvals, committedColumns, hcomm,
      List.filter_map, Function.comp_def]
  have hlen2 : S2.length = vk.cs.adviceQueries.size := by
    simp [S2, P, ProtocolPlan.ofKey, queryKeys]
  have hlen3 : S3.length = fixedEvals vk := by
    have hc1 : fixedEvals vk = openedFixedQueries vk := hcounts.1
    rw [hc1]
    simp [S3, P, ProtocolPlan.ofKey, queryKeys, openedFixedQueries, List.filter_map, Function.comp_def]
  have hlen4 : S4.length = vk.permutation.commitments.size := by
    rw [hcounts.2.1]
    simp [S4, P, ProtocolPlan.ofKey]
  have hlen5 : S5.length = permEvals (permSets vk) := by
    simp [S5, P, ProtocolPlan.ofKey, permEvals_length, Schedule.permEvals]
  have hlen6 : S6.length = ((ProtocolPlan.ofKey vk F).helpers.map (· + 3)).sum := by
    simp [S6, P, lookupEvals_length]
  have hlen7 : S7.length = vk.cs.trashcans.size := by
    simp [S7, P, ProtocolPlan.ofKey]
  -- slices
  have hslice1 : (P.evals.drop 0).take S1.length = S1 := by
    rw [hEright]; simp
  have hseg1 : S1.map f = (rd.evals.drop 0).take S1.length := by
    have h := map_slice_eq f hmap 0 S1.length
    rw [hslice1] at h; exact h
  have hslice2 : (P.evals.drop S1.length).take S2.length = S2 := by
    rw [hEright, List.drop_left, List.take_left]
  have hseg2 : S2.map f = (rd.evals.drop S1.length).take S2.length := by
    have h := map_slice_eq f hmap S1.length S2.length
    rw [hslice2] at h; exact h
  have hslice3 : (P.evals.drop (S1.length + S2.length)).take S3.length = S3 := by
    rw [hEright, drop_two_append S1 S2 _, List.take_left]
  have hseg3 : S3.map f = (rd.evals.drop (S1.length + S2.length)).take S3.length := by
    have h := map_slice_eq f hmap (S1.length + S2.length) S3.length
    rw [hslice3] at h; exact h
  have hdrop3 : P.evals.drop (S1.length + S2.length) =
      S3 ++ (S4 ++ (S5 ++ (S6 ++ S7))) := by
    rw [hEright]; exact drop_two_append S1 S2 _
  have hslice3' : (P.evals.drop (S1.length + S2.length)).take S3.length = S3 := by
    rw [hdrop3]; exact List.take_left
  have hslice4 : (P.evals.drop (S1.length + S2.length + S3.length)).take S4.length = S4 := by
    have ho : S1.length + S2.length + S3.length =
        (S1.length + S2.length) + S3.length := by omega
    rw [ho, ← List.drop_drop (j := S1.length + S2.length) (i := S3.length), hdrop3, List.drop_left]
    exact List.take_left
  have hseg4 : S4.map f = (rd.evals.drop (S1.length + S2.length + S3.length)).take S4.length := by
    have h := map_slice_eq f hmap (S1.length + S2.length + S3.length) S4.length
    rw [hslice4] at h; exact h
  have hdrop4 : P.evals.drop (S1.length + S2.length + S3.length) =
      S4 ++ (S5 ++ (S6 ++ S7)) := by
    have ho : S1.length + S2.length + S3.length =
        (S1.length + S2.length) + S3.length := by omega
    rw [ho, ← List.drop_drop (j := S1.length + S2.length) (i := S3.length), hdrop3, List.drop_left]
  have hdrop5 : P.evals.drop (S1.length + S2.length + S3.length + S4.length) =
      S5 ++ (S6 ++ S7) := by
    have ho : S1.length + S2.length + S3.length + S4.length =
        (S1.length + S2.length + S3.length) + S4.length := by omega
    rw [ho, ← List.drop_drop (j := S1.length + S2.length + S3.length) (i := S4.length),
      hdrop4, List.drop_left]
  have hslice5 : (P.evals.drop (S1.length + S2.length + S3.length + S4.length)).take
      S5.length = S5 := by
    rw [hdrop5]; exact List.take_left
  have hseg5 : S5.map f = (rd.evals.drop
      (S1.length + S2.length + S3.length + S4.length)).take S5.length := by
    have h := map_slice_eq f hmap (S1.length + S2.length + S3.length + S4.length) S5.length
    rw [hslice5] at h; exact h
  have hdrop6 : P.evals.drop (S1.length + S2.length + S3.length + S4.length + S5.length) =
      S6 ++ S7 := by
    have ho : S1.length + S2.length + S3.length + S4.length + S5.length =
        (S1.length + S2.length + S3.length + S4.length) + S5.length := by omega
    rw [ho, ← List.drop_drop (j := S1.length + S2.length + S3.length + S4.length)
      (i := S5.length), hdrop5, List.drop_left]
  have hslice6 : (P.evals.drop
      (S1.length + S2.length + S3.length + S4.length + S5.length)).take S6.length = S6 := by
    rw [hdrop6]; exact List.take_left
  have hseg6 : S6.map f = (rd.evals.drop
      (S1.length + S2.length + S3.length + S4.length + S5.length)).take S6.length := by
    have h := map_slice_eq f hmap
      (S1.length + S2.length + S3.length + S4.length + S5.length) S6.length
    rw [hslice6] at h; exact h
  have hdrop7 : P.evals.drop
      (S1.length + S2.length + S3.length + S4.length + S5.length + S6.length) = S7 := by
    have ho : S1.length + S2.length + S3.length + S4.length + S5.length + S6.length =
        (S1.length + S2.length + S3.length + S4.length + S5.length) + S6.length := by omega
    rw [ho, ← List.drop_drop
      (j := S1.length + S2.length + S3.length + S4.length + S5.length) (i := S6.length),
      hdrop6, List.drop_left]
  have hslice7 : (P.evals.drop
      (S1.length + S2.length + S3.length + S4.length + S5.length + S6.length)).take
      S7.length = S7 := by
    rw [hdrop7]; simp
  have hseg7 : S7.map f = (rd.evals.drop
      (S1.length + S2.length + S3.length + S4.length + S5.length + S6.length)).take
      S7.length := by
    have h := map_slice_eq f hmap
      (S1.length + S2.length + S3.length + S4.length + S5.length + S6.length) S7.length
    rw [hslice7] at h; exact h
  -- abbreviations and component equalities
  let nI := committedInstanceEvals vk F
  let nA := vk.cs.adviceQueries.size
  let nF := fixedEvals vk
  let nS := vk.permutation.commitments.size
  let nP := permEvals (permSets vk)
  let nT := vk.cs.trashcans.size
  have hnI : nI = S1.length := hlen1.symm
  have hnA : nA = S2.length := hlen2.symm
  have hnF : nF = S3.length := hlen3.symm
  have hnS : nS = S4.length := hlen4.symm
  have hnP : nP = S5.length := hlen5.symm
  have hnT : nT = S7.length := hlen7.symm
  have he_advice : S2.map f = (Formulas.splitEvals vk F rd.evals).advice := by
    simp only [Formulas.splitEvals]
    rw [← hlen1, ← hlen2, hseg2]
  have he_sigma : S4.map f = (Formulas.splitEvals vk F rd.evals).sigma := by
    simp only [Formulas.splitEvals]
    rw [← hlen1, ← hlen2, ← hlen3, ← hlen4, hseg4]
  have he_fixed : S3.map f = (Formulas.splitEvals vk F rd.evals).fixedRead := by
    simp only [Formulas.splitEvals]
    rw [← hlen1, ← hlen2, ← hlen3, hseg3]
  have hhelpers : P.helpers = helperCounts vk := rfl
  have he_trash : S7.map f = (Formulas.splitEvals vk F rd.evals).trash := by
    simp only [Formulas.splitEvals]
    rw [← hlen7, ← hhelpers, ← hlen6, ← hlen1, ← hlen2, ← hlen3, ← hlen4, ← hlen5,
      List.drop_drop, hseg7]
  have he_perm : S5.map f = (Formulas.splitEvals vk F rd.evals).perm := by
    simp only [Formulas.splitEvals]
    rw [← hlen1, ← hlen2, ← hlen3, ← hlen4, ← hlen5, hseg5]
  obtain ⟨b, hbf, hbn⟩ := hk.blinding
  have hbl : Schedule.blinding vk = b := by
    unfold Schedule.blinding; rw [hbf]
  have hpos : 0 < P.rotationLast := by
    change 0 < Schedule.blinding vk + 1
    omega
  let e := Formulas.splitEvals vk F rd.evals
  let alg := algebraOf P vk inst rd
  have hfx : alg.fixedEvals.toList = Formulas.fixedEvalsOf vk.cs e.fixedRead := by
    let qs := vk.cs.fixedQueries.toList
    let g : Column × Rotation → Fr p := fun q => rd.evalNamed P (.fixed q.1.index) q.2.int
    have hS3vals : S3.map f =
        (qs.filter (fun q => !vk.cs.hasSimpleSelectorCol q.1.index)).map g := by
      simp [S3, P, ProtocolPlan.ofKey, queryKeys, qs, g, f, List.filter_map,
        Function.comp_def, List.map_map]
    have hread : e.fixedRead =
        (qs.filter (fun q => !vk.cs.hasSimpleSelectorCol q.1.index)).map g := by
      rw [← he_fixed, hS3vals]
    have hgo := fixedEvalsOf_go_eq_map vk.cs g qs e.fixedRead hread
    have hgo' : qs.map (fun q =>
        if vk.cs.hasSimpleSelectorCol q.1.index then (1 : Fr p) else g q) =
        Formulas.fixedEvalsOf vk.cs e.fixedRead := by
      simpa [qs, Formulas.fixedEvalsOf] using hgo
    rw [← hgo']
    simp [alg, algebraOf, qs, g]
  have hae : alg.adviceEvals = #[e.advice.toArray] := by
    have hlin : S2.map f = e.advice := he_advice
    have hvals : (vk.cs.adviceQueries.toList.map fun q =>
        rd.evalNamed P (.advice 0 q.1.index) q.2.int) = e.advice := by
      rw [← hlin]
      simp [S2, P, ProtocolPlan.ofKey, queryKeys, f, List.map_map, Function.comp_def]
    have h1 : alg.adviceEvals = #[(vk.cs.adviceQueries.toList.map fun q =>
        rd.evalNamed P (.advice 0 q.1.index) q.2.int).toArray] := by
      simp [alg, algebraOf]
    rw [h1, hvals]
  have hpc : alg.permutationsCommon.permutationEvals.toList = e.sigma := by
    have hvals : (List.range P.permColumns).map (fun i =>
        rd.evalNamed P (.sigma i) 0) = e.sigma := by
      rw [← he_sigma]
      simp [S4, f, List.map_map, Function.comp_def]
    simp [alg, algebraOf, hvals]
  have hte : alg.trashcansEvaluated.map (·.map (·.evaluated)) =
      #[(e.trash.map fun t => (⟨t⟩ : Trash.Eval (Fr p))).toArray] := by
    have hvals : (List.range P.trash).map (fun i =>
        rd.evalNamed P (.trash 0 i) 0) = e.trash := by
      rw [← he_trash]
      simp [S7, f, List.map_map, Function.comp_def]
    have hvalsM : (List.range P.trash).map (fun i =>
        (⟨rd.evalNamed P (.trash 0 i) 0⟩ : Trash.Eval (Fr p))) =
        e.trash.map fun t => (⟨t⟩ : Trash.Eval (Fr p)) := by
      have hc := congrArg (List.map fun t : Fr p => (⟨t⟩ : Trash.Eval (Fr p))) hvals
      simpa [List.map_map, Function.comp_def] using hc
    simp [alg, algebraOf, hvalsM, List.map_map, Function.comp_def]
  have he_committed : S1.map f = e.committed := by
    simp only [e, Formulas.splitEvals]
    rw [← hlen1]
    simpa using hseg1
  let qsI := vk.cs.instanceQueries.toList
  let gI : Column × Rotation → Fr p := fun q =>
    rd.evalNamed P (.instance_ 0 q.1.index) q.2.int
  have hS1vals : S1.map f =
      (qsI.filter fun q => decide (q.1.index < 1)).map gI := by
    simp [S1, P, ProtocolPlan.ofKey, queryKeys, committedColumns, hcomm, qsI, gI, f,
      List.filter_map, Function.comp_def, List.map_map]
  have hreadI : e.committed =
      (qsI.filter fun q => decide (q.1.index < 1)).map gI := by
    rw [← he_committed, hS1vals]
  have hknownI : ∀ q ∈ qsI, q.1.index < 2 := by
    intro q hq
    exact hk.trace.instances q (by simpa [qsI] using hq)
  have hpubI : ∀ q ∈ qsI, ¬ q.1.index < 1 →
      publicEvalOf vk inst rd.x =
        ((List.range inst.size).map fun j =>
          inst.getD j 0 * Formulas.lag vk.domain rd.x ((j : Int) - q.2.int)).sum := by
    intro q hq _
    rw [publicEvalOf_eq, hk.trace.rotations q (by simpa [qsI] using hq)]
    simp
  let ie : Array (Fr p) := (qsI.map fun q =>
    if q.1.index < 1 then gI q else publicEvalOf vk inst rd.x).toArray
  have hie1 : alg.instanceEvals = #[ie] := by
    simp [alg, algebraOf, ie, qsI, gI]
  have hie2 : Formulas.instanceEvalsOf vk.cs vk.domain inst rd.x e.committed =
      some ie.toList := by
    have hgo := instanceEvalsOf_go_eq_map vk.domain inst rd.x gI
      (fun _ => publicEvalOf vk inst rd.x) qsI e.committed hreadI hknownI hpubI
    have h1 : Formulas.instanceEvalsOf vk.cs vk.domain inst rd.x e.committed = some
        (qsI.map fun q => if q.1.index < 1 then gI q else publicEvalOf vk inst rd.x) := by
      simpa [Formulas.instanceEvalsOf, qsI] using hgo
    rw [h1]
  -- permutation products
  have hS5_len : S5.length = 3 * P.permSets - 1 := by
    simp [S5, permEvals_length]
  have hidx0 : ∀ i < P.permSets,
      S5.idxOf (.permProduct 0 i, (0 : Int)) = 3 * i ∧
      S5.idxOf (.permProduct 0 i, (1 : Int)) = 3 * i + 1 ∧
      (i + 1 < P.permSets →
        S5.idxOf (.permProduct 0 i, -(P.rotationLast : Int)) = 3 * i + 2) := by
    intro i hi
    have h := permEvals_idxOf P hpos P.permSets 0 i hi
    simpa [S5, Nat.zero_add] using h
  have hperm_get (x : CommitSlot × Int) (hx : x ∈ S5) :
      rd.evalNamed P x.1 x.2 = e.perm.getD (S5.idxOf x) 0 := by
    have h := evalNamed_eq_getD_segment P rd (B := S5) (bs := e.perm) (by
      simpa [f] using he_perm) hx
    exact h
  have hsets_list : (List.range P.permSets).map (permEvalsOf P rd) =
      permSetsOf e.perm (permSets vk) := by
    apply List.ext_getElem
    · simp [permSetsOf, P, ProtocolPlan.ofKey]
    · intro i h1 h2
      have hi : i < P.permSets := by simpa using h1
      have hidx := hidx0 i hi
      have hkpos : 0 < P.permSets := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
      have hlt_len : 3 * i < S5.length := by rw [hS5_len]; omega
      have hmem0 : (.permProduct 0 i, (0 : Int)) ∈ S5 :=
        List.idxOf_lt_length_iff.mp (by rw [hidx.1]; exact hlt_len)
      have hlt_len1 : 3 * i + 1 < S5.length := by rw [hS5_len]; omega
      have hmem1 : (.permProduct 0 i, (1 : Int)) ∈ S5 :=
        List.idxOf_lt_length_iff.mp (by rw [hidx.2.1]; exact hlt_len1)
      have h0 : rd.evalNamed P (.permProduct 0 i) 0 = e.perm.getD (3 * i) 0 := by
        rw [hperm_get _ hmem0, hidx.1]
      have h1v : rd.evalNamed P (.permProduct 0 i) 1 = e.perm.getD (3 * i + 1) 0 := by
        rw [hperm_get _ hmem1, hidx.2.1]
      have hlast : (if i + 1 < P.permSets then
            some (rd.evalNamed P (.permProduct 0 i) (-(P.rotationLast : Int)))
          else none) =
          (if i + 1 < permSets vk then
            some (e.perm.getD (3 * i + 2) 0) else none) := by
        by_cases hc : i + 1 < P.permSets
        · have hc' : i + 1 < permSets vk := hc
          have hlt2 : 3 * i + 2 < S5.length := by rw [hS5_len]; omega
          have hmem2 : (.permProduct 0 i, -(P.rotationLast : Int)) ∈ S5 :=
            List.idxOf_lt_length_iff.mp (by rw [hidx.2.2 hc]; exact hlt2)
          have h2 := hperm_get _ hmem2
          rw [hidx.2.2 hc] at h2
          simp [hc, hc', h2]
        · have hc' : ¬ i + 1 < permSets vk := hc
          simp [hc, hc']
      simp only [List.getElem_map, List.getElem_range]
      have hR : (permSetsOf e.perm (permSets vk))[i] =
          ({ permutationProductEval := e.perm.getD (3 * i) 0
             permutationProductNextEval := e.perm.getD (3 * i + 1) 0
             permutationProductLastEval :=
               if i + 1 < permSets vk then some (e.perm.getD (3 * i + 2) 0) else none } :
            Permutation.SetEvaluated (Fr p)) := by
        simp only [permSetsOf, List.getElem_map, List.getElem_range]
      rw [hR]
      unfold permEvalsOf
      rw [h0, h1v, hlast]
  have hpe : alg.permutationsEvaluated.map (·.sets) =
      #[(permSetsOf e.perm (permSets vk)).toArray] := by
    have h1 : alg.permutationsEvaluated.map (·.sets) =
        #[((List.range P.permSets).map (permEvalsOf P rd)).toArray] := by
      simp [alg, algebraOf]
    rw [h1, hsets_list]
  -- lookups
  have he1 : rd.evals.drop
      (committedInstanceEvals vk F + vk.cs.adviceQueries.size + fixedEvals vk +
        vk.permutation.commitments.size + permEvals (permSets vk)) =
      S6.map f ++ S7.map f := by
    rw [← hlen1, ← hlen2, ← hlen3, ← hlen4, ← hlen5, ← hmap]
    rw [← List.map_drop]
    rw [hdrop6, List.map_append]
  have hsum6 : (P.helpers.map (· + 3)).sum = (S6.map f).length := by
    rw [List.length_map]
    exact hlen6.symm
  have hcutEq : Formulas.cut ((P.helpers).map (· + 3))
      (rd.evals.drop
        (committedInstanceEvals vk F + vk.cs.adviceQueries.size + fixedEvals vk +
          vk.permutation.commitments.size + permEvals (permSets vk))) =
      (P.helpers.mapIdx fun i n => (lookupEvalNames i n).map f) := by
    rw [he1, cut_append_eq_of_sum_length _ _ _ hsum6]
    have hS6map : S6.map f =
        (((P.helpers.mapIdx fun i n => lookupEvalNames (0 + i) n).map
          (List.map f)).flatten) := by
      change (ProtocolPlan.lookupEvals 0 P.helpers).map f = _
      rw [lookupEvals_eq]
      simp [List.map_flatten, List.map_map, Function.comp_def]
    rw [hS6map]
    simpa [Nat.zero_add] using cut_mapIdx_lookupEvalNames P.helpers 0 f
  have hlookupSet : ∀ l n, lookupEvalsOf P rd l n = lookupSetOf l n f := by
    intro l n; rfl
  have hlookups_list :
      (P.helpers.mapIdx fun l n => lookupEvalsOf P rd l n) =
      e.lookups.map fun ev =>
        (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p)) := by
    have he_lookups : e.lookups =
        (P.helpers.zip (P.helpers.mapIdx fun i n => (lookupEvalNames i n).map f)).map
          fun p => (p.2.getD 0 0, (p.2.drop 1).take p.1,
            p.2.getD (p.1 + 1) 0, p.2.getD (p.1 + 2) 0) := by
      simp only [e, Formulas.splitEvals]
      rw [show helperCounts vk = P.helpers from rfl, hcutEq]
    rw [he_lookups]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < P.helpers.length := by simpa using h1
      simp only [List.getElem_map, List.getElem_zip, List.getElem_mapIdx, Nat.zero_add]
      rw [hlookupSet]
      exact (block_tuple_eq_lookupSetOf i (P.helpers[i]) f).symm
  have hle : alg.lookupsEvaluated.map (·.map (·.evaluated)) =
      #[(e.lookups.map fun ev =>
        (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p))).toArray] := by
    have h1 : alg.lookupsEvaluated.map (·.map (·.evaluated)) =
        #[(P.helpers.mapIdx fun l n => lookupEvalsOf P rd l n).toArray] := by
      simp [alg, algebraOf, map_mapIdx]
    rw [h1, hlookups_list]
  
  exact ⟨hfx, ⟨ie, hie1, hie2⟩, hae, hpc, hpe, hle, hte⟩


end Midfall.Security.Abstract
