import Midfall.Proofs.Algebra.Stages.OpeningRef.Batch
import Midfall.Proofs.Grouping.Rename

/-!
# Midfall.Proofs.Algebra.Stages.OpeningRef.BuildQ: the batched commitments and evaluations

## Purpose
On the groups of the plan the part of `multi_prepare` between `x1` and `x2` succeeds. It returns the
points and the batched evaluations that the typed opening computes, and one linear combination for
each set whose value is the batched commitment. Layer: algebra (SPEC §10), part 2, group V6 of
docs/STAGES.md.

## Main definitions
* `IsSet`: the slot number `i` of the grouping is the point set `S` of the plan.
* `Loop`: what the loop over the commitments leaves, set by set.
* `powerCount`, `x1Powers`: how many powers of `x1` there are, and the powers.

## Main statements
* `sets_partner`: **the slots in the order of `buildQ` are the point sets of the plan**, one by one.
* `loop_ok`: the loop succeeds. `Loop.buildQ_run`: the rest of the run.
* `batch_com`: the linear combination of a set has the value of the batched commitment.
* `buildQ_ok`: **the result of `buildQ`.**

## Proof strategy
`Grouped` gives the order of the sets as three equal lists (points, evaluations, values); from them
each slot gets its partner in the plan. The sizes that the Rust code compares agree because both
come from the commitments of the set. The three results are then compared entry by entry.

## Assumptions
`hcut`: the feature `truncatedChallenges` is the plan's. `hne`: no set is empty (`sets_nonempty`);
the Rust code panics on an empty one (`arithmetic.rs:310`).

## Not covered
The transcript and the final combination: `Walk` of this folder.

## References
Rust `proofs/src/poly/kzg/mod.rs:366-450`, `proofs/src/utils/arithmetic.rs:275-317`;
`Midfall/Proofs/Algebra/Stages/OpeningMsm.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Gen (Plan PointSet)

namespace Batch

/-! ### Lists -/

/-- Two maps with one result, entry by entry. -/
theorem forall₂_of_map {A B C : Type} {f : A → C} {g : B → C} : ∀ {l : List A} {m : List B},
    l.map f = m.map g → List.Forall₂ (fun a b => f a = g b) l m
  | [], [], _ => .nil
  | a :: l, b :: m, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    exact .cons h.1 (forall₂_of_map h.2)

/-- Two relations between the entries of two lists. -/
theorem forall₂_and {A B : Type} {R S : A → B → Prop} : ∀ {l : List A} {m : List B},
    List.Forall₂ R l m → List.Forall₂ S l m → List.Forall₂ (fun a b => R a b ∧ S a b) l m
  | _, _, .nil, .nil => .nil
  | _, _, .cons h h', .cons k k' => .cons ⟨h, k⟩ (forall₂_and h' k')

/-- An entry on the left has its partner. -/
theorem forall₂_partner {A B : Type} {R : A → B → Prop} {l : List A} {m : List B}
    (h : List.Forall₂ R l m) {a : A} (ha : a ∈ l) : ∃ b ∈ m, R a b := by
  induction h with
  | nil => cases ha
  | cons h h' ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hr⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- Partners are entries. -/
theorem forall₂_mem {A B : Type} {R : A → B → Prop} : ∀ {l : List A} {m : List B},
    List.Forall₂ R l m → List.Forall₂ (fun a b => a ∈ l ∧ b ∈ m ∧ R a b) l m
  | _, _, .nil => .nil
  | _, _, .cons h h' => .cons ⟨List.mem_cons_self, List.mem_cons_self, h⟩
      ((forall₂_mem h').imp fun _ _ k =>
        ⟨List.mem_cons_of_mem _ k.1, List.mem_cons_of_mem _ k.2.1, k.2.2⟩)

/-- Reading the entries that partners give. -/
theorem filterMap_forall₂ {A B C : Type} {f : A → Option C} {g : B → C} {l : List A} {m : List B}
    (h : List.Forall₂ (fun a b => f a = some (g b)) l m) : l.filterMap f = m.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.filterMap_cons, h, List.map_cons, ih]

/-- The next step after a success. -/
theorem bind_of_ok {A B : Type} {m : Except Fault A} {k : A → Except Fault B} {a : A}
    (h : m = .ok a) : m >>= k = k a := by
  rw [h]
  rfl

section
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
  {p : Plan} {vk : VerifyingKey (Fr r) G} {rd : Reads (Fr r) G} {q : Quot (Fr r)}
  {lin : Fr r × Fr r} {cm : Array (CD (Fr r) G)} {ps : Array (Array (Fr r))}

/-- **Set number `i` of the run is the point set `S` of the plan.** -/
structure IsSet (p : Plan) (vk : VerifyingKey (Fr r) G) (rd : Reads (Fr r) G) (q : Quot (Fr r))
    (lin : Fr r × Fr r) (cm : Array (CD (Fr r) G)) (ps : Array (Array (Fr r))) (i : ℕ)
    (S : PointSet) : Prop where
  /-- The points. -/
  points : ps.getD i #[] = (S.rots.map (rotPoint vk rd.x)).toArray
  /-- The commitments and evaluations. -/
  coms : (cm.toList.filter (·.setIndex == i)).map (fun cd =>
      (refValue cd.commitment, cd.evals.toList)) =
    S.coms.map fun c => (some (comT p vk rd q lin c), S.rots.map (evalT p rd q c))

/-- The groups of the run and the point sets of the plan are partners. -/
theorem sets_partner (hG : Grouped p vk rd q lin cm ps) :
    List.Forall₂ (IsSet p vk rd q lin cm ps) (sortedSets ps) p.sets :=
  (forall₂_and (forall₂_of_map hG.points) (forall₂_of_map hG.coms)).imp fun _ _ h => ⟨h.1, h.2⟩

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
/-- The order has the number of every slot. -/
theorem mem_sortedSets {i : ℕ} : i ∈ sortedSets ps ↔ i < ps.size :=
  (sortById_perm _ _).mem_iff.trans List.mem_range

/-- Every group is a point set of the plan. -/
theorem set_of_lt (hG : Grouped p vk rd q lin cm ps) {i : ℕ} (hi : i < ps.size) :
    ∃ S ∈ p.sets, IsSet p vk rd q lin cm ps i S :=
  forall₂_partner (sets_partner hG) (mem_sortedSets.mpr hi)

/-- The commitments of a set have the values of the plan. -/
theorem IsSet.values {i : ℕ} {S : PointSet} (h : IsSet p vk rd q lin cm ps i S) :
    (cm.toList.filter (·.setIndex == i)).map (fun cd => refValue cd.commitment) =
      S.coms.map fun c => some (comT p vk rd q lin c) := by
  have := congrArg (List.map Prod.fst) h.coms
  rw [List.map_map, List.map_map] at this
  exact this

/-- The evaluations of a set are those of the plan. -/
theorem IsSet.evals {i : ℕ} {S : PointSet} (h : IsSet p vk rd q lin cm ps i S) :
    (cm.toList.filter (·.setIndex == i)).map (·.evals) =
      S.coms.map fun c => (S.rots.map (evalT p rd q c)).toArray := by
  have := congrArg (List.map fun e : Option G × List (Fr r) => e.2.toArray) h.coms
  rw [List.map_map, List.map_map] at this
  simpa [Function.comp_def] using this

/-- **The batched commitment of a set**: `msm_inner_product` of its commitments with the powers of
    `x1`. -/
theorem batch_com {S : PointSet} {ms : List (MSMKZG (Fr r) G)} (hw : ∀ m ∈ ms, m.Wf)
    (he : ms.map (fun m => some m.eval) = S.coms.map fun c => some (comT p vk rd q lin c)) {n : ℕ}
    (hn : S.coms.length ≤ n) :
    (msmInnerProduct ms.toArray ((List.range n).map (powT (cutT p) rd.x1)).toArray).Wf ∧
    (msmInnerProduct ms.toArray ((List.range n).map (powT (cutT p) rd.x1)).toArray).eval =
      setComT p vk rd q lin S := by
  have he : ms.map MSMKZG.eval = S.coms.map (comT p vk rd q lin) := by
    have := congrArg (List.filterMap id) he
    rw [List.filterMap_map, List.filterMap_map] at this
    simpa [Function.comp_def] using this
  have hl : ms.length = S.coms.length := by simpa using congrArg List.length he
  have hz : List.zip ms.toArray.toList
      ((List.range n).map (powT (cutT p) rd.x1)).toArray.toList =
      ms.zipIdx.map fun a => (a.1, powT (cutT p) rd.x1 a.2) := zip_range _ _ (hl ▸ hn)
  unfold msmInnerProduct
  rw [hz]
  obtain ⟨h1, h2⟩ := innerProduct_eval
    (ms.zipIdx.map fun a => (a.1, powT (cutT p) rd.x1 a.2)) (MSMKZG.init : MSMKZG (Fr r) G)
    ⟨rfl, rfl⟩ (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact hw _ (List.fst_mem_of_mem_zipIdx ha))
  refine ⟨h1, h2.trans ?_⟩
  have hi : (MSMKZG.init : MSMKZG (Fr r) G).eval = 1 := by
    rw [msm_eval_wf ⟨rfl, rfl⟩]; rfl
  rw [hi, one_mul, List.map_map]
  unfold setComT
  have h3 := congrArg (fun l : List G => (l.zipIdx.map fun a =>
    gsmul (powT (cutT p) rd.x1 a.2) a.1)) he
  rw [List.zipIdx_map, List.zipIdx_map, List.map_map, List.map_map] at h3
  exact congrArg List.prod h3

/-! ### The loop over the commitments -/

/-- An empty slot for each set. -/
theorem getD_empty {A : Type} (n i : ℕ) :
    (arrayReplicate n (#[] : Array A)).getD i #[] = #[] := by
  rw [Array.getD_eq_getD_getElem?]
  unfold arrayReplicate
  rw [List.getElem?_toArray, List.getElem?_replicate]
  split <;> rfl

/-- As many slots as sets. -/
theorem size_empty {A : Type} (n : ℕ) : (arrayReplicate n (#[] : Array A)).size = n := by
  simp [arrayReplicate]

/-- **What the loop leaves**: for each set, its commitments in order as linear combinations with
    the values of the plan, and its evaluations. -/
structure Loop (p : Plan) (vk : VerifyingKey (Fr r) G) (rd : Reads (Fr r) G) (q : Quot (Fr r))
    (lin : Fr r × Fr r) (cm : Array (CD (Fr r) G)) (ps : Array (Array (Fr r)))
    (st : Array (Array (MSMKZG (Fr r) G)) × Array (Array (Array (Fr r)))) : Prop where
  /-- The loop succeeds. -/
  run : cm.toList.foldlM addCom (arrayReplicate ps.size #[], arrayReplicate ps.size #[]) = .ok st
  /-- One slot of commitments for each set. -/
  size1 : st.1.size = ps.size
  /-- One slot of evaluations for each set. -/
  size2 : st.2.size = ps.size
  /-- The commitments. -/
  coms : ∀ i < ps.size, ∀ S, IsSet p vk rd q lin cm ps i S → ∃ ms : List (MSMKZG (Fr r) G),
    st.1[i]? = some ms.toArray ∧ (∀ m ∈ ms, m.Wf) ∧
      ms.map (fun m => some m.eval) = S.coms.map fun c => some (comT p vk rd q lin c)
  /-- The evaluations. -/
  evals : ∀ i < ps.size, ∀ S, IsSet p vk rd q lin cm ps i S →
    st.2[i]? = some (S.coms.map fun c => (S.rots.map (evalT p rd q c)).toArray).toArray

/-- **The loop succeeds** on the groups of a run that are the plan's. -/
theorem loop_ok (hG : Grouped p vk rd q lin cm ps) : ∃ st, Loop p vk rd q lin cm ps st := by
  obtain ⟨st, h1, s1, s2, h4⟩ := addCom_fold cm.toList
    (arrayReplicate ps.size (#[] : Array (MSMKZG (Fr r) G)),
      arrayReplicate ps.size (#[] : Array (Array (Fr r)))) (by
      intro cd hcd
      have hi := hG.index cd (Array.mem_toList_iff.mp hcd)
      refine ⟨by rw [size_empty]; exact hi, ?_⟩
      obtain ⟨S, -, hS⟩ := set_of_lt hG hi
      have := List.mem_map_of_mem (f := fun cd : CD (Fr r) G => refValue cd.commitment)
        (List.mem_filter.mpr ⟨hcd, by simp⟩ :
          cd ∈ cm.toList.filter (·.setIndex == cd.setIndex))
      rw [hS.values] at this
      obtain ⟨c, -, e⟩ := List.mem_map.mp this
      exact ⟨_, e.symm⟩) (by rw [size_empty, size_empty])
  rw [size_empty] at s1 s2
  simp only [getD_empty, List.nil_append] at h4
  refine ⟨st, h1, s1, s2, fun i hi S hS => ?_, fun i hi S hS => ?_⟩
  · have hi1 : i < st.1.size := s1 ▸ hi
    obtain ⟨⟨ms, e1, e2, e3⟩, -⟩ := h4 i
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1, Option.getD_some] at e1
    exact ⟨ms, by rw [Array.getElem?_eq_getElem hi1, ← e1], e2, e3.trans hS.values⟩
  · have hi2 : i < st.2.size := s2 ▸ hi
    have e := (h4 i).2
    rw [hS.evals, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi2,
      Option.getD_some] at e
    rw [Array.getElem?_eq_getElem hi2, ← e]

variable {st : Array (Array (MSMKZG (Fr r) G)) × Array (Array (Array (Fr r)))}

/-- The number of powers of `x1` that `buildQ` computes: the size of the largest set. -/
def powerCount (st : Array (Array (MSMKZG (Fr r) G)) × Array (Array (Array (Fr r)))) : ℕ :=
  (st.1.toList.map fun v => v.size).foldl max 0

/-- As many commitments as lists of evaluations in each slot, so the test of `kzg/mod.rs:391`
    passes. -/
theorem Loop.sizes (hG : Grouped p vk rd q lin cm ps) (h : Loop p vk rd q lin cm ps st) :
    st.1.toList.map (fun v => v.size) = st.2.toList.map fun v => v.size := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map, Array.getElem?_toList, Array.getElem?_toList]
  by_cases hi : i < ps.size
  · obtain ⟨S, -, hS⟩ := set_of_lt hG hi
    obtain ⟨ms, e1, -, e3⟩ := h.coms i hi S hS
    have := congrArg List.length e3
    rw [e1, h.evals i hi S hS]
    simpa using this
  · rw [Array.getElem?_eq_none (by rw [h.size1]; omega),
      Array.getElem?_eq_none (by rw [h.size2]; omega)]
    rfl

/-- There is a power of `x1` for each commitment of a set. -/
theorem Loop.count (h : Loop p vk rd q lin cm ps st) {i : ℕ} (hi : i < ps.size) {S : PointSet}
    (hS : IsSet p vk rd q lin cm ps i S) : S.coms.length ≤ powerCount st := by
  obtain ⟨ms, e1, -, e3⟩ := h.coms i hi S hS
  have hl := congrArg List.length e3
  rw [List.length_map, List.length_map] at hl
  refine (le_foldl_max _ 0).2 _ (List.mem_map.mpr ⟨ms.toArray, ?_, by simpa using hl⟩)
  exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? e1)

/-- The batched evaluations of a slot, 0-length when the computation fails. -/
def batchOf (pw : List (Fr r)) (evs : Array (Array (Fr r))) : Array (Fr r) :=
  (evalsInnerProduct evs pw).toOption.getD #[]

/-- The powers of `x1`. -/
def x1Powers (p : Plan) (rd : Reads (Fr r) G)
    (st : Array (Array (MSMKZG (Fr r) G)) × Array (Array (Array (Fr r)))) : List (Fr r) :=
  (List.range (powerCount st)).map (powT (cutT p) rd.x1)

/-- **The batched evaluations of a set**: `evals_inner_product` succeeds with the values of the
    plan. -/
theorem Loop.evals_ok (h : Loop p vk rd q lin cm ps st) {i : ℕ} (hi : i < ps.size) {S : PointSet}
    (hS : IsSet p vk rd q lin cm ps i S) (hne : S.coms ≠ []) : ∃ evs, st.2[i]? = some evs ∧
      evalsInnerProduct evs (x1Powers p rd st) = .ok (setEvalT p rd q S).toArray :=
  ⟨_, h.evals i hi S hS, evalsInnerProduct_sum S.rots (evalT p rd q) _ hne (h.count hi hS)⟩

/-- **The run of `buildQ` after the loop**: the slots in the order of `buildQ`. -/
theorem Loop.buildQ_run {G₂ Gₜ : Type} [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ r]
    [PrimeOrderWith Gₜ r] [Module (ZMod r) (Additive G₂)] [Module (ZMod r) (Additive Gₜ)]
    [AdmissiblePairing G G₂ Gₜ] (hG : Grouped p vk rd q lin cm ps)
    (h : Loop p vk rd q lin cm ps st) {F : Features} (hcut : F.truncatedChallenges = cutT p)
    (hne : ∀ S ∈ p.sets, S.rots ≠ [] ∧ S.coms ≠ []) :
    MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F frFc rd.x1 cm ps = .ok
      (((sortedSets ps).filterMap fun i => (st.1.map fun msms =>
          msmInnerProduct msms (x1Powers p rd st).toArray)[i]?).toArray,
        ((sortedSets ps).filterMap fun i =>
          (st.2.toList.map (batchOf (x1Powers p rd st))).toArray[i]?).toArray,
        ((sortedSets ps).filterMap fun i => ps[i]?).toArray) := by
  have hmap : st.2.toList.mapM (fun evs => evalsInnerProduct evs (x1Powers p rd st)) =
      .ok (st.2.toList.map (batchOf (x1Powers p rd st))) := by
    refine mapM_of_ok fun evs hevs => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hevs
    have hi : i < ps.size := by rw [← h.size2]; simpa using hi
    obtain ⟨S, hSm, hS⟩ := set_of_lt hG hi
    obtain ⟨evs, e1, e2⟩ := h.evals_ok hi hS (hne S hSm).2
    rw [Array.getElem_toList, (Array.getElem?_eq_some_iff.mp e1).2]
    unfold batchOf
    rw [e2]
    rfl
  have hpow := powT_list (cutT p) rd.x1 (powerCount st)
  unfold MultiPrepare.buildQ
  extract_lets step
  have hstep : step = addCom := by
    funext st cd
    obtain ⟨lab, com, si, pi, ev⟩ := cd
    cases com <;> rfl
  rw [hstep]
  refine (bind_of_ok h.run).trans ?_
  dsimp only
  rw [← h.sizes hG, hcut,
    show (st.1.toList.map fun v => v.size).foldl max 0 = powerCount st from rfl, hpow,
    show (List.range (powerCount st)).map (powT (cutT p) rd.x1) = x1Powers p rd st from rfl]
  simp only [ge_iff_le, le_refl, ite_true, hmap]
  rfl

end

end Batch

open Batch in
/-- **`buildQ` gives the plan's points and batched evaluations, and the batched commitments.**

    In words: `buildQ` does not fail on groups that are the plan's. Its second result is
    `setEvalsT`, its third `setPointsT`; its first has one linear combination for each point set of
    the plan, in order, whose three vectors have one length and whose value is `setComT`.

    Hypothesis `hcut`: the feature is the plan's (`cutT`). `hne`: `sets_nonempty`; for an empty set
    Rust panics (`arithmetic.rs:310`). -/
theorem buildQ_ok {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
    [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
    [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    {p : Plan} {vk : VerifyingKey (Fr r) G₁} {rd : Reads (Fr r) G₁}
    {q : Quot (Fr r)} {lin : Fr r × Fr r} {cm : Array (CD (Fr r) G₁)} {ps : Array (Array (Fr r))}
    (hG : Grouped p vk rd q lin cm ps) (F : Features) (hcut : F.truncatedChallenges = cutT p)
    (hne : ∀ S ∈ p.sets, S.rots ≠ [] ∧ S.coms ≠ []) :
    ∃ qc : Array (MSMKZG (Fr r) G₁),
      MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F frFc rd.x1 cm ps =
        .ok (qc, setEvalsT p rd q, setPointsT p vk rd.x) ∧
      (∀ m ∈ qc, m.Wf) ∧ qc.toList.map MSMKZG.eval = p.sets.map (setComT p vk rd q lin) := by
  -- The slots in the order of `buildQ` are partners of the point sets of the plan, so each of the
  -- three results is read off entry by entry.
  obtain ⟨st, h⟩ := loop_ok hG
  have hpart := (forall₂_mem (sets_partner hG)).imp fun i S h =>
    (⟨mem_sortedSets.mp h.1, h.2⟩ : i < ps.size ∧ S ∈ p.sets ∧ IsSet p vk rd q lin cm ps i S)
  have hcom : ∀ i < ps.size, ∀ S, IsSet p vk rd q lin cm ps i S → ∃ m : MSMKZG (Fr r) G₁,
      (st.1.map fun msms => msmInnerProduct msms (x1Powers p rd st).toArray)[i]? = some m ∧
        m.Wf ∧ m.eval = setComT p vk rd q lin S := by
    intro i hi S hS
    obtain ⟨ms, e1, e2, e3⟩ := h.coms i hi S hS
    exact ⟨_, by rw [Array.getElem?_map, e1]; rfl, batch_com e2 e3 (h.count hi hS)⟩
  refine ⟨_, (h.buildQ_run hG hcut hne).trans
    (congrArg Except.ok (Prod.ext rfl (Prod.ext ?_ ?_))), ?_, ?_⟩
  · refine congrArg List.toArray (filterMap_forall₂ (hpart.imp fun i S hi => ?_))
    obtain ⟨evs, e1, e2⟩ := h.evals_ok hi.1 hi.2.2 (hne S hi.2.1).2
    rw [List.getElem?_toArray, List.getElem?_map, Array.getElem?_toList, e1, Option.map_some]
    unfold batchOf
    rw [e2]
    rfl
  · refine congrArg List.toArray (filterMap_forall₂ (hpart.imp fun i S hi => ?_))
    rw [← hi.2.2.points, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi.1]
    rfl
  · intro m hm
    rw [List.mem_toArray] at hm
    obtain ⟨i, hi, e⟩ := List.mem_filterMap.mp hm
    have hi := mem_sortedSets.mp hi
    obtain ⟨S, -, hS⟩ := set_of_lt hG hi
    obtain ⟨m', e', hw, -⟩ := hcom i hi S hS
    rw [e] at e'
    exact Option.some.inj e' ▸ hw
  · rw [List.toList_toArray, List.map_filterMap]
    refine filterMap_forall₂ (hpart.imp fun i S hi => ?_)
    obtain ⟨m, e, -, hm⟩ := hcom i hi.1 S hi.2.2
    rw [e, Option.map_some, hm]

end Midfall.Proofs.Algebra.Stages
