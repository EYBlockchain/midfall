import Midfall.Proofs.Grouping.Result

/-!
# Midfall.Proofs.Grouping.Rename: the same groups at every challenge

## Purpose
The planner groups its queries once, with the points that belong to the challenge 1. The verifier
groups at the challenge `x` of the proof. Both are the same list of names (polynomial, rotation)
with the rotations replaced by points. This file proves that such a replacement does not change the
groups if different rotations go to different points. Layer: all.

## Main definitions
* `order`: the numbers of the sets in the order of `buildQ`. `groupPoints`, `groupKeys`: the points
  and the commitments of a set.
* `rename`: the names with their second half replaced. `Sep`: different ones go to different ones.

## Main statements
* `mem_of_group`, `group_of_mem`: a commitment and a point are in one set exactly when the query is
  there. `group_nonempty`: no set is empty.
* `numbers_eq_iff`: two commitments are in one set exactly when they are opened at the same points.
* `groupPoints_of_key`: the points of a set are those at which each of its commitments is opened.
* `sets_rename`, `order_rename`, `groupKeys_rename`, `groupPoints_rename`: **under `Sep` the sets,
  their order and their commitments stay, and their points are replaced.**
* `IsGrouping.getD`, `.order_eq`, `.keys_eq`: the arrays of the verifier, in these terms.

## Proof strategy
Every one of these is made from `firsts` and from numbers of points, and `firsts_map` and
`idxOf_map` say that both commute with an injective map.

## Assumptions
None.

## Not covered
That the points of a key's rotations are different: `rotPoint_inj` (`Midfall/Proofs/Domain.lean`)
and `Checked.sep` (`Sets.lean`).

## References
Rust `proofs/src/poly/kzg/mod.rs:409-431` (`multi_prepare`, the order of the sets);
`Midfall/Reference/Exec/Kzg/MultiOpen.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Grouping

open Midfall Midfall.Halo2

/-! ### The groups of a list of names -/

section Groups
variable {K F : Type} [DecidableEq K] [BEq F] [LawfulBEq F]

/-- The numbers of the sets in the order of `buildQ`: by size, and by number within a size. -/
def order (L : List (K × F)) : List ℕ :=
  MultiPrepare.sortById (fun i => (((sets L).getD i []).length, i)) (List.range (sets L).length)

/-- The points of the set number `i`. -/
def groupPoints (L : List (K × F)) (i : ℕ) : List F :=
  ((sets L).getD i []).filterMap fun n => (points L)[n]?

/-- The commitments of the set number `i`. -/
def groupKeys (L : List (K × F)) (i : ℕ) : List K :=
  (keys L).filter fun k => (sets L).idxOf (numbers L k) == i

/-- The order has the number of every set. -/
theorem mem_order {L : List (K × F)} {i : ℕ} : i ∈ order L ↔ i < (sets L).length :=
  (sortById_perm _ _).mem_iff.trans List.mem_range

/-- The element at the position of `x` is `x`. -/
theorem getD_idxOf {A : Type} [BEq A] [LawfulBEq A] {l : List A} {x d : A} (h : x ∈ l) :
    l.getD (l.idxOf x) d = x := by
  rw [List.getD_eq_getElem?_getD, getElem?_idxOf h]
  rfl

/-- The set of a commitment, and its number. -/
theorem mem_groupKeys {L : List (K × F)} {i : ℕ} {k : K} (h : k ∈ groupKeys L i) :
    k ∈ keys L ∧ i < (sets L).length ∧ (sets L).getD i [] = numbers L k := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  have h3 : (sets L).idxOf (numbers L k) = i := by simpa using h2
  subst h3
  exact ⟨h1, List.idxOf_lt_length_of_mem (numbers_mem_sets h1), getD_idxOf (numbers_mem_sets h1)⟩

/-- No commitment is twice in a set. -/
theorem groupKeys_nodup (L : List (K × F)) (i : ℕ) : (groupKeys L i).Nodup :=
  (firsts_nodup _).filter _

/-- **A commitment of a set is opened at every point of the set.** -/
theorem mem_of_group {L : List (K × F)} {i : ℕ} {k : K} {x : F} (hk : k ∈ groupKeys L i)
    (hx : x ∈ groupPoints L i) : (k, x) ∈ L := by
  obtain ⟨-, -, h⟩ := mem_groupKeys hk
  unfold groupPoints at hx
  rw [h] at hx
  obtain ⟨n, hn, e⟩ := List.mem_filterMap.mp hx
  obtain ⟨a, ha, e'⟩ := List.mem_map.mp (mem_numbers.mp hn)
  obtain ⟨ha, hk⟩ := List.mem_filter.mp ha
  rw [← e', getElem?_idxOf (mem_points ha)] at e
  rw [← of_decide_eq_true hk, ← Option.some.inj e]
  exact ha

/-- Every query is in a set. -/
theorem group_of_mem {L : List (K × F)} {e : K × F} (he : e ∈ L) :
    ∃ i ∈ order L, e.1 ∈ groupKeys L i ∧ e.2 ∈ groupPoints L i := by
  have hk : e.1 ∈ keys L := mem_firsts.mpr (List.mem_map_of_mem he)
  refine ⟨(sets L).idxOf (numbers L e.1),
    mem_order.mpr (List.idxOf_lt_length_of_mem (numbers_mem_sets hk)),
    List.mem_filter.mpr ⟨hk, by simp⟩, ?_⟩
  unfold groupPoints
  rw [getD_idxOf (numbers_mem_sets hk)]
  exact List.mem_filterMap.mpr ⟨_, mem_numbers.mpr (idxOf_mem_rowOf.mpr he),
    getElem?_idxOf (mem_points he)⟩

/-- **No set is empty**: it was made for a commitment that is opened somewhere. -/
theorem group_nonempty {L : List (K × F)} {i : ℕ} (hi : i ∈ order L) :
    ∃ e ∈ L, e.1 ∈ groupKeys L i ∧ e.2 ∈ groupPoints L i := by
  have hi := mem_order.mp hi
  obtain ⟨k, hk, e⟩ := List.mem_map.mp (mem_firsts.mp (List.getElem_mem hi))
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (mem_firsts.mp hk)
  have h : (sets L).idxOf (numbers L a.1) = i := by
    rw [e]
    exact (firsts_nodup _).idxOf_getElem i hi
  refine ⟨a, ha, List.mem_filter.mpr ⟨hk, by simp [h]⟩, ?_⟩
  unfold groupPoints
  rw [← h, getD_idxOf (numbers_mem_sets hk)]
  exact List.mem_filterMap.mpr ⟨_, mem_numbers.mpr (idxOf_mem_rowOf.mpr ha),
    getElem?_idxOf (mem_points ha)⟩

/-- The numbers of a commitment are different, if no name is there twice. -/
theorem numbers_nodup {L : List (K × F)} (hn : L.Nodup) (k : K) : (numbers L k).Nodup := by
  refine (natSort_perm _).nodup_iff.mpr ?_
  unfold rowOf
  refine List.Nodup.map_on (fun a ha b hb e => ?_) (hn.filter _)
  obtain ⟨ha, hka⟩ := List.mem_filter.mp ha
  obtain ⟨hb, hkb⟩ := List.mem_filter.mp hb
  exact Prod.ext ((of_decide_eq_true hka).trans (of_decide_eq_true hkb).symm)
    ((List.idxOf_inj (mem_points ha)).mp e)

/-- Two commitments have the same numbers exactly when they are opened at the same points. -/
theorem numbers_eq_iff {L : List (K × F)} (hn : L.Nodup) {k l : K} :
    numbers L k = numbers L l ↔ ∀ x, (k, x) ∈ L ↔ (l, x) ∈ L := by
  constructor
  · intro h x
    rw [← idxOf_mem_rowOf, ← idxOf_mem_rowOf, ← mem_numbers, ← mem_numbers, h]
  · intro h
    have key : ∀ k l, (∀ x, (k, x) ∈ L → (l, x) ∈ L) → rowOf L k ⊆ rowOf L l := by
      intro k l h n hn
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
      obtain ⟨ha, hk⟩ := List.mem_filter.mp ha
      have hk : a.1 = k := of_decide_eq_true hk
      exact idxOf_mem_rowOf.mpr (h a.2 (hk ▸ ha))
    exact natSort_congr ((List.perm_ext_iff_of_nodup
      ((natSort_perm _).nodup_iff.mp (numbers_nodup hn k))
      ((natSort_perm _).nodup_iff.mp (numbers_nodup hn l))).mpr fun n =>
        ⟨fun h1 => key k l (fun x => (h x).mp) h1, fun h1 => key l k (fun x => (h x).mpr) h1⟩)

/-- Every number of a set is the number of a point. -/
theorem lt_points {L : List (K × F)} {k : K} {n : ℕ} (h : n ∈ numbers L k) :
    n < (points L).length := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (mem_numbers.mp h)
  exact List.idxOf_lt_length_of_mem (mem_points (List.mem_filter.mp ha).1)

/-- Reading positions that exist loses none. -/
theorem filterMap_getElem? {A : Type} (l : List A) (d : A) : ∀ {s : List ℕ},
    (∀ n ∈ s, n < l.length) → s.filterMap (fun n => l[n]?) = s.map fun n => l.getD n d
  | [], _ => rfl
  | n :: s, h => by
    have hn := h n (by simp)
    rw [List.filterMap_cons, List.getElem?_eq_getElem hn, List.map_cons,
      filterMap_getElem? l d fun m hm => h m (by simp [hm])]
    simp [List.getD_eq_getElem?_getD, hn]

/-- **The points of the set of a commitment are those at which it is opened**, each once. -/
theorem groupPoints_of_key {L : List (K × F)} (hn : L.Nodup) {i : ℕ} {k : K}
    (hk : k ∈ groupKeys L i) :
    (groupPoints L i).Nodup ∧ ∀ x, x ∈ groupPoints L i ↔ (k, x) ∈ L := by
  obtain ⟨h0, -, h2⟩ := mem_groupKeys hk
  refine ⟨?_, fun x => ⟨mem_of_group hk, fun h => ?_⟩⟩
  · obtain ⟨e, he, -⟩ := of_mem_keys h0
    unfold groupPoints
    rw [h2, filterMap_getElem? _ e.2 fun m hm => lt_points hm]
    refine (numbers_nodup hn _).map_on fun a ha b hb e => ?_
    have ha := lt_points ha
    have hb := lt_points hb
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
      List.getElem?_eq_getElem hb, Option.getD_some] at e
    exact (firsts_nodup _).getElem_inj_iff.mp e
  · unfold groupPoints
    rw [h2]
    exact List.mem_filterMap.mpr ⟨_, mem_numbers.mpr (idxOf_mem_rowOf.mpr h),
      getElem?_idxOf (mem_points h)⟩

/-- The set number `i` has numbers of points. -/
theorem getD_sets_lt {L : List (K × F)} {i n : ℕ} (h : n ∈ (sets L).getD i []) :
    n < (points L).length := by
  by_cases hi : i < (sets L).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
    obtain ⟨k, -, e⟩ := List.mem_map.mp (mem_firsts.mp (List.getElem_mem hi))
    rw [← e] at h
    exact lt_points h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
    cases h

/-- As many points as numbers. -/
theorem groupPoints_length (L : List (K × F)) (i : ℕ) :
    (groupPoints L i).length = ((sets L).getD i []).length := by
  unfold groupPoints
  cases h : points L with
  | nil =>
    have : (sets L).getD i [] = [] := List.eq_nil_iff_forall_not_mem.mpr fun n hn => by
      have := getD_sets_lt hn
      rw [h] at this
      exact absurd this (by simp)
    rw [this]
    rfl
  | cons x l => rw [← h, filterMap_getElem? _ x fun n hn => getD_sets_lt hn, List.length_map]

end Groups

/-! ### Other names for the points -/

section Rename
variable {K E F : Type} [DecidableEq K] [BEq E] [LawfulBEq E] [BEq F] [LawfulBEq F]

/-- The names with the points renamed by `f`. -/
def rename (f : E → F) (Q : List (K × E)) : List (K × F) := Q.map fun e => (e.1, f e.2)

variable {f : E → F} {Q : List (K × E)}

omit [DecidableEq K] [BEq E] [LawfulBEq E] [BEq F] [LawfulBEq F] in
/-- Renaming twice. -/
theorem rename_rename {D : Type} {g : F → D} :
    rename g (rename f Q) = rename (fun x => g (f x)) Q := by
  unfold rename
  rw [List.map_map]
  rfl

/-- `f` gives different points of the queries `Q` different names. -/
def Sep (f : E → F) (Q : List (K × E)) : Prop := ∀ a ∈ Q, ∀ b ∈ Q, f a.2 = f b.2 → a.2 = b.2

omit [BEq E] [LawfulBEq E] [BEq F] [LawfulBEq F] in
/-- The commitments stay. -/
theorem keys_rename : keys (rename f Q) = keys Q := by
  unfold keys rename
  rw [List.map_map]
  rfl

omit [DecidableEq K] in
/-- The points are replaced. -/
theorem points_rename (h : Sep f Q) : points (rename f Q) = (points Q).map f := by
  unfold points rename
  rw [List.map_map]
  have := firsts_map (f := f) (l := Q.map (·.2)) (by
    intro x hx y hy e
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact h a ha b hb e)
  rw [List.map_map] at this
  exact this

/-- The numbers of the points of a commitment stay. -/
theorem rowOf_rename (h : Sep f Q) (k : K) : rowOf (rename f Q) k = rowOf Q k := by
  unfold rowOf
  rw [points_rename h]
  unfold rename
  rw [List.filter_map, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  have ha := (List.mem_filter.mp ha).1
  refine idxOf_map (mem_points ha) fun x hx y hy e => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (mem_firsts.mp hx)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (mem_firsts.mp hy)
  exact h a ha b hb e

/-- The same for the ascending numbers. -/
theorem numbers_rename (h : Sep f Q) (k : K) : numbers (rename f Q) k = numbers Q k := by
  unfold numbers
  rw [rowOf_rename h]

/-- **The sets stay.** -/
theorem sets_rename (h : Sep f Q) : sets (rename f Q) = sets Q := by
  unfold sets
  rw [keys_rename, funext (numbers_rename h)]

/-- The order of the sets stays. -/
theorem order_rename (h : Sep f Q) : order (rename f Q) = order Q := by
  unfold order
  rw [sets_rename h]

/-- The commitments of a set stay. -/
theorem groupKeys_rename (h : Sep f Q) (i : ℕ) : groupKeys (rename f Q) i = groupKeys Q i := by
  unfold groupKeys
  rw [sets_rename h, keys_rename, funext (numbers_rename h)]

/-- The points of a set are replaced. -/
theorem groupPoints_rename (h : Sep f Q) (i : ℕ) :
    groupPoints (rename f Q) i = (groupPoints Q i).map f := by
  unfold groupPoints
  rw [sets_rename h, points_rename h, List.map_filterMap]
  simp only [List.getElem?_map]

omit [DecidableEq K] [BEq E] [LawfulBEq E] [BEq F] [LawfulBEq F] in
/-- Different names stay different. -/
theorem rename_nodup (h : Sep f Q) (hn : Q.Nodup) : (rename f Q).Nodup :=
  hn.map_on fun a ha b hb e => Prod.ext (Prod.mk.inj e).1 (h a ha b hb (Prod.mk.inj e).2)

end Rename

/-! ### The groups of a result -/

section Result
variable {K F C : Type} [DecidableEq K] [BEq F] [LawfulBEq F] {key : CommitmentReference F C → K}
  {qs : List (VerifierQuery F C)} {cm : Array (CD F C)} {ps : Array (Array F)}

/-- The points of a set of the result. -/
theorem IsGrouping.getD (h : IsGrouping key qs cm ps) (i : ℕ) :
    ps.getD i #[] = (groupPoints (names key qs) i).toArray := by
  rw [h.points]
  unfold groupPoints
  by_cases hi : i < (sets (names key qs)).length
  · simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, hi]
  · simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, hi]

/-- The number of sets of the result. -/
theorem IsGrouping.size_eq (h : IsGrouping key qs cm ps) :
    ps.size = (sets (names key qs)).length := by
  rw [h.points]
  simp

/-- The order in which `buildQ` takes the sets of the result. -/
theorem IsGrouping.order_eq (h : IsGrouping key qs cm ps) :
    MultiPrepare.sortById (fun i => ((ps.getD i #[]).size, i)) (List.range ps.size) =
      order (names key qs) := by
  unfold order
  rw [h.size_eq]
  refine congrArg (fun k => MultiPrepare.sortById k _) (funext fun i => ?_)
  rw [h.getD, List.size_toArray, groupPoints_length]

/-- The commitments of a set of the result. -/
theorem IsGrouping.keys_eq (h : IsGrouping key qs cm ps) (i : ℕ) :
    (cm.toList.filter (·.setIndex == i)).map (fun cd => key cd.commitment) =
      groupKeys (names key qs) i := by
  unfold groupKeys
  rw [← h.keys, List.filter_map]
  refine congrArg _ (List.filter_congr fun cd hcd => ?_)
  rw [h.index cd hcd]
  rfl

end Result

end Midfall.Proofs.Grouping
