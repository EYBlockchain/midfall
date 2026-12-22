import Midfall.Reference.AccumulatorVerdict
import Midfall.Proofs.Algebra.Stages.Early
import Mathlib.Data.String.Basic

/-!
# Midfall.Proofs.Algebra.Stages.Entry.Names: the order of the accumulator's fixed bases

## Purpose
An accumulator with a point and a scalar on each side may be followed by a tail of scalars, one for
each fixed base of the key: `-G`, the fixed commitments, the permutation commitments. Which scalar
belongs to which base is fixed by an order. The Rust verifier keeps the bases in a `BTreeMap`, so
its order is that of their *names* as text (`selfVkFixedBases`). The generator has no names: it
lists `-G`, then the commitments of each kind by their numbers in the order of the decimal digits as
text (`Plan.textOrder`: 0, 1, 10, 11, 2). This file proves that the two orders are the same, for any
number of commitments; `accT_some` uses it. Layer: algebra (SPEC §10), part 2, group V3 of
docs/STAGES.md.

## Main definitions
* `Entry.Before`: the name of one entry of a table is before the name of another.
* `Entry.named`: the entries of the commitments of one kind, in the order of the numbers as text.

## Main statements
* `Entry.selfVkFixedBases_toList`: **the Reference's table of fixed bases is the plan's list**:
  `-G`, the fixed commitments, the permutation commitments, the last two in text order.
* `Entry.lookup_of_mem`: in a table without repeated names, the look-up of the name of an entry
  gives its base.

## Proof strategy
Both lists have the same entries, and in both every name is strictly before the next ones. A list is
determined by its entries and a strict order, so the two are equal
(`List.Perm.eq_of_pairwise`). For the table this is an invariant of the insertion: inserting a name
that is not there adds one entry and keeps the order. For the plan's list it is the correctness of
the merge sort, and three facts on texts: `-` is before `s`; `self_vk_fixed…` is before
`self_vk_perm…`; and two names of one kind compare as their numbers do, since they start alike.
Different numbers have different digits (`Nat.repr_injective`), so no name is there twice.

## Assumptions
None.

## Not covered
That Lean's order of texts, by code points, is Rust's, by UTF-8 bytes: said in the docstring of
`AccMsm`. The names here are ASCII.

## References
Rust `circuits/src/verifier/mod.rs:89-160`, `proofs/solidity-verifier/src/lowering/artifacts.rs`
143-189; `Midfall/Gen/Plan/Blocks.lean` (`textOrder`, `accBases`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Entry

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Reference
open Midfall.Gen.Plan (textOrder)

/-! ### Texts -/

/-- Texts that start alike compare as their ends do. -/
theorem append_lt_iff (s a b : String) : s ++ a < s ++ b ↔ a < b := by
  have mono : ∀ {a b : String}, a < b → s ++ a < s ++ b := fun h => by
    rw [String.lt_iff, String.toList_append, String.toList_append]
    exact List.append_left_lt (String.lt_iff.mp h)
  refine ⟨fun h => ?_, mono⟩
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact hab
  · exact absurd h (lt_irrefl _)
  · exact absurd (h.trans (mono hab)) (lt_irrefl _)

/-- The names of one kind compare as the digits of their numbers. -/
theorem fixedName_lt (i j : ℕ) : fixedCommitmentName "self_vk" i < fixedCommitmentName "self_vk" j ↔
    toString i < toString j := append_lt_iff _ _ _

/-- The names of one kind compare as the digits of their numbers. -/
theorem permName_lt (i j : ℕ) : permCommitmentName "self_vk" i < permCommitmentName "self_vk" j ↔
    toString i < toString j := append_lt_iff _ _ _

/-- `-G` is before the name of a fixed commitment: `-` is before `s`. -/
theorem minusG_lt_fixed (i : ℕ) : "-G" < fixedCommitmentName "self_vk" i := by
  rw [String.lt_iff, fixedCommitmentName, String.toList_append, String.toList_append]
  exact List.Lex.rel (by decide)

/-- `-G` is before the name of a permutation commitment. -/
theorem minusG_lt_perm (i : ℕ) : "-G" < permCommitmentName "self_vk" i := by
  rw [String.lt_iff, permCommitmentName, String.toList_append, String.toList_append]
  exact List.Lex.rel (by decide)

/-- The name of a fixed commitment is before that of a permutation commitment: `f` is before `p`,
    after a start in common. -/
theorem fixed_lt_perm (i j : ℕ) :
    fixedCommitmentName "self_vk" i < permCommitmentName "self_vk" j := by
  have h : ∀ (a b : String),
      "self_vk_" ++ ("fixed_com_" ++ a) < "self_vk_" ++ ("perm_com_" ++ b) := by
    intro a b
    rw [append_lt_iff, String.lt_iff, String.toList_append, String.toList_append]
    exact List.Lex.rel (by decide)
  have h1 : fixedCommitmentName "self_vk" i = "self_vk_" ++ ("fixed_com_" ++ toString i) := by
    rw [← String.append_assoc]; rfl
  have h2 : permCommitmentName "self_vk" j = "self_vk_" ++ ("perm_com_" ++ toString j) := by
    rw [← String.append_assoc]; rfl
  rw [h1, h2]
  exact h _ _

/-! ### The numbers in text order -/

/-- The text order lists every number below `n` once. -/
theorem textOrder_perm (n : ℕ) : (textOrder n).Perm (List.range n) := List.mergeSort_perm _ _

/-- The text order has `n` numbers. -/
theorem textOrder_length (n : ℕ) : (textOrder n).length = n :=
  (textOrder_perm n).length_eq.trans List.length_range

/-- In the text order the digits of every number are strictly before those of the later ones. -/
theorem textOrder_sorted (n : ℕ) :
    (textOrder n).Pairwise fun a b => toString a < toString b := by
  have h1 : (textOrder n).Pairwise fun a b => decide (toString a ≤ toString b) = true :=
    List.pairwise_mergeSort
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b => by
        rcases le_total (toString a) (toString b) with h | h
        · simp only [decide_eq_true h, Bool.true_or]
        · simp only [decide_eq_true h, Bool.or_true]) _
  have h2 : (textOrder n).Pairwise fun a b => a ≠ b :=
    (textOrder_perm n).nodup_iff.mpr List.nodup_range
  exact (h1.and h2).imp fun h =>
    lt_of_le_of_ne (of_decide_eq_true h.1) fun e => h.2 (Nat.repr_injective e)

/-! ### The table of the Reference -/

section Table
variable {G : Type}

/-- The name of the entry `a` is before the name of the entry `b`. -/
def Before (a b : String × G) : Prop := a.1 < b.1

/-- **The insertion adds one entry**, when the name is not there yet. -/
theorem insert_perm (k : String) (v : G) (l : List (String × G)) (h : ∀ e ∈ l, e.1 ≠ k) :
    (accMapInsert.go k v l).Perm ((k, v) :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons e l ih =>
      obtain ⟨k', v'⟩ := e
      have hk : (k == k') = false := beq_false_of_ne fun e => h _ (List.mem_cons_self ..) e.symm
      rw [accMapInsert.go, hk, ite_eq_right Bool.false_ne_true]
      split_ifs with h2
      · exact List.Perm.refl _
      · exact ((ih fun e he => h e (List.mem_cons_of_mem _ he)).cons _).trans (List.Perm.swap ..)

/-- **The insertion keeps the order**, when the name is not there yet. -/
theorem insert_sorted (k : String) (v : G) (l : List (String × G)) (h : ∀ e ∈ l, e.1 ≠ k)
    (hs : l.Pairwise Before) : (accMapInsert.go k v l).Pairwise Before := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons e l ih =>
      obtain ⟨k', v'⟩ := e
      have hne : k' ≠ k := h _ (List.mem_cons_self ..)
      have hk : (k == k') = false := beq_false_of_ne fun e => hne e.symm
      have h' : ∀ e ∈ l, e.1 ≠ k := fun e he => h e (List.mem_cons_of_mem _ he)
      obtain ⟨hs1, hs2⟩ := List.pairwise_cons.mp hs
      rw [accMapInsert.go, hk, ite_eq_right Bool.false_ne_true]
      split_ifs with h2
      · refine List.pairwise_cons.mpr ⟨fun e he => ?_, hs⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact h2
        · exact lt_trans h2 (hs1 e he)
      · refine List.pairwise_cons.mpr ⟨fun e he => ?_, ih h' hs2⟩
        rcases List.mem_cons.mp ((insert_perm k v l h').mem_iff.mp he) with rfl | he
        · exact lt_of_le_of_ne (not_lt.mp h2) hne
        · exact hs1 e he

/-- **A run of insertions** of different new names adds their entries and keeps the order. -/
theorem fold_insert (name : ℕ → String) (val : ℕ → G) (hinj : ∀ i j, name i = name j → i = j)
    (keys : List ℕ) (hnd : keys.Nodup) (m : Array (String × G)) (hs : m.toList.Pairwise Before)
    (hnew : ∀ i ∈ keys, ∀ e ∈ m.toList, e.1 ≠ name i) :
    (keys.foldl (fun m i => accMapInsert m (name i) (val i)) m).toList.Pairwise Before ∧
      (keys.foldl (fun m i => accMapInsert m (name i) (val i)) m).toList.Perm
        (m.toList ++ keys.map fun i => (name i, val i)) := by
  induction keys generalizing m with
  | nil => exact ⟨hs, by rw [List.map_nil, List.append_nil]; exact List.Perm.refl _⟩
  | cons i keys ih =>
      obtain ⟨hi, hnd⟩ := List.nodup_cons.mp hnd
      have hp := insert_perm (name i) (val i) m.toList (hnew i (List.mem_cons_self ..))
      obtain ⟨h1, h2⟩ := ih hnd (accMapInsert m (name i) (val i))
        (insert_sorted _ _ _ (hnew i (List.mem_cons_self ..)) hs) fun j hj e he => by
          rcases List.mem_cons.mp (hp.mem_iff.mp he) with rfl | he
          · exact fun e => hi (hinj _ _ e ▸ hj)
          · exact hnew j (List.mem_cons_of_mem _ hj) e he
      refine ⟨h1, h2.trans ?_⟩
      rw [List.map_cons]
      exact (hp.append_right _).trans List.perm_middle.symm

/-- **A look-up finds the base of an entry**, in a table without repeated names. -/
theorem lookup_of_mem [Group G] (m : Array (String × G)) (hs : m.toList.Pairwise Before)
    {e : String × G} (he : e ∈ m.toList) : AccMsm.lookupFixedBase m e.1 = e.2 := by
  obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp he
  have hi' : i < m.size := hi
  have h : m.findIdx? (fun b => b.1 == e.1) = some i := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨hi', ?_, fun j hj => ?_⟩
    · rw [← Array.getElem_toList, hei]; exact beq_self_eq_true _
    · have := List.pairwise_iff_getElem.mp hs j i (hj.trans hi) hi hj
      rw [hei] at this
      rw [← Array.getElem_toList]
      simpa using ne_of_lt this
  unfold AccMsm.lookupFixedBase
  rw [h]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some,
    ← Array.getElem_toList, hei]

end Table

/-! ### The two orders are the same -/

section Same

/-- The entries of the commitments of one kind, in the order of their numbers as text. -/
def named {G : Type} (name : ℕ → String) (val : ℕ → G) (n : ℕ) : List (String × G) :=
  (textOrder n).map fun i => (name i, val i)

/-- The entries of one kind are in order. -/
theorem named_sorted {G : Type} (name : ℕ → String) (val : ℕ → G) (n : ℕ)
    (h : ∀ i j, name i < name j ↔ toString i < toString j) :
    (named name val n).Pairwise Before :=
  List.pairwise_map.mpr ((textOrder_sorted n).imp fun hab => (h _ _).mpr hab)

variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- The table's order, and its entries. -/
theorem selfVkFixedBases_sorted (vk : VerifyingKey (Fr r) G₁) :
    (selfVkFixedBases (P := P) vk).toList.Pairwise Before ∧
      (selfVkFixedBases (P := P) vk).toList.Perm
        ([("-G", P.g₁⁻¹)] ++
          (List.range vk.fixedCommitments.size).map (fun i =>
            (fixedCommitmentName "self_vk" i, vk.fixedCommitments.getD i 1)) ++
          (List.range vk.permutation.commitments.size).map fun i =>
            (permCommitmentName "self_vk" i, vk.permutation.commitments.getD i 1)) := by
  have inj : ∀ (name : ℕ → String), (∀ i j, name i < name j ↔ toString i < toString j) →
      ∀ i j, name i = name j → i = j := fun name h i j e => by
    refine Nat.repr_injective (le_antisymm (not_lt.mp fun hlt => ?_) (not_lt.mp fun hlt => ?_))
    · exact absurd ((h j i).mpr hlt) (by rw [e]; exact lt_irrefl _)
    · exact absurd ((h i j).mpr hlt) (by rw [e]; exact lt_irrefl _)
  obtain ⟨s1, p1⟩ := fold_insert (fixedCommitmentName "self_vk")
    (fun i => vk.fixedCommitments.getD i 1) (inj _ fixedName_lt)
    (List.range vk.fixedCommitments.size) List.nodup_range
    (accMapInsert #[] "-G" P.g₁⁻¹) (List.pairwise_singleton _ _) fun i _ e he => by
      rw [List.mem_singleton.mp he]; exact ne_of_lt (minusG_lt_fixed i)
  obtain ⟨s2, p2⟩ := fold_insert (permCommitmentName "self_vk")
    (fun i => vk.permutation.commitments.getD i 1) (inj _ permName_lt)
    (List.range vk.permutation.commitments.size) List.nodup_range _ s1 fun i _ e he => by
      rcases List.mem_append.mp (p1.mem_iff.mp he) with he | he
      · rw [List.mem_singleton.mp he]; exact ne_of_lt (minusG_lt_perm i)
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
        exact ne_of_lt (fixed_lt_perm j i)
  exact ⟨s2, p2.trans (p1.append_right _)⟩

/-- **The Reference's table of fixed bases is the plan's list.**

    In words: the table that the Rust verifier builds, sorted by names, is `-G`, then the fixed
    commitments, then the permutation commitments, each kind in the order of the numbers as text. -/
theorem selfVkFixedBases_toList (vk : VerifyingKey (Fr r) G₁) :
    (selfVkFixedBases (P := P) vk).toList =
      [("-G", P.g₁⁻¹)] ++
        named (fixedCommitmentName "self_vk") (fun i => vk.fixedCommitments.getD i 1)
          vk.fixedCommitments.size ++
        named (permCommitmentName "self_vk") (fun i => vk.permutation.commitments.getD i 1)
          vk.permutation.commitments.size := by
  obtain ⟨hs, hp⟩ := selfVkFixedBases_sorted (P := P) vk
  refine List.Perm.eq_of_pairwise (le := Before)
    (fun a b _ _ hab hba => absurd (lt_trans hab hba) (lt_irrefl _)) hs ?_ (hp.trans ?_)
  · refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨List.pairwise_singleton _ _,
      named_sorted _ _ _ fixedName_lt, fun a ha b hb => ?_⟩, named_sorted _ _ _ permName_lt,
      fun a ha b hb => ?_⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_singleton.mp ha]; exact minusG_lt_fixed i
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with ha | ha
      · rw [List.mem_singleton.mp ha]; exact minusG_lt_perm j
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
        exact fixed_lt_perm i j
  · exact ((((textOrder_perm _).symm.map _).append_left _)).append ((textOrder_perm _).symm.map _)

end Same

end Midfall.Proofs.Algebra.Stages.Entry
