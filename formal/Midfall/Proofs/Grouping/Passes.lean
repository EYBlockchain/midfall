import Midfall.Proofs.Grouping.Pass1

/-!
# Midfall.Proofs.Grouping.Passes: the second and third pass of the grouping

## Purpose
The second pass of `construct_intermediate_sets` sorts the numbers of the points of each commitment
and numbers the different sets. The third walks over the queries again and writes, into the entry of
each commitment, the number of its set and the evaluations, each at the position of its point. This
file says what the two return as functions of the names. Layer: all.

## Main definitions
* `numbers`: the ascending numbers of the points of a commitment. `sets`: the different ones.
* `fill`: what one query changes in the entry of its commitment.

## Main statements
* `pass2_spec`: the second pass gives each commitment its `numbers`, and numbers `sets`.
* `pass3_spec`: the third pass is `fill` for all queries, on each entry by itself, and does not
  fail.
* `fill_spec`: after all queries, an entry has the number of its set and each evaluation at the
  position of its point.

## Proof strategy
Induction on the entries for the second pass, on the queries for the third and for `fill_spec`. No
position is written twice, because the names are different.

## Assumptions
Those of `Pass1`: the comparison agrees with the names.

## Not covered
The three passes together: `Result` of this folder.

## References
Rust `proofs/src/poly/kzg/utils.rs:37-133` (`construct_intermediate_sets`);
lines 72-133 for these passes; `Midfall/Reference/Exec/Kzg/Utils.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Grouping

open Midfall Midfall.Halo2

/-! ### The second pass -/

section Sets
variable {K F : Type} [DecidableEq K] [BEq F] [LawfulBEq F]

/-- The numbers of the points of `k`, ascending. -/
def numbers (L : List (K × F)) (k : K) : List ℕ := natSort (rowOf L k)

/-- The different sets of numbers. -/
def sets (L : List (K × F)) : List (List ℕ) := firsts ((keys L).map (numbers L))

/-- Sorting does not change which numbers there are. -/
theorem mem_numbers {L : List (K × F)} {k : K} {n : ℕ} : n ∈ numbers L k ↔ n ∈ rowOf L k :=
  (natSort_perm _).mem_iff

/-- The numbers of a commitment are one of the sets. -/
theorem numbers_mem_sets {L : List (K × F)} {k : K} (h : k ∈ keys L) : numbers L k ∈ sets L :=
  mem_firsts.mpr (List.mem_map_of_mem h)

end Sets

/-- The search for a set in the numbered list of sets. -/
theorem findIdx?_zipIdx (l : List (List ℕ)) (s : List ℕ) :
    l.zipIdx.findIdx? (fun e => e.1 == s) = l.findIdx? (fun e => e == s) := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 l, List.findIdx?_map]
  rfl

/-- The entry of a set in the numbered list of sets. -/
theorem find?_zipIdx {l : List (List ℕ)} {s : List ℕ} (h : s ∈ l) :
    l.zipIdx.find? (fun e => e.1 == s) = some (s, l.idxOf s) := by
  have : ∀ (l : List (List ℕ)) (n : ℕ), s ∈ l →
      (l.zipIdx n).find? (fun e => e.1 == s) = some (s, n + l.idxOf s) := by
    intro l
    induction l with
    | nil => intro n h; cases h
    | cons a l ih =>
      intro n h
      rw [List.zipIdx_cons, List.find?_cons, List.idxOf_cons]
      by_cases e : a = s
      · simp [e]
      · have e' : ¬ s = a := fun h => e h.symm
        have hl : s ∈ l := by simpa [e'] using h
        simp only [beq_false_of_ne e]
        rw [ih (n + 1) hl]
        exact congrArg (fun m => some (s, m)) (by simp; omega)
  simpa using this l 0 h

section Pass2
variable {F C : Type}

/-- **The second pass**: the ascending numbers of each commitment, and the different ones among
    them, numbered in the order of their first occurrence. -/
theorem pass2_spec : ∀ (cms : List (CD F C)) (l : List (List ℕ))
    (csm : List (CommitmentReference F C × List ℕ)),
    constructIntermediateSets.pass2 cms l.zipIdx csm =
      (csm.reverse ++ cms.map (fun cd => (cd.commitment, natSort cd.pointIndices.toList)),
        ((cms.map fun cd => natSort cd.pointIndices.toList).foldl addNew l).zipIdx)
  | [], l, csm => by simp [constructIntermediateSets.pass2]
  | cd :: cms, l, csm => by
    have key : (match l.findIdx? (fun e => e == natSort cd.pointIndices.toList) with
        | some _ => l.zipIdx
        | none => l.zipIdx ++ [(natSort cd.pointIndices.toList,
            match l.findIdx? (fun e => e == natSort cd.pointIndices.toList) with
            | some i => i | none => l.zipIdx.length)]) =
        (addNew l (natSort cd.pointIndices.toList)).zipIdx := by
      rw [findIdx?_eq]
      unfold addNew
      by_cases h : natSort cd.pointIndices.toList ∈ l
      · simp only [h, ite_true]
      · simp only [h, ite_false, List.zipIdx_append, List.length_zipIdx]
        simp
    simp only [constructIntermediateSets.pass2, findIdx?_zipIdx]
    rw [List.map_cons, List.map_cons, List.foldl_cons]
    have ih := pass2_spec cms (addNew l (natSort cd.pointIndices.toList))
      ((cd.commitment, natSort cd.pointIndices.toList) :: csm)
    rw [← key] at ih
    refine Eq.trans ?_ (ih.trans ?_)
    · rfl
    · simp

end Pass2

/-! ### The third pass -/

section Pass3
variable {K F C : Type} [DecidableEq K] [BEq F] [LawfulBEq F]
  {eqC : CommitmentReference F C → CommitmentReference F C → Bool}
  {key : CommitmentReference F C → K}

/-- What one query changes in the entry of its commitment: the number of the set, and the
    evaluation at the position of the point in the set. `L` are the names of all queries. -/
def fill (key : CommitmentReference F C → K) (L : List (K × F)) (cd : CD F C)
    (q : VerifierQuery F C) : CD F C :=
  if key cd.commitment = key q.commitment then
    { cd with
      setIndex := (sets L).idxOf (numbers L (key q.commitment))
      evals := arraySetD cd.evals
        ((numbers L (key q.commitment)).idxOf ((points L).idxOf q.point)) q.eval }
  else cd

/-- The queries do not change which commitment an entry is for. -/
theorem fill_commitment (L : List (K × F)) (qs : List (VerifierQuery F C)) (cd : CD F C) :
    (qs.foldl (fill key L) cd).commitment = cd.commitment := by
  induction qs generalizing cd with
  | nil => rfl
  | cons q qs ih =>
    rw [List.foldl_cons, ih]
    unfold fill
    split <;> rfl

/-- Writing a position does not change the size. -/
theorem size_arraySetD {A : Type} (a : Array A) (i : ℕ) (v : A) :
    (arraySetD a i v).size = a.size := by
  unfold arraySetD
  split <;> simp

/-- Reading a position after writing one. -/
theorem getElem?_arraySetD {A : Type} (a : Array A) (i j : ℕ) (v : A) :
    (arraySetD a i v)[j]? = if i = j ∧ i < a.size then some v else a[j]? := by
  unfold arraySetD
  split
  · rename_i h
    rw [Array.getElem?_set]
    simp [h]
  · rename_i h
    simp [h]

/-- **What the queries of a commitment leave in its entry**: the number of its set, and each
    evaluation at the position of its point. -/
theorem fill_spec {L : List (K × F)} (cd : CD F C)
    (hsz : cd.evals.size = (numbers L (key cd.commitment)).length)
    (qs : List (VerifierQuery F C)) (hL : ∀ e ∈ names key qs, e ∈ L) (hn : (names key qs).Nodup) :
    (qs.foldl (fill key L) cd).evals.size = (numbers L (key cd.commitment)).length ∧
    ((∃ q ∈ qs, key q.commitment = key cd.commitment) → (qs.foldl (fill key L) cd).setIndex =
      (sets L).idxOf (numbers L (key cd.commitment))) ∧
    ∀ q ∈ qs, key q.commitment = key cd.commitment → (qs.foldl (fill key L) cd).evals[
      (numbers L (key q.commitment)).idxOf ((points L).idxOf q.point)]? = some q.eval := by
  induction qs using List.reverseRecOn with
  | nil => exact ⟨hsz, by simp, by simp⟩
  | append_singleton qs q ih =>
    have e : names key (qs ++ [q]) = names key qs ++ [(key q.commitment, q.point)] := by
      simp [names]
    rw [e] at hn hL
    obtain ⟨h1, h2, h3⟩ := ih (fun a ha => hL a (by simp [ha])) (List.nodup_append.mp hn).1
    have hc := fill_commitment (key := key) L qs cd
    have hq : (key q.commitment, q.point) ∈ L := hL _ (by simp)
    have hqn : (points L).idxOf q.point ∈ numbers L (key q.commitment) :=
      mem_numbers.mpr (idxOf_mem_rowOf.mpr hq)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize qs.foldl (fill key L) cd = cd' at h1 h2 h3 hc ⊢
    unfold fill
    rw [hc]
    by_cases hk : key cd.commitment = key q.commitment
    · simp only [hk, ite_true]
      rw [hk] at h1 h2 h3
      refine ⟨by rw [size_arraySetD, h1], fun _ => trivial, fun q' hq' hk' => ?_⟩
      rw [getElem?_arraySetD]
      rcases List.mem_append.mp hq' with hq' | hq'
      · have hmem : (key q'.commitment, q'.point) ∈ names key qs :=
          List.mem_map_of_mem (f := fun q => (key q.commitment, q.point)) hq'
        have hne : ¬ (numbers L (key q.commitment)).idxOf ((points L).idxOf q.point) =
            (numbers L (key q'.commitment)).idxOf ((points L).idxOf q'.point) := by
          intro he
          rw [hk'] at he
          have h4 := (List.idxOf_inj hqn).mp he
          have h5 := (List.idxOf_inj (mem_points hq)).mp h4
          exact (List.nodup_append.mp hn).2.2 _ hmem _ (List.mem_singleton_self _)
            (Prod.ext hk' h5.symm)
        simp only [hne, false_and, ite_false]
        exact h3 q' hq' hk'
      · rw [List.mem_singleton] at hq'
        subst hq'
        rw [ite_eq_left ⟨rfl, by rw [h1]; exact List.idxOf_lt_length_of_mem hqn⟩]
    · simp only [hk, ite_false]
      refine ⟨h1, fun ⟨q', hq', hk'⟩ => h2 ?_, fun q' hq' hk' => ?_⟩
      · rcases List.mem_append.mp hq' with hq' | hq'
        · exact ⟨q', hq', hk'⟩
        · rw [List.mem_singleton] at hq'
          exact absurd (hq' ▸ hk'.symm) hk
      · rcases List.mem_append.mp hq' with hq' | hq'
        · exact h3 q' hq' hk'
        · rw [List.mem_singleton] at hq'
          exact absurd (hq' ▸ hk'.symm) hk

/-- **The third pass does not fail**, and each query changes the entry of its commitment. `S` is a
    set of commitments that contains all that occur. -/
theorem pass3_spec {L : List (K × F)} {S : CommitmentReference F C → Prop}
    (hS : ∀ a b, S a → S b → eqC a b = decide (key a = key b))
    {csm : List (CommitmentReference F C × List ℕ)}
    (hcsm : csm.map (fun e => (key e.1, e.2)) = (keys L).map fun k => (k, numbers L k))
    (hcs : ∀ e ∈ csm, S e.1) : ∀ (qs : List (VerifierQuery F C)) (cms : List (CD F C)),
    (∀ e ∈ names key qs, e ∈ L) → (∀ q ∈ qs, S q.commitment) → (∀ cd ∈ cms, S cd.commitment) →
    constructIntermediateSets.pass3 eqC qs (points L) (sets L).zipIdx csm cms =
      .ok (cms.map fun cd => qs.foldl (fill key L) cd)
  | [], cms, _, _, _ => by simp [constructIntermediateSets.pass3]
  | q :: qs, cms, hL, hq, hc => by
    have hmem : (key q.commitment, q.point) ∈ L := hL _ (by simp [names])
    have hk : key q.commitment ∈ keys L := mem_firsts.mpr (List.mem_map_of_mem hmem)
    have hqn : (points L).idxOf q.point ∈ numbers L (key q.commitment) :=
      mem_numbers.mpr (idxOf_mem_rowOf.mpr hmem)
    have hqS := hq q (by simp)
    -- the entry of the commitment in the table of the sets
    obtain ⟨c, hf⟩ : ∃ c, csm.find? (fun e => eqC e.1 q.commitment) =
        some (c, numbers L (key q.commitment)) := by
      have h1 : csm.find? (fun e => eqC e.1 q.commitment) =
          csm.find? fun e => decide (key e.1 = key q.commitment) :=
        find?_congr fun e he => hS _ _ (hcs e he) hqS
      have h2 := congrArg (List.find? fun e => decide (e.1 = key q.commitment)) hcsm
      rw [List.find?_map, List.find?_map] at h2
      have h3 : (keys L).find? ((fun e : K × List ℕ => decide (e.1 = key q.commitment)) ∘
          fun k => (k, numbers L k)) = some (key q.commitment) := by
        cases h4 : (keys L).find? ((fun e : K × List ℕ => decide (e.1 = key q.commitment)) ∘
          fun k => (k, numbers L k)) with
        | none => exact absurd (List.find?_eq_none.mp h4 _ hk) (by simp)
        | some k => exact congrArg some (by simpa using List.find?_some h4)
      rw [h3] at h2
      rw [h1]
      cases h5 : csm.find? fun e => decide (key e.1 = key q.commitment) with
      | none =>
        rw [show (fun e : K × List ℕ => decide (e.1 = key q.commitment)) ∘
          (fun e : CommitmentReference F C × List ℕ => (key e.1, e.2)) =
          fun e => decide (key e.1 = key q.commitment) from rfl, h5] at h2
        cases h2
      | some e =>
        rw [show (fun e : K × List ℕ => decide (e.1 = key q.commitment)) ∘
          (fun e : CommitmentReference F C × List ℕ => (key e.1, e.2)) =
          fun e => decide (key e.1 = key q.commitment) from rfl, h5] at h2
        have := (Prod.mk.inj (Option.some.inj h2)).2
        exact ⟨e.1, congrArg some (Prod.ext rfl this)⟩
    have hne : (numbers L (key q.commitment)).isEmpty = false := by
      cases hh : numbers L (key q.commitment) with
      | nil => rw [hh] at hqn; cases hqn
      | cons a l => rfl
    rw [constructIntermediateSets.pass3, findIdx?_eq, ite_eq_left (mem_points hmem)]
    simp only [hf, hne, Bool.false_eq_true, ite_false, find?_zipIdx (numbers_mem_sets hk),
      findIdx?_eq, hqn, ite_true]
    have hstep : (cms.map fun cd => if eqC cd.commitment q.commitment = true then
        { cd with
          setIndex := (sets L).idxOf (numbers L (key q.commitment))
          evals := arraySetD cd.evals
            ((numbers L (key q.commitment)).idxOf ((points L).idxOf q.point)) q.eval }
        else cd) = cms.map fun cd => fill key L cd q := by
      refine List.map_congr_left fun cd hcd => ?_
      unfold fill
      rw [hS _ _ (hc cd hcd) hqS]
      simp only [decide_eq_true_eq]
    rw [hstep, pass3_spec hS hcsm hcs qs _ (fun e he => hL e (by
        have he : e ∈ names key qs := he
        simp only [names, List.map_cons, List.mem_cons]
        exact .inr he)) (fun q' h => hq q' (by simp [h])) (by
          intro cd hcd
          obtain ⟨cd', h', rfl⟩ := List.mem_map.mp hcd
          have := fill_commitment (key := key) L [q] cd'
          rw [List.foldl_cons, List.foldl_nil] at this
          rw [this]
          exact hc cd' h'), List.map_map]
    rfl

end Pass3

end Midfall.Proofs.Grouping
