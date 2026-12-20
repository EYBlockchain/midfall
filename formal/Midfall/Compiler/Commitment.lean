import Midfall.Compiler.Labels

/-! Compute the exact native linearization query, including allocation
labels, commitment order, the vanishing factor in the first limb and
the sign of the expected opening. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Fold

open Midfall Midfall.Halo2 Midfall.Generator

variable {F : Type} [Field F] {G : Type} [Group G]

abbrev Components (G F : Type) :=
  List G × List F × List CommitmentLabel × F

def fixedAt (a : Array G) (i : Nat) : G := a[i]?.getD 1

def addSelector (a : Array G) (st : Components G F) (e : Row F) :
    Except Fault (Components G F) := do
  match e with
  | (some i, x) =>
    match a[i]? with
    | none => .error (Fault.panic "proofs/src/plonk/linearization/verifier.rs:84")
    | some P =>
      .ok (st.1 ++ [P], st.2.1 ++ [x], st.2.2.1 ++ [.fixed i], st.2.2.2)
  | (none, x) => .ok (st.1, st.2.1, st.2.2.1, st.2.2.2 - x)

def coeffs (xs : List (Row F)) (ks : List Nat) :=
  ks.map fun k => bucket (some k) xs

theorem coeffs_cons (e : Row F) (xs : List (Row F)) (hn : e.1 ∉ xs.map Prod.fst) :
    coeffs (e :: xs) (columns xs) = coeffs xs (columns xs) := by
  apply List.map_congr_left
  intro k hk
  exact bucket_cons_other _ _ _ (by intro hx; rw [hx] at hn; exact hn (column_mem.mp hk))

theorem emit_selectors (a : Array G) (xs : List (Row F))
    (hn : (xs.map Prod.fst).Nodup) (hr : ∀ i ∈ columns xs, i < a.size)
    (pts : List G) (sc : List F) (labs : List CommitmentLabel) (x : F) :
    xs.foldlM (addSelector a) (pts, sc, labs, x) =
      .ok (pts ++ (columns xs).map (fixedAt a), sc ++ coeffs xs (columns xs),
        labs ++ (columns xs).map CommitmentLabel.fixed, x - bucket none xs) := by
  induction xs generalizing pts sc labs x with
  | nil => simp [columns, coeffs, bucket, pure, Except.pure]
  | cons e xs ih =>
    obtain ⟨k,v⟩ := e
    have h := hn
    rw [List.map_cons, List.nodup_cons] at hn
    have ht : ∀ i ∈ columns xs, i < a.size := by
      intro i hi
      exact hr i (column_mem.mpr (List.mem_cons_of_mem _ (column_mem.mp hi)))
    rw [List.foldlM_cons]
    cases k with
    | none =>
      have hc : columns ((none,v) :: xs) = columns xs := rfl
      rw [hc, coeffs_cons _ _ hn.1]
      simp only [addSelector, Bind.bind, Except.bind, ih hn.2 ht]
      rw [bucket, term, ite_eq_left rfl, sub_add_eq_sub_sub]
    | some k =>
      have hc : columns ((some k,v) :: xs) = k :: columns xs := rfl
      have hk : k < a.size := hr k (by rw [hc]; simp)
      have ha := Array.getElem?_eq_getElem hk
      have he : coeffs ((some k,v) :: xs) (columns ((some k,v) :: xs)) =
          v :: coeffs xs (columns xs) := by
        rw [hc]
        change bucket (some k) _ :: coeffs _ (columns xs) = _
        rw [bucket_of_mem h List.mem_cons_self, coeffs_cons _ _ hn.1]
      rw [he, hc, bucket_cons_other _ _ _ (by simp)]
      simp only [addSelector, ha, Bind.bind, Except.bind, ih hn.2 ht, List.map_cons,
        List.append_assoc, List.singleton_append, fixedAt, Option.getD_some]

def limbPowers (xn split : F) (n : Nat) : List F :=
  (List.range n).map fun i => (1 - xn) * split ^ i

theorem limb_walk (xn split : F) (n : Nat) :
    (List.range n).foldl (fun st _ => (st.1 ++ [st.2], st.2 * split))
      (([] : List F), 1 - xn) = (limbPowers xn split n, (1 - xn) * split ^ n) := by
  induction n with
  | zero => simp [limbPowers]
  | succ i ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, limbPowers, List.range_succ,
      List.map_append, List.map_singleton, pow_succ, mul_assoc]

def linearQuery (fixed limbs : Array G) (x y xn split : F)
    (es : List (Row F)) (ks : List Nat) : VerifierQuery F G :=
  let xs := (linearizationFold y es).1
  { point := x, commitmentLabel := .custom "linearization_poly"
    commitment := .linear (limbs.toList ++ ks.map (fixedAt fixed)).toArray
      (limbPowers xn split limbs.size ++ coeffs xs ks).toArray
      (List.replicate limbs.size CommitmentLabel.noLabel ++ ks.map CommitmentLabel.fixed).toArray
    eval := -bucket none xs }

omit [Field F] [Group G] in
theorem new_ok (x v : F) (ps : List G) (ss : List F) (ls : List CommitmentLabel)
    (h₁ : ps.length = ss.length) (h₂ : ps.length = ls.length) :
    VerifierQuery.newLinear x (.custom "linearization_poly") ps.toArray ss.toArray ls.toArray v =
      .ok ⟨x, .custom "linearization_poly", .linear ps.toArray ss.toArray ls.toArray, v⟩ := by
  simp [VerifierQuery.newLinear, ← h₁, ← h₂, pure, Except.pure]

theorem query_correct [BEq F] (vk : VerifyingKey F G) (x y xn split : F)
    (limbs : Array G) (es : Array (Row F)) (ks : List Nat)
    (h : labelsOK (es.toList.map Prod.fst) ks vk.fixedCommitments.size) :
    computeLinearizationCommitment es vk x y xn split limbs =
      .ok (linearQuery vk.fixedCommitments limbs x y xn split es.toList (active (es.toList.map Prod.fst) ks)) := by
  obtain ⟨hn, hk, hr, hguard⟩ := h
  rw [← keys_linear es.toList y] at hn hk
  let xs := (linearizationFold y es.toList).1
  have hs : columns xs = active (es.toList.map Prod.fst) ks := hk
  have hsel := emit_selectors vk.fixedCommitments xs hn (by
    rw [hs]
    exact fun i hi => hr i (active_subset _ _ hi))
    limbs.toList (limbPowers xn split limbs.size)
    (List.replicate limbs.size .noLabel) 0
  rw [hs, zero_sub] at hsel
  rw [List.any_map] at hguard
  unfold computeLinearizationCommitment
  simp only [limb_walk]
  split
  · rename_i he
    exact False.elim (Bool.false_ne_true (hguard.symm.trans he))
  change (do
    let (ps,ss,ls,v) ← xs.foldlM (addSelector vk.fixedCommitments)
      (limbs.toList, limbPowers xn split limbs.size, List.replicate limbs.size .noLabel, 0)
    VerifierQuery.newLinear x (.custom "linearization_poly") ps.toArray ss.toArray ls.toArray v)
      = _
  rw [hsel]
  exact new_ok _ _ _ _ _ (by simp [limbPowers, coeffs]) (by simp)

#assert_axioms emit_selectors [propext, Classical.choice, Quot.sound] native []
#assert_axioms limb_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms query_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Fold
