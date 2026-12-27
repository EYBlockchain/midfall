import MidfallSecurity.Piop.Permutation.Count

/-!
# The permutation identities as polynomials (crude skeleton)

What this file is: (P1)-(P4) of R/02 §1.1 as polynomials, in the verifier's order, and Bridge 1
(vanishing on the domain ⟺ the row identities), R/02 §5.6.
What it is for: the predicate layer B (quotient) hands to this layer, and the polynomial form of
soundness. Where it sits: imports `Count.lean`; used by `Bridge.lean`.
Main declarations: `PermPolys`, `lag`, `lActive`, `permIdentities`, `VanishesOnDomain`,
`vanishes_iff_rowIdentities`, `perm_sound_polys`; auxiliary: `eval_lag`, `eval_lActive` (the
Lagrange and active factors on the domain), `vanishes_mul_lag`, `vanishes_mul_lActive`.
How to read it: `n` rows, `b` blinding rows, `u = n - (b + 1)` usable rows, `ℓ` chunk length.
What it does not do: no commitment, no evaluation at `x` (that is `Bridge.lean`).
-/

set_option autoImplicit false

namespace Midfall.Security.Permutation

open Polynomial

variable {F : Type} [Field F]

/-- The polynomials of the argument: permutation columns, sigma polynomials, products. -/
structure PermPolys (F : Type) [Field F] (m : ℕ) where
  /-- The column polynomials, by position in `cs.permutation.columns`. -/
  col : Fin m → F[X]
  /-- The sigma polynomials of the key. -/
  sigma : Fin m → F[X]
  /-- The grand products (only `z a`, `a < K`, is read). -/
  z : ℕ → F[X]

/-- The Lagrange polynomial of row `r` on the domain of `ω`. -/
noncomputable def lag (ω : F) (n r : ℕ) : F[X] :=
  Lagrange.basis (Finset.range n) (fun i => ω ^ i) r

/-- `1 - (l_last + l_blind)`: 1 on the usable rows, 0 on row `u` and the blinding rows. -/
noncomputable def lActive (ω : F) (n u : ℕ) : F[X] :=
  1 - (lag ω n u + ∑ r ∈ Finset.Ico (u + 1) n, lag ω n r)

section Identities
variable {m : ℕ} (ω δ : F) (n b ℓ K : ℕ) (β γ : F) (P : PermPolys F m)

/-- (P1) `l_0 · (1 - z_0)` (`permutation.rs:206-209`). -/
noncomputable def idStart : F[X] := lag ω n 0 * (1 - P.z 0)

/-- (P2) `(z² - z) · l_last` on the last product (`permutation.rs:212-215`). -/
noncomputable def idLast : F[X] :=
  (P.z (K - 1) * P.z (K - 1) - P.z (K - 1)) * lag ω n (n - (b + 1))

/-- (P3) `(z_a - z_{a-1}(ω^{-(b+1)} X)) · l_0` (`permutation.rs:218-229`). -/
noncomputable def idLink (a : ℕ) : F[X] :=
  (P.z a - (P.z (a - 1)).comp (C (ω⁻¹ ^ (b + 1)) * X)) * lag ω n 0

/-- (P4) the product rule of set `a` (`permutation.rs:235-281`). -/
noncomputable def idProduct (a : ℕ) : F[X] :=
  ((P.z a).comp (C ω * X) * ∏ j ∈ chunk ℓ m a, (P.col j + C β * P.sigma j + C γ) -
      P.z a * ∏ j ∈ chunk ℓ m a, (P.col j + C (β * δ ^ (j : ℕ)) * X + C γ)) *
    lActive ω n (n - (b + 1))

/-- The identities in the verifier's order (`Exec/Permutation.lean:422`); none without a product. -/
noncomputable def permIdentities : List F[X] :=
  if K = 0 then [] else
    [idStart ω n P, idLast ω n b K P] ++
      (List.range (K - 1)).map (fun i => idLink ω n b P (i + 1)) ++
      (List.range K).map (idProduct ω δ n b ℓ β γ P)

end Identities

/-- A polynomial vanishes on the rows `ω^r`, `r < n`. -/
def VanishesOnDomain (ω : F) (n : ℕ) (q : F[X]) : Prop := ∀ r < n, q.eval (ω ^ r) = 0

/-- **Lagrange values on the domain** (auxiliary, for `vanishes_iff_rowIdentities`): for rows
    `r, s < n`, `lag ω n r` takes the value `1` at `ω ^ r` and `0` at every other row.
    Hypotheses: `hω`, so that the rows `ω ^ i`, `i < n`, are distinct; `hr`, `hs` the two rows
    are rows of the domain. Does not say: anything off the domain.
    Proof: `Lagrange.eval_basis_self` (the nodes are distinct by `IsPrimitiveRoot.pow_inj`) and
    `Lagrange.eval_basis_of_ne`. -/
theorem eval_lag {ω : F} {n r s : ℕ} (hω : IsPrimitiveRoot ω n) (hr : r < n) (hs : s < n) :
    (lag ω n r).eval (ω ^ s) = if s = r then 1 else 0 := by
  -- The nodes `i ↦ ω ^ i` are injective on `range n`; then one Mathlib lemma per case.
  have hinj : Set.InjOn (fun i => ω ^ i) (Finset.range n : Set ℕ) := fun a ha c hc hac =>
    hω.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hc) hac
  split_ifs with hsr
  · subst hsr
    exact Lagrange.eval_basis_self hinj (Finset.mem_range.2 hr)
  · exact Lagrange.eval_basis_of_ne (Ne.symm hsr) (Finset.mem_range.2 hs)

/-- **The active factor on the domain** (auxiliary, for `vanishes_iff_rowIdentities`):
    `lActive ω n u` is `1` on the rows `s < u` and `0` on the rows `u ≤ s < n`.
    Hypotheses: `hω` as in `eval_lag`; `hu` row `u` is a row of the domain; `hs` so is `s`.
    Proof: every Lagrange polynomial is an indicator (`eval_lag`), the sum over `Ico (u + 1) n`
    is the indicator of that interval (`Finset.sum_ite_eq`), then three cases on `s` and `u`. -/
theorem eval_lActive {ω : F} {n u s : ℕ} (hω : IsPrimitiveRoot ω n) (hu : u < n) (hs : s < n) :
    (lActive ω n u).eval (ω ^ s) = if s < u then 1 else 0 := by
  -- Strategy: as in the docstring.
  simp only [lActive, eval_sub, eval_one, eval_add, eval_finsetSum]
  rw [eval_lag hω hu hs, Finset.sum_congr rfl fun r hr => eval_lag hω (Finset.mem_Ico.1 hr).2 hs,
    Finset.sum_ite_eq]
  rcases lt_trichotomy s u with h | h | h
  · have h1 : s ∉ Finset.Ico (u + 1) n := by
      rw [Finset.mem_Ico]
      omega
    simp [h, h.ne, h1]
  · subst h
    simp
  · have h1 : s ∈ Finset.Ico (u + 1) n := by
      rw [Finset.mem_Ico]
      omega
    simp [h1, h.ne', not_lt.2 h.le]

/-- **A polynomial times a Lagrange polynomial vanishes on the domain iff it vanishes at that
    row** (auxiliary, for `vanishes_iff_rowIdentities`; the form of (P1)-(P3)).
    Proof: `eval_lag`; at the row `r` the factor is `1`, elsewhere `0`. -/
theorem vanishes_mul_lag {ω : F} {n r : ℕ} (hω : IsPrimitiveRoot ω n) (hr : r < n) (q : F[X]) :
    VanishesOnDomain ω n (q * lag ω n r) ↔ q.eval (ω ^ r) = 0 := by
  -- Read the product at row `r` for one direction, at every row for the other.
  constructor
  · intro h
    have h1 := h r hr
    rwa [eval_mul, eval_lag hω hr hr, ite_eq_left rfl, mul_one] at h1
  · intro h s hs
    rw [eval_mul, eval_lag hω hr hs]
    split_ifs with hsr
    · rw [hsr, h, zero_mul]
    · rw [mul_zero]

/-- **A polynomial times the active factor vanishes on the domain iff it vanishes on the rows
    `s < u`** (auxiliary, for `vanishes_iff_rowIdentities`; the form of (P4)).
    Proof: `eval_lActive`. -/
theorem vanishes_mul_lActive {ω : F} {n u : ℕ} (hω : IsPrimitiveRoot ω n) (hu : u < n)
    (q : F[X]) : VanishesOnDomain ω n (q * lActive ω n u) ↔ ∀ s < u, q.eval (ω ^ s) = 0 := by
  -- Read the product on the usable rows for one direction, on every row for the other.
  constructor
  · intro h s hs
    have h1 := h s (hs.trans hu)
    rwa [eval_mul, eval_lActive hω hu (hs.trans hu), ite_eq_left hs, mul_one] at h1
  · intro h s hs
    rw [eval_mul, eval_lActive hω hu hs]
    split_ifs with hsu
    · rw [h s hsu, zero_mul]
    · rw [mul_zero]

/-- **Bridge 1: the identities vanish on the domain iff the row identities hold.**
    Hypotheses: `hω` (Lagrange values are indicators); `hb` (rows `0` and `u` differ, `u ≥ 1`).
    Proof: evaluate at each `ω^r` (`Lagrange.eval_basis_self`, `eval_basis_of_ne`,
    `IsPrimitiveRoot.injOn_pow`); `eval_comp`; `ω⁻¹^(b+1) = ω^u`; `eval_prod`. -/
theorem vanishes_iff_rowIdentities {m n b ℓ K : ℕ} {ω δ β γ : F} (hω : IsPrimitiveRoot ω n)
    (hb : b + 1 < n) (P : PermPolys F m) :
    (∀ q ∈ permIdentities ω δ n b ℓ K β γ P, VanishesOnDomain ω n q) ↔
      RowIdentities ℓ m (n - (b + 1)) K
        (fun j r => (P.col j).eval (ω ^ r)) (fun j r => (P.sigma j).eval (ω ^ r))
        (labelFn δ ω) β γ (fun a t => (P.z a).eval (ω ^ t)) := by
  -- Strategy: as in the docstring, one family at a time.
  -- 1. Each family read on the rows: (P1) (`hS`), (P2) (`hL`) and (P3) (`hk`) by
  --    `vanishes_mul_lag` at rows `0` and `u = n - (b + 1)` (both `< n` by `hb`); in (P3)
  --    `ω⁻¹ ^ (b + 1) = ω ^ u` (`hshift`, from `ω ^ n = 1`); (P4) (`hp`) by `vanishes_mul_lActive`,
  --    `eval_comp` (`ω · ω ^ r = ω ^ (r + 1)`) and `eval_prod`.
  -- 2. With no product (`K = 0`) the list is empty and every field of `RowIdentities` is vacuous.
  -- 3. Otherwise the list is `[(P1), (P2)] ++ (P3) ++ (P4)`: each field of `RowIdentities` is the
  --    reading of one member, and each member is read off one field.
  have hu : n - (b + 1) < n := by omega
  have h0 : 0 < n := by omega
  have hshift : ω⁻¹ ^ (b + 1) = ω ^ (n - (b + 1)) := by
    rw [inv_pow]
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← pow_add, Nat.sub_add_cancel (by omega), hω.pow_eq_one]
  -- Step 1.
  have hS : VanishesOnDomain ω n (idStart ω n P) ↔ (P.z 0).eval (ω ^ 0) = 1 := by
    rw [idStart, mul_comm, vanishes_mul_lag hω h0, eval_sub, eval_one, sub_eq_zero, eq_comm]
  have hL : VanishesOnDomain ω n (idLast ω n b K P) ↔
      (P.z (K - 1)).eval (ω ^ (n - (b + 1))) * (P.z (K - 1)).eval (ω ^ (n - (b + 1))) =
        (P.z (K - 1)).eval (ω ^ (n - (b + 1))) := by
    rw [idLast, vanishes_mul_lag hω hu, eval_sub, eval_mul, sub_eq_zero]
  have hk : ∀ a, VanishesOnDomain ω n (idLink ω n b P a) ↔
      (P.z a).eval (ω ^ 0) = (P.z (a - 1)).eval (ω ^ (n - (b + 1))) := by
    intro a
    rw [idLink, vanishes_mul_lag hω h0, eval_sub, eval_comp, eval_mul, eval_C, eval_X, pow_zero,
      mul_one, hshift, sub_eq_zero]
  have hp : ∀ a, VanishesOnDomain ω n (idProduct ω δ n b ℓ β γ P a) ↔ ∀ r < n - (b + 1),
      (P.z a).eval (ω ^ (r + 1)) *
          ∏ j ∈ chunk ℓ m a, ((P.col j).eval (ω ^ r) + β * (P.sigma j).eval (ω ^ r) + γ) =
        (P.z a).eval (ω ^ r) *
          ∏ j ∈ chunk ℓ m a, ((P.col j).eval (ω ^ r) + β * labelFn δ ω j r + γ) := by
    intro a
    rw [idProduct, vanishes_mul_lActive hω hu]
    refine forall₂_congr fun r _ => ?_
    rw [eval_sub, sub_eq_zero]
    simp only [eval_mul, eval_comp, eval_prod, eval_add, eval_C, eval_X, labelFn, pow_succ',
      mul_assoc]
  rcases Nat.eq_zero_or_pos K with hK | hK
  -- Step 2.
  · subst hK
    have hnil : permIdentities ω δ n b ℓ 0 β γ P = [] := ite_eq_left rfl
    rw [hnil]
    refine ⟨fun _ => ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0),
      fun a _ h => absurd h (Nat.not_lt_zero a), fun a h => absurd h (Nat.not_lt_zero a)⟩,
      fun _ q hq => by simp at hq⟩
  -- Step 3.
  · have hlist : permIdentities ω δ n b ℓ K β γ P =
        [idStart ω n P, idLast ω n b K P] ++
          (List.range (K - 1)).map (fun i => idLink ω n b P (i + 1)) ++
          (List.range K).map (idProduct ω δ n b ℓ β γ P) := ite_eq_right hK.ne'
    rw [hlist]
    constructor
    · intro h
      refine ⟨fun _ => hS.1 (h _ ?_), fun _ => hL.1 (h _ ?_), fun a ha haK => (hk a).1 (h _ ?_),
        fun a haK => (hp a).1 (h _ ?_)⟩
      · simp
      · simp
      · exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_map.2
          ⟨a - 1, List.mem_range.2 (by omega), by congr 1; omega⟩))))
      · exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨a, List.mem_range.2 haK, rfl⟩))
    · intro hR q hq
      rcases List.mem_append.1 hq with hq | hq
      · rcases List.mem_append.1 hq with hq | hq
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact hS.2 (hR.start hK)
          · rcases List.mem_cons.1 hq with rfl | hq
            · exact hL.2 (hR.last hK)
            · simp at hq
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
          exact (hk (i + 1)).2 (hR.link (i + 1) (Nat.succ_pos i) (by
            have := List.mem_range.1 hi
            omega))
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
        exact (hp a).2 (hR.step a (List.mem_range.1 ha))

/-- **Soundness on polynomials**: vanishing identities give the copy constraints, or a bad `β`,
    or a bad `γ` for that `β`.
    Hypotheses: `hω`, `hb` for Bridge 1; `hK` the sets cover the columns; `hsg` the sigma
    polynomials carry the permuted labels (from `KeyOf`).
    Proof: `vanishes_iff_rowIdentities`, then `perm_sound_rows`. -/
theorem perm_sound_polys {m n b ℓ K : ℕ} {ω δ β γ : F} (hω : IsPrimitiveRoot ω n)
    (hb : b + 1 < n) (hK : m ≤ K * ℓ) (P : PermPolys F m)
    (τ : Equiv.Perm (Cell m (n - (b + 1)))) (E : List (Cell m (n - (b + 1)) × Cell m (n - (b + 1))))
    (hsg : ∀ c : Cell m (n - (b + 1)), (P.sigma c.1).eval (ω ^ (c.2 : ℕ)) = cellLabel δ ω (τ c))
    (h : ∀ q ∈ permIdentities ω δ n b ℓ K β γ P, VanishesOnDomain ω n q) :
    CopySatisfied E (fun c : Cell m (n - (b + 1)) => (P.col c.1).eval (ω ^ (c.2 : ℕ))) ∨
      β ∈ badBeta E (fun c : Cell m (n - (b + 1)) => (P.col c.1).eval (ω ^ (c.2 : ℕ)))
        (cellLabel δ ω) τ ∨
      γ ∈ badGamma E (fun c : Cell m (n - (b + 1)) => (P.col c.1).eval (ω ^ (c.2 : ℕ)))
        (cellLabel δ ω) τ β :=
  -- Proof: Bridge 1, then the row form (composition; the closure has the two `sorry`s).
  perm_sound_rows hK τ E _ _ hsg ((vanishes_iff_rowIdentities hω hb P).1 h)

end Midfall.Security.Permutation
