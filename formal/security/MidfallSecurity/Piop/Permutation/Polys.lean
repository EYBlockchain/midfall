import MidfallSecurity.Piop.Permutation.Count

/-!
# The permutation identities as polynomials (crude skeleton)

What this file is: (P1)-(P4) of R/02 §1.1 as polynomials, in the verifier's order, and Bridge 1
(vanishing on the domain ⟺ the row identities), R/02 §5.6.
What it is for: the predicate layer B (quotient) hands to this layer, and the polynomial form of
soundness. Where it sits: imports `Count.lean`; used by `Bridge.lean`.
Main declarations: `PermPolys`, `lag`, `lActive`, `permIdentities`, `VanishesOnDomain`,
`vanishes_iff_rowIdentities`, `perm_sound_polys`.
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
  sorry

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
