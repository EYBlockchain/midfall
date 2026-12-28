import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import MidfallSecurity.Core.Key
import MidfallSecurity.Piop.Vanishing.Local

/-!
# Midfall.Security.Vanishing.Gates: denotation of expressions and the custom gates

## What this file is
The polynomial an expression denotes (`denotePoly`), its link with the row values (`Tables.eval`)
and with the Reference's evaluation at `x` (`Expression.verifierCallbacks`), and the gate identity
the verifier really checks (`gateIdentity`: first simple selector times the polynomial with simple
selectors read as 1, `Exec/Verifier.lean:359-365`, `:737-751`; Rust `plonk/mod.rs:524-551`).

## What it is for
Chapter B, items 1 and 2 (`docs/security/B-gates-trash-quotient.md`), and item B1 of §8: the
polynomial environment of a circuit (`Circuit.polyEnv`, `extractEnv`) that the assembly and
layers C and D take their polynomials from.

## Where it sits
Imports `Local` and `Core/Key` (for `noSimple`, `linearIn`, Core's `SelectorsLinear`, and
`KeyOf`, `Reps`, `extract` for `extractEnv`). Imported by `Trash`, `Quotient`.

## Main declarations
`PolyEnv`, `denotePoly`, `rotRow_lt`, `zpow_mul_pow_eq_pow_rotRow`, `eval_denotePoly_pow`,
`zeroOnRows_denotePoly_iff`, `queryEvalsAt_eq_of_namesQuery`, `evaluate_verifierCallbacks_eq`,
`natDegree_denotePoly_le`, `gateIdentity`, `SelectorsLinear`,
`denotePoly_eraseSimple_of_noSimple`, `denotePoly_eq_mul_of_linearIn`,
`gateIdentity_eq_denotePoly`, `gateIdentities_zeroOnRows_iff`, `selectorsLinear_of_core`; the
environment of a circuit (§8, B1): `eval_interpolate_pow`, `instPoly`, `Circuit.polyEnv`,
`interpolates_polyEnv`, `PolyEnv.colPoly`, `eval_colPoly_pow`, `extractEnv`,
`interpolates_extractEnv`, `interpolates_extractEnv_of_keyOf`; the mis-verified gate `example`.

## How to read it
Every proof is complete (2026-12-27); each is preceded by its strategy.

## What it does not do
Permutation and lookup identities (chapters C, D).
-/

set_option autoImplicit false

namespace Midfall.Security.Vanishing

open Midfall.Halo2 Polynomial

variable {F : Type} [Field F]

/-- The polynomials behind a transcript: one per fixed, advice, instance column; the generator;
    the challenge values. -/
structure PolyEnv (F : Type) [Field F] where
  ω : F
  fixed : ℕ → F[X]
  advice : ℕ → F[X]
  inst : ℕ → F[X]
  chal : ℕ → F

/-- The polynomial an expression denotes: a query of column `c` at rotation `ρ` is
    `col_c (ω ^ ρ * X)`; a virtual selector is `0` (excluded by `readable`). -/
noncomputable def denotePoly (env : PolyEnv F) : Expression F → F[X]
  | .constant c => C c
  | .selector _ => 0
  | .fixed q => (env.fixed q.columnIndex).comp (C (env.ω ^ q.rotation.int) * X)
  | .advice q => (env.advice q.columnIndex).comp (C (env.ω ^ q.rotation.int) * X)
  | .instance q => (env.inst q.columnIndex).comp (C (env.ω ^ q.rotation.int) * X)
  | .challenge c => C (env.chal c.index)
  | .negated a => - denotePoly env a
  | .sum a b => denotePoly env a + denotePoly env b
  | .product a b => denotePoly env a * denotePoly env b
  | .scaled a s => denotePoly env a * C s

/-- The column polynomials interpolate the tables on the rows, and the challenges agree. -/
structure Interpolates (env : PolyEnv F) (T : Tables F) (n : ℕ) : Prop where
  fixed : ∀ c, ∀ j < n, (env.fixed c).eval (env.ω ^ j) = T.fixed c j
  advice : ∀ c, ∀ j < n, (env.advice c).eval (env.ω ^ j) = T.advice c j
  inst : ∀ c, ∀ j < n, (env.inst c).eval (env.ω ^ j) = T.inst c j
  chal : ∀ i, env.chal i = T.chal i

/-- **A rotated row is a row.**
    * In words: for `0 < n`, the row `rotRow n i r` is below `n`.
    * Hypotheses: `hn`; with `n = 0` every row is `0`, not below `n`.
    * Does not say: which row it is.
    * Proof: the Euclidean remainder by `n` lies in `[0, n)`. Used by `eval_denotePoly_pow`. -/
theorem rotRow_lt {n : ℕ} (hn : 0 < n) (i : ℕ) (r : Rotation) : rotRow n i r < n := by
  -- `0 ≤ (i + r) % n < n`, then `toNat` of a value in `[0, n)` (`omega` after generalising).
  unfold rotRow
  have h1 := Int.emod_nonneg ((i : ℤ) + r.int) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos ((i : ℤ) + r.int) (by exact_mod_cast hn : (0 : ℤ) < n)
  generalize ((i : ℤ) + r.int) % (n : ℤ) = m at *
  omega

/-- **Rotation by `ρ` on the domain is multiplication by `ω ^ ρ`.**
    * In words: for `ω` of order `n > 0`, `ω ^ ρ * ω ^ i = ω ^ (rotRow n i ρ)`: the point
      `ω ^ ρ · X` at row `i` is the row `(i + ρ) mod n`, wrapping as Rust's `rem_euclid`.
    * Hypotheses: `hω` (so `ω ^ n = 1` and `ω ≠ 0`), `hn`.
    * Does not say: anything off the domain.
    * Proof: write both sides as integer powers; `i + ρ = (i + ρ) % n + n · ((i + ρ) / n)`
      (`Int.emod_add_mul_ediv`) and `ω ^ n = 1`. Used by `eval_denotePoly_pow`. -/
theorem zpow_mul_pow_eq_pow_rotRow {ω : F} {n : ℕ} (hω : IsPrimitiveRoot ω n) (hn : 0 < n)
    (i : ℕ) (r : Rotation) : ω ^ r.int * ω ^ i = ω ^ rotRow n i r := by
  -- 1. Pass to integer exponents; 2. split `i + ρ` into remainder and multiple of `n`;
  -- 3. the multiple of `n` contributes `(ω ^ n) ^ _ = 1`.
  have hω0 : ω ≠ 0 := hω.ne_zero hn.ne'
  have hnz : (0 : ℤ) ≤ ((i : ℤ) + r.int) % (n : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  -- Step 1.
  unfold rotRow
  rw [← zpow_natCast ω (Int.toNat _), Int.toNat_of_nonneg hnz, ← zpow_natCast ω i,
    ← zpow_add₀ hω0, add_comm]
  -- Steps 2 and 3.
  conv_lhs => rw [← Int.emod_add_mul_ediv ((i : ℤ) + r.int) (n : ℤ)]
  rw [zpow_add₀ hω0, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow, mul_one]

/-- **In words:** on row `i` the denoted polynomial takes the row value.
    **Hypotheses:** `hω` gives `ω ^ n = 1` (rotations wrap); `hI` the tables are the values.
    **Does not say:** anything off the rows. **Proof:** below. -/
theorem eval_denotePoly_pow (env : PolyEnv F) (T : Tables F) {n : ℕ} (hω : IsPrimitiveRoot env.ω n)
    (hn : 0 < n) (hI : Interpolates env T n) (i : ℕ) (hi : i < n) (e : Expression F) :
    (denotePoly env e).eval (env.ω ^ i) = T.eval n i e := by
  -- Induction on `e`; leaves: `eval_comp`, `eval_mul`, `eval_C`, `eval_X`, then
  -- `ω ^ ρ * ω ^ i = ω ^ ((i + ρ) % n)` (`zpow_mul_pow_eq_pow_rotRow`) and the interpolation
  -- hypothesis at that row (`rotRow_lt`). Challenges by `hI.chal`; inner nodes by `eval_*`.
  induction e with
  | constant c => simp [denotePoly, Tables.eval]
  | selector s => simp [denotePoly, Tables.eval]
  | fixed q =>
      simp only [denotePoly, Tables.eval, eval_comp, eval_mul, eval_C, eval_X,
        zpow_mul_pow_eq_pow_rotRow hω hn]
      exact hI.fixed _ _ (rotRow_lt hn _ _)
  | advice q =>
      simp only [denotePoly, Tables.eval, eval_comp, eval_mul, eval_C, eval_X,
        zpow_mul_pow_eq_pow_rotRow hω hn]
      exact hI.advice _ _ (rotRow_lt hn _ _)
  | «instance» q =>
      simp only [denotePoly, Tables.eval, eval_comp, eval_mul, eval_C, eval_X,
        zpow_mul_pow_eq_pow_rotRow hω hn]
      exact hI.inst _ _ (rotRow_lt hn _ _)
  | challenge c => simp [denotePoly, Tables.eval, hI.chal]
  | negated a ih => simp [denotePoly, Tables.eval, ih]
  | sum a b iha ihb => simp [denotePoly, Tables.eval, iha, ihb]
  | product a b iha ihb => simp [denotePoly, Tables.eval, iha, ihb]
  | scaled a s ih => simp [denotePoly, Tables.eval, ih]

/-- **In words:** row-wise vanishing of the denotation is vanishing of the row values. -/
theorem zeroOnRows_denotePoly_iff (env : PolyEnv F) (T : Tables F) {n : ℕ}
    (hω : IsPrimitiveRoot env.ω n) (hn : 0 < n) (hI : Interpolates env T n) (e : Expression F) :
    ZeroOnRows env.ω n (denotePoly env e) ↔ ∀ i < n, T.eval n i e = 0 := by
  -- `eval_denotePoly_pow` row by row.
  unfold ZeroOnRows
  exact forall₂_congr fun i hi => by rw [eval_denotePoly_pow env T hω hn hI i hi e]

/-- The verifier's evaluation arrays hold, at each query position, the value at the rotated point. -/
structure EvalsTrue (env : PolyEnv F) (cs : ConstraintSystem F) (x : F)
    (adviceEvals fixedEvals instanceEvals challenges : Array F) : Prop where
  fixed : ∀ (i : ℕ) (q : Column × Rotation), cs.fixedQueries[i]? = some q →
    fixedEvals[i]? = some ((env.fixed q.1.index).eval (env.ω ^ q.2.int * x))
  advice : ∀ (i : ℕ) (q : Column × Rotation), cs.adviceQueries[i]? = some q →
    adviceEvals[i]? = some ((env.advice q.1.index).eval (env.ω ^ q.2.int * x))
  inst : ∀ (i : ℕ) (q : Column × Rotation), cs.instanceQueries[i]? = some q →
    instanceEvals[i]? = some ((env.inst q.1.index).eval (env.ω ^ q.2.int * x))
  chal : ∀ i : ℕ, i < cs.numChallenges → challenges[i]? = some (env.chal i)

/-- **A query that names the key's query reads the true value.**
    * In words: if the index `idx` names, in the key's list `qs`, the query of column `col` at
      rotation `rot` (`namesQuery`), and the evaluation array holds at each position `i` the
      value `g` of the query `qs[i]`, then `queryEvalsAt` returns `g col rot` with no fault.
    * Hypotheses: `hE`, the array is true position by position; `h`, the index names the query.
    * Does not say: anything about an index that does not name its query.
    * Proof: case on `idx` and on `qs[i]?`; `namesQuery` gives the column and the rotation.
      Used by `evaluate_verifierCallbacks_eq`. -/
theorem queryEvalsAt_eq_of_namesQuery {qs : Array (Column × Rotation)} {evals : Array F}
    {idx : Option ℕ} {col : ℕ} {rot : Rotation} (site : String) (g : ℕ → ℤ → F)
    (hE : ∀ (i : ℕ) (q : Column × Rotation), qs[i]? = some q →
      evals[i]? = some (g q.1.index q.2.int))
    (h : Midfall.Spec.namesQuery qs idx col rot = true) :
    queryEvalsAt evals idx site = .ok (g col rot.int) := by
  -- Case on the index and on the key's query at that position.
  cases idx with
  | none => simp [Midfall.Spec.namesQuery] at h
  | some i =>
    unfold Midfall.Spec.namesQuery at h
    cases hq : qs[i]? with
    | none => simp [hq] at h
    | some q =>
      simp only [hq, Bool.and_eq_true, beq_iff_eq] at h
      simp [queryEvalsAt, hE i q hq, h.1, h.2]

/-- **In words:** with true evaluation arrays, the Reference evaluates a readable expression to
    the denotation at `x`, with no fault (`= .ok _`, so not vacuous on faults).
    **Hypotheses:** `hread` (H2: the verifier reads by position); `hE` the arrays. -/
theorem evaluate_verifierCallbacks_eq (env : PolyEnv F) (cs : ConstraintSystem F) (x : F)
    (ae fe ie ch : Array F) (hE : EvalsTrue env cs x ae fe ie ch) (e : Expression F)
    (hread : e.readable cs = true) :
    Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) e
      = .ok ((denotePoly env e).eval x) := by
  -- Induction on `e`; `namesQuery` turns `q.index` into the key's `(column, rotation)`;
  -- `queryEvalsAt` with `hE` (`queryEvalsAt_eq_of_namesQuery`); `eval_comp`, `eval_mul`,
  -- `eval_C`, `eval_X`. The virtual selector is excluded by `hread`; a challenge is declared
  -- (`hread`), so `hE.chal` reads it. Inner nodes: the callbacks combine `.ok` values.
  induction e with
  | constant c => simp [Expression.evaluate, Expression.verifierCallbacks, denotePoly]
  | selector s => simp [Expression.readable] at hread
  | fixed q =>
      simp only [Expression.readable] at hread
      simp only [Expression.evaluate, Expression.verifierCallbacks, denotePoly, eval_comp,
        eval_mul, eval_C, eval_X]
      exact queryEvalsAt_eq_of_namesQuery _ (fun c ρ => (env.fixed c).eval (env.ω ^ ρ * x))
        hE.fixed hread
  | advice q =>
      simp only [Expression.readable] at hread
      simp only [Expression.evaluate, Expression.verifierCallbacks, denotePoly, eval_comp,
        eval_mul, eval_C, eval_X]
      exact queryEvalsAt_eq_of_namesQuery _ (fun c ρ => (env.advice c).eval (env.ω ^ ρ * x))
        hE.advice hread
  | «instance» q =>
      simp only [Expression.readable] at hread
      simp only [Expression.evaluate, Expression.verifierCallbacks, denotePoly, eval_comp,
        eval_mul, eval_C, eval_X]
      exact queryEvalsAt_eq_of_namesQuery _ (fun c ρ => (env.inst c).eval (env.ω ^ ρ * x))
        hE.inst hread
  | challenge c =>
      simp only [Expression.readable, decide_eq_true_eq] at hread
      simp [Expression.evaluate, Expression.verifierCallbacks, denotePoly, hE.chal _ hread]
  | negated a ih =>
      simp only [Expression.readable] at hread
      rw [Expression.evaluate, ih hread]
      simp [Expression.verifierCallbacks, denotePoly]
  | sum a b iha ihb =>
      simp only [Expression.readable, Bool.and_eq_true] at hread
      rw [Expression.evaluate, iha hread.1, ihb hread.2]
      simp [Expression.verifierCallbacks, denotePoly]
  | product a b iha ihb =>
      simp only [Expression.readable, Bool.and_eq_true] at hread
      rw [Expression.evaluate, iha hread.1, ihb hread.2]
      simp [Expression.verifierCallbacks, denotePoly]
  | scaled a s ih =>
      simp only [Expression.readable] at hread
      rw [Expression.evaluate, ih hread]
      simp [Expression.verifierCallbacks, denotePoly]

/-- **In words:** an expression of degree `δ` over columns of degree `≤ D` denotes degree `≤ δ·D`.
    Used for the degree bound of the `x` round in terms of the setup length `N`. -/
theorem natDegree_denotePoly_le (env : PolyEnv F) (D : ℕ) (hf : ∀ c, (env.fixed c).natDegree ≤ D)
    (ha : ∀ c, (env.advice c).natDegree ≤ D) (hi : ∀ c, (env.inst c).natDegree ≤ D)
    (e : Expression F) : (denotePoly env e).natDegree ≤ e.degree * D := by
  -- Induction; `natDegree_comp_le`, `natDegree_C_mul_le`, `natDegree_add_le`,
  -- `natDegree_mul_le`, `natDegree_neg`, `natDegree_mul_C_le`. A query has degree 1: its
  -- column (`≤ D`) composed with the degree-one `ω ^ ρ · X`.
  have hcomp : ∀ (f : F[X]) (a : F), f.natDegree ≤ D → (f.comp (C a * X)).natDegree ≤ 1 * D :=
    fun f a hfD => natDegree_comp_le.trans (by
      rw [one_mul]
      calc f.natDegree * (C a * X).natDegree ≤ f.natDegree * 1 :=
            Nat.mul_le_mul_left _ ((natDegree_C_mul_le a X).trans natDegree_X_le)
        _ ≤ D := by rw [mul_one]; exact hfD)
  induction e with
  | constant c => simp [denotePoly]
  | selector s => simp [denotePoly]
  | fixed q => exact hcomp _ _ (hf _)
  | advice q => exact hcomp _ _ (ha _)
  | «instance» q => exact hcomp _ _ (hi _)
  | challenge c => simp [denotePoly]
  | negated a ih => simpa [denotePoly, Expression.degree] using ih
  | sum a b iha ihb =>
      simp only [denotePoly, Expression.degree]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact iha.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
      · exact ihb.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  | product a b iha ihb =>
      simp only [denotePoly, Expression.degree, add_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add iha ihb)
  | scaled a s ih =>
      simp only [denotePoly, Expression.degree]
      exact (natDegree_mul_C_le _ _).trans ih

/-! ## Gates -/

/-- The environment with every simple-selector column read as `1` (`Verifier.readFixedEvals`). -/
noncomputable def PolyEnv.eraseSimple (env : PolyEnv F) (cs : ConstraintSystem F) : PolyEnv F :=
  { env with fixed := fun c => if cs.hasSimpleSelectorCol c then 1 else env.fixed c }

/-- The polynomial of a gate's first simple selector, or `1`. -/
noncomputable def gateSelectorPoly (env : PolyEnv F) (g : Gate F) : F[X] :=
  match Midfall.Spec.firstSimple g with
  | some s => env.fixed s.index
  | none => 1

/-- The identity the verifier checks for polynomial `P` of gate `g`: `S_g · P̃`. -/
noncomputable def gateIdentity (env : PolyEnv F) (cs : ConstraintSystem F) (g : Gate F)
    (P : Expression F) : F[X] :=
  gateSelectorPoly env g * denotePoly (env.eraseSimple cs) P

/-- The gate identities in the verifier's flat order (gates in order, polynomials in order). -/
noncomputable def gateIdentities (env : PolyEnv F) (cs : ConstraintSystem F) : List F[X] :=
  cs.gates.toList.flatMap fun g => g.polys.toList.map (gateIdentity env cs g)

/-- SPEC §10.2 / `KeyOf.selectors`: each gate polynomial is a multiple of its first simple
    selector (or queries no simple selector when the gate has none). Decidable. `linearIn` and
    `noSimple` are Core's (`Core/Key.lean`). This is the gates part of Core's
    `Midfall.Security.SelectorsLinear`, stated on a constraint system over any field; Core's
    implies it (`selectorsLinear_of_core`). -/
def SelectorsLinear (cs : ConstraintSystem F) : Prop :=
  ∀ g ∈ cs.gates.toList, ∀ P ∈ g.polys.toList,
    match Midfall.Spec.firstSimple g with
    | some s => linearIn cs s.index P = true ∧ cs.hasSimpleSelectorCol s.index = true
    | none => noSimple cs P = true

/-- **Erasing the simple selectors changes nothing in a selector-free expression.**
    * In words: if `P` queries no simple-selector column (`noSimple`), reading those columns as
      `1` does not change its denotation.
    * Hypotheses: `h`, Core's `noSimple`.
    * Does not say: anything about an expression that queries a simple selector.
    * Proof: induction on `P`; only a fixed query reads the erased columns, and `h` says its
      column is not one of them. Used by `gateIdentity_eq_denotePoly`. -/
theorem denotePoly_eraseSimple_of_noSimple (env : PolyEnv F) (cs : ConstraintSystem F)
    (P : Expression F) (h : noSimple cs P = true) :
    denotePoly (env.eraseSimple cs) P = denotePoly env P := by
  -- Induction on `P`, `h` generalised; the fixed leaf by `h`, the other leaves by `rfl`.
  induction P with
  | constant c => rfl
  | selector s => rfl
  | fixed q =>
      simp only [noSimple, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      simp [denotePoly, PolyEnv.eraseSimple, h]
  | advice q => rfl
  | «instance» q => rfl
  | challenge c => rfl
  | negated a ih =>
      simp only [noSimple] at h
      simp only [denotePoly, ih h]
  | sum a b iha ihb =>
      simp only [noSimple, Bool.and_eq_true] at h
      simp only [denotePoly, iha h.1, ihb h.2]
  | product a b iha ihb =>
      simp only [noSimple, Bool.and_eq_true] at h
      simp only [denotePoly, iha h.1, ihb h.2]
  | scaled a c ih =>
      simp only [noSimple] at h
      simp only [denotePoly, ih h]

/-- **An expression linear in a selector is the selector times its erased form.**
    * In words: if `P` is homogeneous of degree one in the query of simple-selector column `s`
      at rotation 0 (`linearIn`), then its denotation is `fixed s` times the denotation with
      the simple selectors read as `1`.
    * Hypotheses: `hs`, column `s` holds a simple selector (so erasing reads it as `1`); `h`,
      Core's `linearIn`.
    * Does not say: anything when `P` is not linear in `s` (the `example` below).
    * Proof: induction on `P`; the leaf is `fixed s ∘ (1 · X) = fixed s` against `1`; a sum by
      `mul_add`; a product has one factor linear in `s` and the other selector-free
      (`denotePoly_eraseSimple_of_noSimple`). Used by `gateIdentity_eq_denotePoly`. -/
theorem denotePoly_eq_mul_of_linearIn (env : PolyEnv F) (cs : ConstraintSystem F) (s : ℕ)
    (hs : cs.hasSimpleSelectorCol s = true) (P : Expression F) (h : linearIn cs s P = true) :
    denotePoly env P = env.fixed s * denotePoly (env.eraseSimple cs) P := by
  -- Induction on `P`, `h` generalised. Leaves other than a fixed query are not linear.
  induction P with
  | constant c => simp [linearIn] at h
  | selector c => simp [linearIn] at h
  | fixed q =>
      simp only [linearIn, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, h2⟩ := h
      simp [denotePoly, PolyEnv.eraseSimple, h1, h2, hs]
  | advice q => simp [linearIn] at h
  | «instance» q => simp [linearIn] at h
  | challenge c => simp [linearIn] at h
  | negated a ih =>
      simp only [linearIn] at h
      simp only [denotePoly, ih h, mul_neg]
  | sum a b iha ihb =>
      simp only [linearIn, Bool.and_eq_true] at h
      simp only [denotePoly, iha h.1, ihb h.2, mul_add]
  | product a b iha ihb =>
      simp only [linearIn, Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [denotePoly]
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [iha ha, denotePoly_eraseSimple_of_noSimple env cs b hb, mul_assoc]
      · rw [ihb hb, denotePoly_eraseSimple_of_noSimple env cs a ha, mul_left_comm]
  | scaled a c ih =>
      simp only [linearIn] at h
      simp only [denotePoly, ih h, mul_assoc]

/-- **In words:** under `SelectorsLinear` the verifier's gate identity is the gate polynomial.
    **Hypotheses:** `hlin` (dropped: the `example` below). **Proof:** below. -/
theorem gateIdentity_eq_denotePoly (env : PolyEnv F) (cs : ConstraintSystem F)
    (hlin : SelectorsLinear cs) :
    ∀ g ∈ cs.gates.toList, ∀ P ∈ g.polys.toList, gateIdentity env cs g P = denotePoly env P := by
  -- Two inductions on `P`: `noSimple ⇒ denotePoly (eraseSimple) P = denotePoly P`
  -- (`denotePoly_eraseSimple_of_noSimple`), and `linearIn s ⇒ denotePoly P = env.fixed s *
  -- denotePoly (eraseSimple) P` (`denotePoly_eq_mul_of_linearIn`). Then case on the gate's first
  -- simple selector: `some s` uses the second, `none` the first (the selector polynomial is `1`).
  intro g hg P hP
  have h := hlin g hg P hP
  unfold gateIdentity gateSelectorPoly
  cases hfs : Midfall.Spec.firstSimple g with
  | none =>
      rw [hfs] at h
      rw [one_mul, denotePoly_eraseSimple_of_noSimple env cs P h]
  | some s =>
      rw [hfs] at h
      rw [denotePoly_eq_mul_of_linearIn env cs s.index h.2 P h.1]

/-- **In words:** under `SelectorsLinear`, the verifier's gate identities vanish on the rows iff
    every gate holds on every row of the tables (`GatesHold`, blinding rows included). -/
theorem gateIdentities_zeroOnRows_iff (env : PolyEnv F) (Cir : Circuit F) (chal inst : Array F)
    (w : Assignment F) (hω : IsPrimitiveRoot env.ω Cir.n)
    (hI : Interpolates env (Cir.tables chal inst w) Cir.n) (hlin : SelectorsLinear Cir.cs) :
    (∀ P ∈ gateIdentities env Cir.cs, ZeroOnRows env.ω Cir.n P) ↔ GatesHold Cir chal inst w := by
  -- `gateIdentity_eq_denotePoly`, `List.mem_flatMap`, `zeroOnRows_denotePoly_iff` (`Cir.n > 0`),
  -- then `tables_eval_eq_denote` to read the tables as Core's `denote`. Both directions go
  -- identity by identity: the identity of `P` in gate `g` is `denotePoly env P`.
  have hn : 0 < Cir.n := Nat.two_pow_pos _
  have hrow : ∀ g ∈ Cir.cs.gates.toList, ∀ P ∈ g.polys.toList,
      ZeroOnRows env.ω Cir.n (gateIdentity env Cir.cs g P) ↔
        ∀ i < Cir.n, Cir.denote chal inst w i P = 0 := by
    intro g hg P hP
    rw [gateIdentity_eq_denotePoly env Cir.cs hlin g hg P hP,
      zeroOnRows_denotePoly_iff env _ hω hn hI]
    simp only [tables_eval_eq_denote]
  constructor
  · intro h g hg P hP
    have hg' : g ∈ Cir.cs.gates.toList := by simpa using hg
    have hP' : P ∈ g.polys.toList := by simpa using hP
    exact (hrow g hg' P hP').1
      (h _ (List.mem_flatMap.2 ⟨g, hg', List.mem_map.2 ⟨P, hP', rfl⟩⟩))
  · intro h Q hQ
    obtain ⟨g, hg, hQ⟩ := List.mem_flatMap.1 hQ
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hQ
    exact (hrow g hg P hP).2 (h g (by simpa using hg) P (by simpa using hP))

/-- **Core's `SelectorsLinear` gives layer B's.**
    * In words: the key predicate `KeyOf.selectors` (Core's `SelectorsLinear` of a circuit)
      implies this layer's `SelectorsLinear` of its constraint system.
    * Hypotheses: `h`, Core's predicate.
    * Does not say: the converse (Core's also constrains lookups and trash arguments).
    * Proof: its first conjunct, with `Array` membership read through `toList`. -/
theorem selectorsLinear_of_core {p : ℕ} [Fact (Nat.Prime p)] (C : Circuit (Fr p))
    (h : Midfall.Security.SelectorsLinear C) : SelectorsLinear C.cs := by
  -- The gates conjunct of Core's predicate, membership converted.
  intro g hg P hP
  exact h.1 g (by simpa using hg) P (by simpa using hP)

/-! ## The environment of a circuit (assembly glue, chapter B §8, item B1) -/

/-- **Interpolation on the rows reads back the values.**
    * In words: the polynomial that interpolates `f` on the rows `ω ^ i`, `i < n`, takes the
      value `f j` at the row `ω ^ j`, for every `j < n`.
    * Hypotheses: `hω`, so that the rows are distinct; `hj`, `j` is a row.
    * Does not say: anything off the rows.
    * Proof: `Lagrange.eval_interpolate_at_node`, the nodes being injective on `range n`
      (`IsPrimitiveRoot.pow_inj`). Used by `interpolates_polyEnv`. -/
theorem eval_interpolate_pow {ω : F} {n : ℕ} (hω : IsPrimitiveRoot ω n) (f : ℕ → F) {j : ℕ}
    (hj : j < n) :
    (Lagrange.interpolate (Finset.range n) (fun i => ω ^ i) f).eval (ω ^ j) = f j := by
  -- The nodes are distinct; then one Mathlib lemma.
  have hinj : Set.InjOn (fun i => ω ^ i) (Finset.range n : Set ℕ) := fun a ha c hc hac =>
    hω.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hc) hac
  exact Lagrange.eval_interpolate_at_node f hinj (Finset.mem_range.2 hj)

/-- The polynomial of instance column `c`: the interpolation on the rows of Core's instance
    column `instCol inst c` (column 1 the public inputs, padded with `0`; every other column `0`,
    so its polynomial is `0`). -/
noncomputable def instPoly (C : Circuit F) (inst : Array F) (c : ℕ) : F[X] :=
  Lagrange.interpolate (Finset.range C.n) (fun i => C.ω ^ i) (fun i => instCol inst c i)

/-- **The polynomial environment of a circuit**, for advice polynomials `adv`: the generator
    `C.ω`; fixed column `c` is the key's `C.fixedPoly c` (what `KeyOf.fixed` commits to); advice
    column `c` is `adv c` below `numAdviceColumns` and `0` from there on (Core's `extract` reads
    those columns as `0`); instance column `c` is `instPoly C inst c`; challenge `i` is
    `chal.getD i 0`, as in `Circuit.tables`. Layers C and D take their column polynomials from it
    (`PolyEnv.colPoly`, `denotePoly`). -/
noncomputable def _root_.Midfall.Security.Circuit.polyEnv (C : Circuit F) (chal inst : Array F)
    (adv : ℕ → F[X]) : PolyEnv F where
  ω := C.ω
  fixed := C.fixedPoly
  advice c := if c < C.cs.numAdviceColumns then adv c else 0
  inst := instPoly C inst
  chal i := chal.getD i 0

/-- **The environment of a circuit interpolates its tables.**
    * In words: if the advice polynomials `adv` take the values of the assignment `w` on the rows
      of the advice columns, and `w` reads `0` past the advice columns, then the environment
      `C.polyEnv chal inst adv` interpolates the tables `C.tables chal inst w` on the `n` rows.
      This is the hypothesis `hI` of `vanishing_layer_sound`.
    * Hypotheses: `hω`, the generator is a primitive `n`-th root (`KeyOf.domain`); `hadv`, the
      advice polynomials on the rows; `hzero`, the columns past the advice columns read `0`.
    * Does not say: that `adv` has a bounded degree (that is `Rep.deg`).
    * Proof: the fixed and instance columns by `eval_interpolate_pow`; an advice column by cases
      on `c < numAdviceColumns`; the challenges by definition. -/
theorem interpolates_polyEnv (C : Circuit F) (chal inst : Array F) (adv : ℕ → F[X])
    (w : Assignment F) (hω : IsPrimitiveRoot C.ω C.n)
    (hadv : ∀ c < C.cs.numAdviceColumns, ∀ j < C.n, (adv c).eval (C.ω ^ j) = w.advice c j)
    (hzero : ∀ c, C.cs.numAdviceColumns ≤ c → ∀ j < C.n, w.advice c j = 0) :
    Interpolates (C.polyEnv chal inst adv) (C.tables chal inst w) C.n where
  -- Column by column, as in the docstring.
  fixed c j hj := eval_interpolate_pow hω (fun i => C.fixed c i) hj
  advice c j hj := by
    show (if c < C.cs.numAdviceColumns then adv c else 0).eval (C.ω ^ j) = w.advice c j
    split_ifs with hc
    · exact hadv c hc j hj
    · rw [eval_zero, hzero c (not_lt.1 hc) j hj]
  inst c j hj := eval_interpolate_pow hω (fun i => instCol inst c i) hj
  chal _ := rfl

/-- The polynomial of a column by its kind: advice, fixed or instance column `col.index` of the
    environment. Layer C's `PermPolys.col j` is `env.colPoly cs.permutation.columns[j]`. -/
noncomputable def PolyEnv.colPoly (env : PolyEnv F) (col : Column) : F[X] :=
  match col.columnType with
  | .advice _ => env.advice col.index
  | .fixed => env.fixed col.index
  | .instance => env.inst col.index

/-- **A permutation column's polynomial reads Core's cells.**
    * In words: if `env` interpolates the tables of `C`, the polynomial of the `j`-th permutation
      column takes at row `r` the value of Core's cell `(j, r)`.
    * Hypotheses: `hI`, the interpolation; `hcol`, `col` is the `j`-th permutation column; `hr`,
      `r` is a row.
    * Does not say: anything about the sigma polynomials (Core's `sigmaPoly`) or the products.
    * Proof: unfold `colPoly` and `Circuit.cell`; one case per column kind, each a field of
      `Interpolates`. -/
theorem eval_colPoly_pow (C : Circuit F) (chal inst : Array F) (w : Assignment F)
    (env : PolyEnv F) (hI : Interpolates env (C.tables chal inst w) C.n) {j : ℕ} {col : Column}
    (hcol : C.cs.permutation.columns[j]? = some col) {r : ℕ} (hr : r < C.n) :
    (env.colPoly col).eval (env.ω ^ r) = C.cell inst w (j, r) := by
  -- One case per column kind.
  unfold PolyEnv.colPoly Circuit.cell
  simp only [hcol]
  cases col.columnType with
  | advice _ => exact hI.advice _ _ hr
  | fixed => exact hI.fixed _ _ hr
  | «instance» => exact hI.inst _ _ hr

section Extract

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

include P

/-- **The environment of the extracted witness**: `C.polyEnv` with the advice polynomials of the
    proof's coefficients (`Reps.poly`), so that its advice columns are those that Core's
    `extract` evaluates on the rows. -/
noncomputable def extractEnv (C : Circuit (Fr p)) (τ : Fr p) (N : ℕ) (ms : List (Msg (Fr p) G₁))
    (ρ : Reps (P := P) τ N ms) (chal inst : Array (Fr p)) : PolyEnv (Fr p) :=
  C.polyEnv chal inst ρ.poly

/-- **The extracted environment interpolates the extracted tables.**
    * In words: `extractEnv` interpolates the tables of `C` with the witness `extract C τ N ms ρ`
      (Core's extractor) on the `n` rows.
    * Hypotheses: `hω`, the generator is a primitive `n`-th root.
    * Does not say: that the extracted witness satisfies anything.
    * Proof: `interpolates_polyEnv`. Past the advice columns both read `0`
      (`advicePos_eq_none_of_le`). On the advice columns: LEFT OPEN since statement change C15
      (2026-12-27), and false for keys out of phase order: Core's `extract` now reads column `c`
      from message `advicePos C.cs c`, `extractEnv` still from message `c`. They agree on keys in
      phase order (`extract_advice_of_order`). `extractEnv` needs the same reindexing. -/
theorem interpolates_extractEnv (C : Circuit (Fr p)) (τ : Fr p) (N : ℕ)
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms) (chal inst : Array (Fr p))
    (hω : IsPrimitiveRoot C.ω C.n) :
    Interpolates (extractEnv C τ N ms ρ chal inst)
      (C.tables chal inst (extract (P := P) C τ N ms ρ)) C.n := by
  -- `interpolates_polyEnv`; the advice by unfolding `extract`.
  refine interpolates_polyEnv C chal inst _ _ hω (fun c hc j _ => ?_) (fun c hc j _ => ?_)
  · -- LEFT OPEN since C15: false as stated for keys out of phase order. Counterexample: two
    -- advice columns with phases `[1, 0]` (so `adviceCommitOrder = [1, 0]` and
    -- `advicePos cs 0 = some 1`), message 0 with the constant polynomial `0`, message 1 with the
    -- constant `1`: `extract` gives column 0 the value `1` on every row, `extractEnv` the
    -- polynomial `0`. Fix, for the owner (a change of the definition `extractEnv`, checked to
    -- compile with this case then `cases advicePos C.cs c <;> simp`):
    -- `C.polyEnv chal inst fun c => match advicePos C.cs c with | some j => ρ.poly j | none => 0`.
    sorry
  · simp only [extract, advicePos_eq_none_of_le hc]

/-- **The same, from the key.**
    * In words: if `vk` is the key of `C` (`KeyOf`), the extracted environment interpolates the
      extracted tables.
    * Hypotheses: `hK`; only its field `domain` (the generator is primitive) is used.
    * Does not say: anything about the commitments.
    * Proof: `interpolates_extractEnv` with `DomainOk.primitive` (`C.n = 2 ^ C.k`). -/
theorem interpolates_extractEnv_of_keyOf {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms) (chal inst : Array (Fr p)) :
    Interpolates (extractEnv C τ N ms ρ chal inst)
      (C.tables chal inst (extract (P := P) C τ N ms ρ)) C.n :=
  -- `DomainOk.primitive` is the hypothesis `hω`.
  interpolates_extractEnv C τ N ms ρ chal inst hK.domain.primitive

end Extract

/-! ## The mis-verified gate (SPEC §10.2): without `SelectorsLinear` the theorem is false -/

section Example

/-- `17` is prime, for the examples over `ZMod 17`. -/
local instance fact17 : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Selector `s1` (column 0) and `s2` (column 1), both simple. -/
def selFlags : Array SelectorFlag := #[⟨true, some 0⟩, ⟨true, some 1⟩]

/-- A query of fixed column `c` at the current row. -/
def fq (i c : ℕ) : FixedQuery := ⟨some i, c, .cur⟩

/-- An advice query of column 0. -/
def aq0 : AdviceQuery := ⟨some 0, 0, .cur, ⟨0⟩⟩

/-- The gate `[s1 · a, s2 · a]` that `create_gate` accepts at the pin. -/
def badGate : Gate (ZMod 17) :=
  { name := "g", constraintNames := #["c1", "c2"],
    polys := #[.product (.fixed (fq 0 0)) (.advice aq0), .product (.fixed (fq 1 1)) (.advice aq0)],
    queriedSelectors := #[⟨0, true⟩, ⟨1, true⟩], queriedCells := #[] }

/-- A constraint system with that one gate. -/
def badCs : ConstraintSystem (ZMod 17) :=
  { (ConstraintSystem.default (F := ZMod 17)) with
    numFixedColumns := 2
    selectorFlags := selFlags
    gates := #[badGate] }

/-- `s1` is never on, `s2` is always on, the advice is `1`. -/
noncomputable def badEnv : PolyEnv (ZMod 17) :=
  { ω := 1, fixed := fun c => if c = 0 then 0 else 1, advice := fun _ => 1, inst := fun _ => 0,
    chal := fun _ => 0 }

/-- The verifier's identity for `s2 · a` is `s1 · a`, which vanishes everywhere, while the gate
    polynomial `s2 · a` is `1`: the verifier checks a different constraint (SPEC §10.2). -/
example : gateIdentity badEnv badCs badGate (.product (.fixed (fq 1 1)) (.advice aq0)) = 0 ∧
    denotePoly badEnv (.product (.fixed (fq 1 1)) (.advice aq0)) ≠ 0 := by
  -- `firstSimple badGate = some ⟨0, true⟩`, so the selector polynomial is `fixed 0 = 0`; the
  -- gate polynomial is `fixed 1 ∘ (1 · X) * advice 0 ∘ (1 · X) = 1 * 1`.
  have hfs : Midfall.Spec.firstSimple badGate = some ⟨0, true⟩ := rfl
  refine ⟨?_, ?_⟩
  · simp [gateIdentity, gateSelectorPoly, hfs, badEnv]
  · simp [denotePoly, badEnv, fq, aq0]

end Example

end Midfall.Security.Vanishing
