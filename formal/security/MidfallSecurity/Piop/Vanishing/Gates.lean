import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import MidfallSecurity.Piop.Vanishing.Local

/-!
# Midfall.Security.Vanishing.Gates: denotation of expressions and the custom gates

## What this file is
The polynomial an expression denotes (`denotePoly`), its link with the row values (`Tables.eval`)
and with the Reference's evaluation at `x` (`Expression.verifierCallbacks`), and the gate identity
the verifier really checks (`gateIdentity`: first simple selector times the polynomial with simple
selectors read as 1, `Exec/Verifier.lean:359-365`, `:737-751`; Rust `plonk/mod.rs:524-551`).

## What it is for
Chapter B, items 1 and 2 (`docs/security/B-gates-trash-quotient.md`).

## Where it sits
Imports `Local`. Imported by `Trash`, `Quotient`.

## Main declarations
`PolyEnv`, `denotePoly`, `eval_denotePoly_pow`, `evaluate_verifierCallbacks_eq`,
`natDegree_denotePoly_le`, `gateIdentity`, `SelectorsLinear`, `gateIdentity_eq_denotePoly`,
`gatesHold_iff_zeroOnRows`, the mis-verified gate `example`.

## How to read it
Crude skeleton: proofs are `sorry` unless marked; each is preceded by its strategy.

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

/-- **In words:** on row `i` the denoted polynomial takes the row value.
    **Hypotheses:** `hω` gives `ω ^ n = 1` (rotations wrap); `hI` the tables are the values.
    **Does not say:** anything off the rows. **Proof:** below. -/
theorem eval_denotePoly_pow (env : PolyEnv F) (T : Tables F) {n : ℕ} (hω : IsPrimitiveRoot env.ω n)
    (hn : 0 < n) (hI : Interpolates env T n) (i : ℕ) (hi : i < n) (e : Expression F) :
    (denotePoly env e).eval (env.ω ^ i) = T.eval n i e := by
  -- Induction on `e`; leaves: `eval_comp`, `eval_mul`, `eval_C`, `eval_X`, then
  -- `ω ^ ρ * ω ^ i = ω ^ ((i + ρ) % n)` by `zpow_add₀` and `hω.zpow_eq_one_iff_dvd`/`Int.emod_emod_of_dvd`.
  sorry

/-- **In words:** row-wise vanishing of the denotation is vanishing of the row values. -/
theorem zeroOnRows_denotePoly_iff (env : PolyEnv F) (T : Tables F) {n : ℕ}
    (hω : IsPrimitiveRoot env.ω n) (hn : 0 < n) (hI : Interpolates env T n) (e : Expression F) :
    ZeroOnRows env.ω n (denotePoly env e) ↔ ∀ i < n, T.eval n i e = 0 := by
  -- `eval_denotePoly_pow` row by row.
  sorry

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

/-- **In words:** with true evaluation arrays, the Reference evaluates a readable expression to
    the denotation at `x`, with no fault (`= .ok _`, so not vacuous on faults).
    **Hypotheses:** `hread` (H2: the verifier reads by position); `hE` the arrays. -/
theorem evaluate_verifierCallbacks_eq (env : PolyEnv F) (cs : ConstraintSystem F) (x : F)
    (ae fe ie ch : Array F) (hE : EvalsTrue env cs x ae fe ie ch) (e : Expression F)
    (hread : e.readable cs = true) :
    Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) e
      = .ok ((denotePoly env e).eval x) := by
  -- Induction on `e`; `namesQuery` turns `q.index` into the key's `(column, rotation)`;
  -- `queryEvalsAt` with `hE`; `eval_comp`, `eval_mul`, `eval_C`, `eval_X`.
  sorry

/-- **In words:** an expression of degree `δ` over columns of degree `≤ D` denotes degree `≤ δ·D`.
    Used for the degree bound of the `x` round in terms of the setup length `N`. -/
theorem natDegree_denotePoly_le (env : PolyEnv F) (D : ℕ) (hf : ∀ c, (env.fixed c).natDegree ≤ D)
    (ha : ∀ c, (env.advice c).natDegree ≤ D) (hi : ∀ c, (env.inst c).natDegree ≤ D)
    (e : Expression F) : (denotePoly env e).natDegree ≤ e.degree * D := by
  -- Induction; `natDegree_comp_le`, `natDegree_C_mul_X_le`, `natDegree_add_le`,
  -- `natDegree_mul_le`, `natDegree_neg`, `natDegree_mul_C_le`.
  sorry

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

/-- No query of a simple-selector column. -/
def noSimple (cs : ConstraintSystem F) : Expression F → Bool
  | .fixed q => !cs.hasSimpleSelectorCol q.columnIndex
  | .negated a => noSimple cs a
  | .scaled a _ => noSimple cs a
  | .sum a b => noSimple cs a && noSimple cs b
  | .product a b => noSimple cs a && noSimple cs b
  | _ => true

/-- `P` is homogeneous of degree one in the query of column `s` at rotation 0, and queries no
    other simple-selector column. -/
def linearIn (cs : ConstraintSystem F) (s : ℕ) : Expression F → Bool
  | .fixed q => q.columnIndex == s && q.rotation.int == 0
  | .negated a => linearIn cs s a
  | .scaled a _ => linearIn cs s a
  | .sum a b => linearIn cs s a && linearIn cs s b
  | .product a b => (linearIn cs s a && noSimple cs b) || (noSimple cs a && linearIn cs s b)
  | _ => false

/-- SPEC §10.2 / `KeyOf.selectors`: each gate polynomial is a multiple of its first simple
    selector (or queries no simple selector when the gate has none). Decidable. -/
def SelectorsLinear (cs : ConstraintSystem F) : Prop :=
  ∀ g ∈ cs.gates.toList, ∀ P ∈ g.polys.toList,
    match Midfall.Spec.firstSimple g with
    | some s => linearIn cs s.index P = true ∧ cs.hasSimpleSelectorCol s.index = true
    | none => noSimple cs P = true

/-- **In words:** under `SelectorsLinear` the verifier's gate identity is the gate polynomial.
    **Hypotheses:** `hlin` (dropped: the `example` below). **Proof:** below. -/
theorem gateIdentity_eq_denotePoly (env : PolyEnv F) (cs : ConstraintSystem F)
    (hlin : SelectorsLinear cs) :
    ∀ g ∈ cs.gates.toList, ∀ P ∈ g.polys.toList, gateIdentity env cs g P = denotePoly env P := by
  -- Two inductions on `P`: `noSimple ⇒ denotePoly (eraseSimple) P = denotePoly P`, and
  -- `linearIn s ⇒ denotePoly P = env.fixed s * denotePoly (eraseSimple) P` (`comp_X`, `zpow_zero`,
  -- `mul_add`, `mul_assoc`, `mul_left_comm`).
  sorry

/-- **In words:** under `SelectorsLinear`, the verifier's gate identities vanish on the rows iff
    every gate holds on every row of the tables (`GatesHold`, blinding rows included). -/
theorem gateIdentities_zeroOnRows_iff (env : PolyEnv F) (Cir : Circuit F) (chal inst : Array F)
    (w : Assignment F) (hω : IsPrimitiveRoot env.ω Cir.n)
    (hI : Interpolates env (Cir.tables chal inst w) Cir.n) (hlin : SelectorsLinear Cir.cs) :
    (∀ P ∈ gateIdentities env Cir.cs, ZeroOnRows env.ω Cir.n P) ↔ GatesHold Cir chal inst w := by
  -- `gateIdentity_eq_denotePoly`, `List.mem_flatMap`, `zeroOnRows_denotePoly_iff` (`Cir.n > 0`).
  sorry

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
  -- `firstSimple badGate = some ⟨0, true⟩`, so the selector polynomial is `fixed 0 = 0`.
  sorry

end Example

end Midfall.Security.Vanishing
