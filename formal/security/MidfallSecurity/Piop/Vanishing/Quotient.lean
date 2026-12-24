import Midfall.Reference.Exec.Linearization
import MidfallSecurity.Piop.Vanishing.Trash

/-!
# Midfall.Security.Vanishing.Quotient: powers of `y`, the quotient at `x`, the linearisation

## What this file is
The combination of the flat list of identities by powers of `y` (identity `j` of `m` gets
`y^(m-1-j)`, `Exec/Linearization.lean:108-112`), the quotient check at `x` from the limbs
(`Verifier.lean:890-898`), the linearisation claim (`Linearization.lean:88-133`) and its
equivalence with the folded identity at `x`, and the deterministic core of the layer.

## What it is for
Chapter B, items 4 to 8.

## Where it sits
Imports `Trash`, the Reference `Exec/Linearization`. Used by the assembly (layer F).

## Main declarations
`combine`, `badY`, `atMost_badY`, `recombine`, `QuotientCheck`, `badX`, `atMost_badX`,
`zeroOnRows_iff_dvd`, `natDegree_residual_le`, `linearization_iff`, `revFold_eq_sum`,
`computeLinearizationCommitment_ok`, `identities_vanish_of_check`, `vanishing_layer_sound`.

## How to read it
Crude skeleton: `sorry` proofs with strategy comments.

## What it does not do
The opening argument (layer E) that turns acceptance into the linearisation claim; the permutation
and lookup identities themselves (layers C, D), which enter as lists of polynomials.
-/

set_option autoImplicit false

namespace Midfall.Security.Vanishing

open Midfall.Halo2 Polynomial

variable {F : Type} [Field F]

/-! ## Powers of `y` -/

/-- The combination of a flat list of identities: entry `j` of `m` gets `y ^ (m - 1 - j)`. -/
noncomputable def combine (I : List F[X]) (y : F) : F[X] :=
  ∑ j : Fin I.length, C (y ^ (I.length - 1 - j.val)) * I.get j

/-- Bad `y`: the combination vanishes on the rows although some identity does not. -/
def badY (ω : F) (n : ℕ) (I : List F[X]) : Set F :=
  {y | ZeroOnRows ω n (combine I y) ∧ ¬ ∀ P ∈ I, ZeroOnRows ω n P}

/-- **In words:** at most `m - 1` values of `y` hide a non-vanishing identity. Error `m - 1`.
    **Proof:** at a row where some `I_j` is non-zero, a bad `y` is a root of the non-zero
    polynomial `Σ_j I_j(a) · Y^(m-1-j)`; `atMost_sum_mul_pow` after `Fin.revPerm`. -/
theorem atMost_badY (ω : F) (n : ℕ) (I : List F[X]) : AtMost (badY ω n I) (I.length - 1) := by
  sorry

/-- **In words (converse):** if every identity vanishes on the rows, so does the combination. -/
theorem zeroOnRows_combine (ω : F) (n : ℕ) (I : List F[X]) (h : ∀ P ∈ I, ZeroOnRows ω n P)
    (y : F) : ZeroOnRows ω n (combine I y) := by
  -- `eval_finsetSum`, `eval_mul`, `Finset.sum_eq_zero`, `List.get_mem`.
  sorry

/-- **In words:** the verifier's reverse walk with a running power starting at `1`
    (`Linearization.lean:108-112`, ungrouped) computes `Σ_j y^(m-1-j) · e_j`. -/
theorem revFold_eq_sum (y : F) (e : List F) :
    (e.reverse.foldl (fun (st : F × F) v => (st.1 + st.2 * v, st.2 * y)) (0, 1)).1
      = ∑ j : Fin e.length, y ^ (e.length - 1 - j.val) * e.get j := by
  -- Induction on `e` from the right (`List.reverse_cons`, `List.foldl_append`), `Fin.sum_univ_succ`.
  sorry

/-! ## The quotient at `x` -/

/-- The quotient from its limbs: limb `i` is shifted by `X ^ (i * (n - 1))`. -/
noncomputable def recombine (n : ℕ) {ℓ : ℕ} (h : Fin ℓ → F[X]) : F[X] :=
  ∑ i : Fin ℓ, X ^ (i.val * (n - 1)) * h i

/-- The check at `x`, as the linearisation makes it once the commitments are opened. -/
def QuotientCheck (n : ℕ) {ℓ : ℕ} (N : F[X]) (h : Fin ℓ → F[X]) (x : F) : Prop :=
  N.eval x = (x ^ n - 1) * ∑ i : Fin ℓ, (x ^ (n - 1)) ^ i.val * (h i).eval x

/-- **In words:** vanishing on the `n` rows is divisibility by `X ^ n - 1`. -/
theorem zeroOnRows_iff_dvd {ω : F} {n : ℕ} (hω : IsPrimitiveRoot ω n) (hn : 0 < n) (f : F[X]) :
    ZeroOnRows ω n f ↔ (X ^ n - 1 : F[X]) ∣ f := by
  -- Proved in `security-prototypes/counting-core/RootCount.lean`
  -- (`forall_eval_pow_eq_zero_iff_X_pow_sub_one_dvd`): `X_pow_sub_C_eq_prod`, `Finset.prod_dvd_of_coprime`.
  sorry

/-- Bad `x`: in the domain (where `lIRange` is wrong, H3), or the check passes although the
    combination does not vanish on the rows. A function of `N` and the limbs (fixed before `x`). -/
def badX (ω : F) (n : ℕ) {ℓ : ℕ} (N : F[X]) (h : Fin ℓ → F[X]) : Set F :=
  {x | x ^ n = 1 ∨ (QuotientCheck n N h x ∧ ¬ ZeroOnRows ω n N)}

/-- **In words:** at most `n + Δ` bad `x`, with `Δ` a degree bound of the residual
    `N - (X^n - 1) · recombine h`. Error `n + Δ`. **Hypotheses:** `hω`, `hn` (the domain);
    `hΔ` (dropped: no bound). **Proof:** `X^n - 1` has `n` roots (`atMost_roots`); the residual
    is non-zero when `N` does not vanish (`zeroOnRows_iff_dvd`), and the check is its root
    (`atMost_roots_of_natDegree_le`); `AtMost.union`. -/
theorem atMost_badX {ω : F} {n : ℕ} (hω : IsPrimitiveRoot ω n) (hn : 0 < n) {ℓ Δ : ℕ}
    (N : F[X]) (h : Fin ℓ → F[X]) (hΔ : (N - (X ^ n - 1) * recombine n h).natDegree ≤ Δ) :
    AtMost (badX ω n N h) (n + Δ) := by
  sorry

/-- **In words:** the residual's degree in terms of the setup: `N` of degree `≤ Δ`, limbs of
    degree `≤ D` (`D < N_srs`), and `n + (ℓ - 1)(n - 1) + D ≤ Δ`. -/
theorem natDegree_residual_le {n ℓ D Δ : ℕ} (N : F[X]) (h : Fin ℓ → F[X])
    (hN : N.natDegree ≤ Δ) (hh : ∀ i, (h i).natDegree ≤ D)
    (hΔ : n + (ℓ - 1) * (n - 1) + D ≤ Δ) :
    (N - (X ^ n - 1) * recombine n h).natDegree ≤ Δ := by
  -- `natDegree_sub_le`, `natDegree_mul_le`, `natDegree_X_pow_sub_C`, `natDegree_sum_le_of_forall_le`.
  sorry

/-- **In words (converse):** if the limbs recombine to the quotient, the check holds at every `x`. -/
theorem quotientCheck_of_eq {n ℓ : ℕ} (N : F[X]) (h : Fin ℓ → F[X])
    (hq : N = (X ^ n - 1) * recombine n h) (x : F) : QuotientCheck n N h x := by
  -- `congrArg (eval x)`, `eval_mul`, `eval_sub`, `eval_finsetSum`, `pow_mul`.
  sorry

/-! ## The linearisation -/

/-- **In words (Lemma L):** "the linear commitment `Σ (1 - x^n)(x^(n-1))^i [h_i] + Σ_s c_s [q_s]`
    opens at `x` to `-Σ_{untagged} y^… e_j`" is the folded identity at `x`, the tagged entries
    multiplied by their selector's value. Error 0. -/
theorem linearization_iff {m ℓ : ℕ} (n : ℕ) (x y : F) (e : Fin m → F) (tag : Fin m → Option ℕ)
    (sels : Finset ℕ) (htag : ∀ j s, tag j = some s → s ∈ sels) (qs : ℕ → F) (hx : Fin ℓ → F) :
    (∑ i : Fin ℓ, (1 - x ^ n) * (x ^ (n - 1)) ^ i.val * hx i)
        + ∑ s ∈ sels, (∑ j ∈ Finset.univ.filter (fun j => tag j = some s),
              y ^ (m - 1 - j.val) * e j) * qs s
      = - ∑ j ∈ Finset.univ.filter (fun j => tag j = none), y ^ (m - 1 - j.val) * e j
    ↔
    ∑ j : Fin m, y ^ (m - 1 - j.val) * (match tag j with | some s => qs s * e j | none => e j)
      = (x ^ n - 1) * ∑ i : Fin ℓ, (x ^ (n - 1)) ^ i.val * hx i := by
  -- `Finset.sum_filter_add_sum_filter_not` on `tag j = none`; `Finset.sum_fiberwise_of_maps_to`
  -- for the tagged part; `Finset.mul_sum`; `linear_combination`.
  sorry

/-- **In words:** with every tag in range, the Reference builds the linearisation query with no
    fault, at the point `x`, with value `-Σ_{untagged} y^(m-1-j)·e_j`. (`= .ok _`: not vacuous.)
    The commitment's group value is layer E's (`CommitmentReference.linear`). -/
theorem computeLinearizationCommitment_ok {G₁ : Type} [BEq F] (vk : VerifyingKey F G₁)
    (es : Array (Option ℕ × F)) (x y xn sf : F) (limbs : Array G₁)
    (hrange : ∀ e ∈ es, ∀ c, e.1 = some c → c < vk.fixedCommitments.size) :
    ∃ q, computeLinearizationCommitment es vk x y xn sf limbs = .ok q ∧ q.point = x ∧
      q.eval = - ∑ j : Fin es.size,
        (if es[j].1 = none then y ^ (es.size - 1 - j.val) * es[j].2 else 0) := by
  -- The up-front check passes (`hrange`); `groupedAdd` keeps per-key sums (list induction);
  -- the `none` bucket is subtracted once (`step`); `revFold_eq_sum`; `newLinear` lengths agree.
  sorry

/-! ## The deterministic core of the layer -/

/-- **In words:** if the check at `x` passes and neither `y` nor `x` is bad, every identity of
    the flat list vanishes on the rows. **Proof:** contrapositive of the two bad sets. -/
theorem identities_vanish_of_check {ω : F} {n ℓ : ℕ} (I : List F[X]) (h : Fin ℓ → F[X]) (y x : F)
    (hcheck : QuotientCheck n (combine I y) h x) (hy : y ∉ badY ω n I)
    (hx : x ∉ badX ω n (combine I y) h) : ∀ P ∈ I, ZeroOnRows ω n P := by
  -- [proved] `x` not bad and the check passes ⇒ the combination vanishes; `y` not bad ⇒ each does.
  have hN : ZeroOnRows ω n (combine I y) := by
    by_contra hN
    exact hx (Or.inr ⟨hcheck, hN⟩)
  by_contra hI
  exact hy ⟨hN, hI⟩

/-- The trash identities in the verifier's order, for trash polynomials `t`. -/
noncomputable def trashIdentities (env : PolyEnv F) (cs : ConstraintSystem F) (r : F)
    (t : Fin cs.trashcans.size → F[X]) : List F[X] :=
  List.ofFn fun i => trashIdentity env cs.trashcans[i] r (t i)

/-- **In words (layer B's core, SPEC §6.1 "quotient layer" and "arguments: trash"):** if the
    check at `x` passes on the flat list `gates ++ perm ++ lookup ++ trash` (verifier's order,
    `Verifier.lean:386`), the selectors are linear, and none of `r`, `y`, `x` is bad, then the
    gates hold on all rows, the trash relation holds, and the permutation and lookup identities
    vanish on the rows (handed to layers C and D).
    **Hypotheses:** `hω`, `hI` the rows and the tables; `hlin` (`KeyOf.selectors`, §10.2);
    `hcheck` (from layers A and E via `linearization_iff`); `hr`, `hy`, `hx` the challenges.
    **Does not say:** how likely the bad sets are (`atMost_badTrashAll`, `atMost_badY`,
    `atMost_badX`). **Proof:** `identities_vanish_of_check`, then `gateIdentities_zeroOnRows_iff`,
    and `claim_of_not_mem_bad` with `badTrashAll`. -/
theorem vanishing_layer_sound (env : PolyEnv F) (Cir : Circuit F) (chal inst : Array F)
    (w : Assignment F) (hω : IsPrimitiveRoot env.ω Cir.n)
    (hI : Interpolates env (Cir.tables chal inst w) Cir.n) (hlin : SelectorsLinear Cir.cs)
    (perm lookup : List F[X]) (r : F) (t : Fin Cir.cs.trashcans.size → F[X]) {ℓ : ℕ}
    (h : Fin ℓ → F[X]) (y x : F)
    (hcheck : QuotientCheck Cir.n
      (combine (gateIdentities env Cir.cs ++ perm ++ lookup ++ trashIdentities env Cir.cs r t) y)
      h x)
    (hr : r ∉ badTrashAll env Cir.cs Cir.n)
    (hy : y ∉ badY env.ω Cir.n (gateIdentities env Cir.cs ++ perm ++ lookup ++
      trashIdentities env Cir.cs r t))
    (hx : x ∉ badX env.ω Cir.n
      (combine (gateIdentities env Cir.cs ++ perm ++ lookup ++ trashIdentities env Cir.cs r t) y)
      h) :
    GatesHold Cir chal inst w ∧ (∀ τ ∈ Cir.cs.trashcans, TrashHoldsOn env τ Cir.n) ∧
      (∀ P ∈ perm, ZeroOnRows env.ω Cir.n P) ∧ (∀ P ∈ lookup, ZeroOnRows env.ω Cir.n P) := by
  -- `identities_vanish_of_check` on the flat list; `List.mem_append`; gates by
  -- `gateIdentities_zeroOnRows_iff`; trash: each identity vanishes for `t i`, so `r ∈ badTrashAll`
  -- unless the relation holds.
  sorry

/-! ## Non-vacuity -/

section Example

/-- `17` is prime, for the examples over `ZMod 17`. -/
local instance fact17'' : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The count `n` of the domain part of `badX` is attained: `x ^ 4 = 1` has four solutions in
    `ZMod 17`. -/
example : ((Finset.univ : Finset (ZMod 17)).filter fun x => x ^ 4 = 1).card = 4 := by decide

/-- The `y` bound `m - 1 = 1` is attained: for the values `(1, -3)` at a row only `y = 3` cancels. -/
example : ((Finset.univ : Finset (ZMod 17)).filter fun y => y * 1 + (-3) = 0).card = 1 := by
  decide

end Example

end Midfall.Security.Vanishing
