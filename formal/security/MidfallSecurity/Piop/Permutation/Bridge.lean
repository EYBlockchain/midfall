import MidfallSecurity.Piop.Permutation.Polys
import Midfall.Reference.Exec.Permutation

/-!
# Bridge 2: `Permutation.expressions` of the Reference on openings of polynomials (crude skeleton)

What this file is: the link from the Reference's executable function
(`Midfall/Reference/Exec/Permutation.lean:375`, port of `permutation.rs:187-282`) to
`permIdentities` of `Polys.lean` (R/02 §5.6 Bridge 2).
What it is for: layer B folds these values with powers of `y`; this says which polynomials they
are the values at `x` of. Where it sits: imports `Polys.lean` and the Reference; nothing imports it
yet. Main declaration: `expressions_eq_eval`. How to read it: every scalar the Reference reads is
an evaluation of a polynomial of `PermPolys`. What it does not do: the Lagrange closed form
(`lagrangeTriple` gives `L_0(x)`, `L_u(x)`, `Σ L_r(x)`) is a separate lemma of layer B.
-/

set_option autoImplicit false

namespace Midfall.Security.Permutation

open Polynomial Midfall Midfall.Halo2

/-- **Bridge 2: on openings, `Permutation.expressions` returns the identities' values at `x`, in
    order.**
    Hypotheses: `h0` chunk length positive (else the Reference panics); `hK` the number of sets;
    `hcol`, `hsig`, `hsets`, `hl0`, `hlLast`, `hlBlind`: each scalar is the stated evaluation.
    Does not say: that the evaluations are the ones the proof claims (layer E).
    Proof: `Midfall.Proofs.Algebra.Stages.perm_expressions` (`Quotient/PermRef.lean:158`) turns
    the left side into `permVals (permArgOf …)`; unfold `permBoundary`, `permLinks`,
    `PermArg.setVal`; compare term by term with `eval_mul`, `eval_prod`, `eval_comp`, `ring`;
    `powVartime_eq` for the `δ` ladder. -/
theorem expressions_eq_eval {p : ℕ} [Fact (Nat.Prime p)] (cs : ConstraintSystem (Fr p))
    (deg n b K : ℕ) (ω δ : Fr p) (P : PermPolys (Fr p) cs.permutation.columns.size)
    (adviceEvals fixedEvals instanceEvals sigmaEvals : Array (Fr p))
    (sets : Array (Permutation.SetEvaluated (Fr p))) (l0 lLast lBlind beta gamma x : Fr p)
    (h0 : 0 < deg - 2)
    (hK : K = Permutation.numChunksOf cs.permutation.columns.size (deg - 2))
    (hcol : ∀ j : Fin cs.permutation.columns.size,
      Permutation.columnEval cs cs.permutation.columns[j] adviceEvals fixedEvals instanceEvals =
        .ok ((P.col j).eval x))
    (hsig : sigmaEvals = Array.ofFn fun j => (P.sigma j).eval x)
    (hsets : sets = Array.ofFn (n := K) fun s =>
      { permutationProductEval := (P.z s).eval x
        permutationProductNextEval := (P.z s).eval (ω * x)
        permutationProductLastEval :=
          if (s : ℕ) + 1 < K then some ((P.z s).eval (ω⁻¹ ^ (b + 1) * x)) else none })
    (hl0 : l0 = (lag ω n 0).eval x)
    (hlLast : lLast = (lag ω n (n - (b + 1))).eval x)
    (hlBlind : lBlind = ∑ r ∈ Finset.Ico (n - b) n, (lag ω n r).eval x) :
    Permutation.expressions cs deg sets ⟨sigmaEvals⟩ adviceEvals fixedEvals instanceEvals
        l0 lLast lBlind beta gamma x δ =
      .ok ((permIdentities ω δ n b (deg - 2) K beta gamma P).map (·.eval x)).toArray := by
  -- Strategy: as in the docstring.
  sorry

end Midfall.Security.Permutation
