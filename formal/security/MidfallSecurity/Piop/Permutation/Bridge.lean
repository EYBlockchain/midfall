import MidfallSecurity.Piop.Permutation.Polys
import Midfall.Reference.Exec.Permutation
import Midfall.Proofs.Algebra.Stages.Quotient.PermRef

/-!
# Bridge 2: `Permutation.expressions` of the Reference on openings of polynomials

What this file is: the link from the Reference's executable function
(`Midfall/Reference/Exec/Permutation.lean:375`, port of `permutation.rs:187-282`) to
`permIdentities` of `Polys.lean` (R/02 §5.6 Bridge 2).
What it is for: layer B folds these values with powers of `y`; this says which polynomials they
are the values at `x` of. Where it sits: imports `Polys.lean`, the Reference, and the main
package's closed form of the Reference's loops (`Midfall/Proofs/Algebra/Stages/Quotient/PermRef.lean`,
`perm_expressions`); nothing imports it yet. Main declaration: `expressions_eq_eval`; auxiliary:
`mem_take_drop_finRange`, `prod_take_drop_finRange` (a chunk of the column list as a `Finset`). How to read it: every scalar the Reference reads is
an evaluation of a polynomial of `PermPolys`. What it does not do: the Lagrange closed form
(`lagrangeTriple` gives `L_0(x)`, `L_u(x)`, `Σ L_r(x)`) is a separate lemma of layer B.
-/

set_option autoImplicit false

namespace Midfall.Security.Permutation

open Polynomial Midfall Midfall.Halo2

/-- **Membership in a window of `List.finRange m`** (auxiliary, for `prod_take_drop_finRange`):
    `j` is among the `ℓ` positions that follow the first `t` exactly when `t ≤ j < t + ℓ`.
    Proof: `List.mem_iff_getElem`; the `i`-th element of the window is position `t + i`. -/
theorem mem_take_drop_finRange {m t ℓ : ℕ} (j : Fin m) :
    j ∈ ((List.finRange m).drop t).take ℓ ↔ t ≤ (j : ℕ) ∧ (j : ℕ) < t + ℓ := by
  -- Read the window by index: its length is `min ℓ (m - t)` and its `i`-th entry is `t + i`.
  rw [List.mem_iff_getElem]
  simp only [List.length_take, List.length_drop, List.length_finRange, List.getElem_take,
    List.getElem_drop, List.getElem_finRange]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [Fin.val_cast]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(j : ℕ) - t, by omega, ?_⟩
    ext
    simp only [Fin.val_cast]
    omega

/-- **A chunk of the column list is the `Finset` `chunk`** (auxiliary, for
    `expressions_eq_eval`): the product over the `ℓ` columns that follow the first `s · ℓ`, in the
    list order the Reference uses (`Permutation.chunkOf`, `PermArg.cols`), is the product over
    `chunk ℓ m s`, the columns `j` with `j / ℓ = s`.
    Hypotheses: `hℓ`, a chunk has at least one column.
    Proof: the window has no repeated entry (`List.nodup_finRange`, `List.take_sublist`,
    `List.drop_sublist`), so its product is the product over its `toFinset`
    (`List.prod_toFinset`); that `Finset` is `chunk` (`mem_take_drop_finRange`, `Nat.div_eq_iff`). -/
theorem prod_take_drop_finRange {M : Type*} [CommMonoid M] {m ℓ : ℕ} (hℓ : 0 < ℓ) (s : ℕ)
    (h : Fin m → M) :
    ((((List.finRange m).drop (s * ℓ)).take ℓ).map h).prod = ∏ j ∈ chunk ℓ m s, h j := by
  -- Strategy: as in the docstring.
  classical
  have hnd : (((List.finRange m).drop (s * ℓ)).take ℓ).Nodup :=
    (List.nodup_finRange m).sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  rw [← List.prod_toFinset h hnd]
  congr 1
  ext j
  rw [List.mem_toFinset, mem_take_drop_finRange, chunk, Finset.mem_filter, Nat.div_eq_iff hℓ]
  simp only [Finset.mem_univ, true_and]
  generalize s * ℓ = t
  omega

/-- **Bridge 2: on openings, `Permutation.expressions` returns the identities' values at `x`, in
    order.**
    In words: if the Reference's permutation identities are computed from scalars that are the
    evaluations at `x` of the polynomials `P` (columns, sigma polynomials, products at `x`, `ωx`
    and `ω^{-(b+1)} x`) and of the Lagrange polynomials of rows `0`, `u = n - (b + 1)` and the
    blinding rows, then `Permutation.expressions` succeeds and returns the values at `x` of
    `permIdentities`, in the same order.
    Hypotheses: `h0` chunk length positive (else the Reference panics); `hb` at least one row
    beyond the blinding rows (statement change C8 of `docs/security/statement-changes.md`: for
    `b ≥ n` the blinding rows `n - b ..` of `hlBlind` and the rows `u + 1 ..` of `lActive` differ,
    and the statement fails; `docs/security/C-permutation.md` §8 has the counterexample; Core's
    `KeyShape` gives `b + 1 < n`); `hK` the number of sets; `hcol`, `hsig`, `hsets`, `hl0`,
    `hlLast`, `hlBlind`: each scalar is the stated evaluation.
    Does not say: that the evaluations are the ones the proof claims (layer E).
    Proof: `Midfall.Proofs.Algebra.Stages.perm_expressions` (`Quotient/PermRef.lean:158`) turns
    the left side into `permVals (permArgOf …)`; unfold `permBoundary`, `permLinks`,
    `PermArg.setVal`; compare term by term with `eval_mul`, `eval_prod`, `eval_comp`, `ring`;
    the columns of a set by `prod_take_drop_finRange`. -/
theorem expressions_eq_eval {p : ℕ} [Fact (Nat.Prime p)] (cs : ConstraintSystem (Fr p))
    (deg n b K : ℕ) (ω δ : Fr p) (P : PermPolys (Fr p) cs.permutation.columns.size)
    (adviceEvals fixedEvals instanceEvals sigmaEvals : Array (Fr p))
    (sets : Array (Permutation.SetEvaluated (Fr p))) (l0 lLast lBlind beta gamma x : Fr p)
    (h0 : 0 < deg - 2) (hb : b + 1 ≤ n)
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
  -- Strategy.
  -- 1. The hypotheses of `perm_expressions` (every column found, one sigma value per column, `K`
  --    sets, a value at `ω^{-(b+1)} x` for all but the last set) hold, so the left side is
  --    `permVals A`, `A = permArgOf …` built from the same scalars.
  -- 2. The fields of `A` read as lists: the products `zs` (`hzs`), and the columns of set `s`
  --    with their sigma values and numbers (`hcols`), a window of `List.finRange m`.
  -- 3. `permVals A` is `permBoundary ++ permLinks ++ sets`; compare each block with the
  --    evaluations of `[(P1), (P2)]`, the links (P3) and the products (P4): `List.ext_getElem`,
  --    `eval_*`; the active factor is `1 - (lLast + lBlind)` because `u + 1 = n - b` (`hb`); the
  --    columns of a set by `prod_take_drop_finRange`. With no set (`K = 0`) both lists are empty.
  classical
  -- Step 1.
  have hc : ∀ c ∈ cs.permutation.columns.toList,
      ∃ v, Permutation.columnEval cs c adviceEvals fixedEvals instanceEvals = .ok v := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact ⟨_, by rw [Array.getElem_toList]; exact hcol ⟨j, by simpa using hj⟩⟩
  have hs : sigmaEvals.size = cs.permutation.columns.size := by rw [hsig, Array.size_ofFn]
  have hm : sets.size = (cs.permutation.columns.size + (deg - 2) - 1) / (deg - 2) := by
    rw [hsets, Array.size_ofFn, hK]
    rfl
  have hl : ∀ s y, s + 1 < sets.size → sets[s]? = some y →
      y.permutationProductLastEval.isSome := by
    intro s y hs' hy
    rw [hsets, Array.size_ofFn] at *
    rw [Array.getElem?_ofFn, dite_eq_left (by omega : s < K)] at hy
    obtain rfl := Option.some.inj hy
    simp [hs']
  refine (Midfall.Proofs.Algebra.Stages.perm_expressions
    (a := { advice := adviceEvals, fixed := fixedEvals, inst := instanceEvals, chal := #[],
            sigma := sigmaEvals, sets := sets, lookups := #[], trash := #[], theta := 0,
            beta := beta, gamma := gamma, tau := 0, x := x, l0 := l0, lLast := lLast,
            lBlind := lBlind }) (delta := δ) h0 hc hs hm hl).trans ?_
  generalize hA : Midfall.Proofs.Algebra.Stages.permArgOf _ cs deg δ = A
  suffices hlist : Midfall.Proofs.Algebra.Stages.permVals A =
      (permIdentities ω δ n b (deg - 2) K beta gamma P).map (·.eval x) by rw [hlist]
  -- Step 2.
  have fzs : A.zs = sets.toList.map fun s => (s.permutationProductEval,
      s.permutationProductNextEval, s.permutationProductLastEval) := by rw [← hA]; rfl
  have fvals : A.vals = cs.permutation.columns.toList.map fun c =>
      Midfall.Proofs.Algebra.Stages.okD 0
        (Permutation.columnEval cs c adviceEvals fixedEvals instanceEvals) := by rw [← hA]; rfl
  have fsig : A.sigmas = sigmaEvals.toList := by rw [← hA]; rfl
  have fch : A.chunk = deg - 2 := by rw [← hA]; rfl
  have fdelta : A.delta = δ := by rw [← hA]; rfl
  have fl0 : A.l0 = l0 := by rw [← hA]; rfl
  have flLast : A.lLast = lLast := by rw [← hA]; rfl
  have flBlind : A.lBlind = lBlind := by rw [← hA]; rfl
  have fbeta : A.beta = beta := by rw [← hA]; rfl
  have fgamma : A.gamma = gamma := by rw [← hA]; rfl
  have fx : A.x = x := by rw [← hA]; rfl
  have hzs : A.zs = List.ofFn (fun s : Fin K => ((P.z s).eval x, (P.z s).eval (ω * x),
      if (s : ℕ) + 1 < K then some ((P.z s).eval (ω⁻¹ ^ (b + 1) * x)) else none)) := by
    rw [fzs, hsets, Array.toList_ofFn, List.map_ofFn]
    rfl
  have hcol' : ∀ (j : ℕ) (hj : j < cs.permutation.columns.size),
      Permutation.columnEval cs cs.permutation.columns[j] adviceEvals fixedEvals instanceEvals =
        .ok ((P.col ⟨j, hj⟩).eval x) := fun j hj => hcol ⟨j, hj⟩
  have hW : (A.vals.zip A.sigmas).zipIdx =
      (List.finRange cs.permutation.columns.size).map
        (fun j => (((P.col j).eval x, (P.sigma j).eval x), (j : ℕ))) := by
    refine List.ext_getElem (by simp [fvals, fsig, hs]) fun j h1 h2 => ?_
    simp [fvals, fsig, hsig, List.getElem_zipIdx, hcol', Midfall.Proofs.Algebra.Stages.okD]
  have hcols : ∀ s, A.cols s =
      (((List.finRange cs.permutation.columns.size).drop (s * (deg - 2))).take (deg - 2)).map
        (fun j => (((P.col j).eval x, (P.sigma j).eval x), (j : ℕ))) := by
    intro s
    unfold Midfall.Proofs.Algebra.Stages.PermArg.cols
    rw [hW, fch, ← List.map_drop, ← List.map_take]
  have hlA : (lActive ω n (n - (b + 1))).eval x = 1 - (lLast + lBlind) := by
    rw [hlLast, hlBlind, lActive, eval_sub, eval_one, eval_add, eval_finsetSum,
      show n - (b + 1) + 1 = n - b by omega]
  -- Step 3.
  rw [Midfall.Proofs.Algebra.Stages.permVals]
  cases K with
  | zero =>
    rw [permIdentities, ite_eq_left rfl]
    simp [Midfall.Proofs.Algebra.Stages.permBoundary, Midfall.Proofs.Algebra.Stages.permLinks,
      hzs]
  | succ k =>
    -- the first two identities
    have hB : Midfall.Proofs.Algebra.Stages.permBoundary A =
        [idStart ω n P, idLast ω n b (k + 1) P].map (·.eval x) := by
      have hlast : (List.ofFn (fun s : Fin (k + 1) => ((P.z s).eval x, (P.z s).eval (ω * x),
          if (s : ℕ) + 1 < k + 1 then some ((P.z s).eval (ω⁻¹ ^ (b + 1) * x)) else none))).getLast?
          = some ((P.z k).eval x, (P.z k).eval (ω * x), none) := by
        rw [List.getLast?_eq_some_getLast (by simp), List.getLast_ofFn]
        simp
      unfold Midfall.Proofs.Algebra.Stages.permBoundary
      rw [hzs, List.ofFn_succ]
      simp only [List.getLastD_eq_getLast?]
      rw [← List.ofFn_succ (f := fun s : Fin (k + 1) => ((P.z s).eval x, (P.z s).eval (ω * x),
          if (s : ℕ) + 1 < k + 1 then some ((P.z s).eval (ω⁻¹ ^ (b + 1) * x)) else none)), hlast]
      simp only [idStart, idLast, List.map_cons, List.map_nil, eval_mul, eval_sub, eval_one,
        Nat.add_sub_cancel, fl0, flLast, hl0, hlLast, Option.getD_some, Fin.val_zero]
      rw [mul_comm (lag ω n (n - (b + 1)) |>.eval x)]
    -- the links
    have hLk : Midfall.Proofs.Algebra.Stages.permLinks A =
        ((List.range k).map fun i => idLink ω n b P (i + 1)).map (·.eval x) := by
      unfold Midfall.Proofs.Algebra.Stages.permLinks
      refine List.ext_getElem (by simp [hzs]) fun i h1 h2 => ?_
      have hi : i < k := by simpa using h2
      simp only [List.getElem_map, List.getElem_zip, List.getElem_drop, List.getElem_range, hzs,
        List.getElem_ofFn, idLink, eval_mul, eval_sub, eval_comp, eval_C, eval_X,
        Nat.add_sub_cancel, fl0, hl0]
      rw [ite_eq_left (by omega : i + 1 < k + 1), Option.getD_some, Nat.add_comm 1 i, mul_comm]
    -- the products
    have hPr : A.zs.zipIdx.map (fun z => A.setVal z.1 z.2) =
        ((List.range (k + 1)).map (idProduct ω δ n b (deg - 2) beta gamma P)).map (·.eval x) := by
      refine List.ext_getElem (by simp [hzs]) fun s h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_zipIdx, hzs, List.getElem_ofFn,
        List.getElem_range, zero_add]
      rw [Midfall.Proofs.Algebra.Stages.PermArg.setVal, hcols s, List.map_map, List.map_map,
        prod_take_drop_finRange h0, prod_take_drop_finRange h0]
      simp only [idProduct, eval_mul, eval_sub, eval_comp, eval_prod, eval_add, eval_C, eval_X,
        Function.comp_apply, flLast, flBlind, fbeta, fgamma, fx, fdelta, hlA]
      have hδ : ∀ j : Fin cs.permutation.columns.size,
          beta * δ ^ (j : ℕ) * x = beta * x * δ ^ (j : ℕ) := fun j => mul_right_comm _ _ _
      simp only [hδ]
      ring
    rw [hB, hLk, hPr, permIdentities, ite_eq_right (Nat.succ_ne_zero k), List.map_append,
      List.map_append, Nat.add_sub_cancel]

end Midfall.Security.Permutation
