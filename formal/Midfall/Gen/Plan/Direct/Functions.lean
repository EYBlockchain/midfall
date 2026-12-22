import Midfall.Gen.Plan.Direct.Tree

/-!
# Midfall.Gen.Plan.Direct.Functions: the Yul functions of the gates

## Purpose
The direct quotient has one function for each gate identity, and at most three kinds of helpers:
a sum over a vector, a sum over a table of products, and the table itself. This file defines them.
The functions of the permutation argument, the lookups and the trash arguments have their bodies
from the emitters that both kinds of quotient share; here is what stands around them. Layer 3
(`Gen`) of SPEC §5.3; design: ADR 0009.

## Main definitions
* `foldPC'`: an identity's value, times its power of `y`, into its accumulator.
* `identityPF`: the function of a gate identity.
* `sumPF`, `degreePF`, `productPF`: the helpers.
* `familyPF`: a function around the lines of one of the arguments.

## Main statements
None (definitions only).

## Proof strategy
The body of a function is printed once, and each call has its own annotated copy (`ACode.call`): the
same text, with the words that this call reads and writes. So a helper's body is a function of the
memory it works on, here and in the proofs.

## Assumptions
None.

## Not covered
Nothing.

## References
Rust: `src/lowering/quotient_numerator/direct/emit.rs` lines 418-690 on the branch
`quotient-hybrid`, commit `d5a7e306`. PLAN §3, decision 107;
`docs/adr/0009-the-direct-quotient-is-a-proved-option.md`.
-/
set_option autoImplicit false

namespace Midfall.Gen.Direct
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2 Midfall.Gen.Quotient

/-- **The function returns at once if `r` is 0**, which it is not. Without this line solc would put
    the function's body in the place of its only call. `what` is the word in the comment. -/
def leavePC (what : String) : PCode :=
  .post 3 s!"never taken (r != 0); keeps this {what} a separate function"
    (.ifNZ (.op1 .iszero (pv "r")) [.leave] true)

section
variable {p : ℕ} (D : Placed p)

/-! ### Identities -/

/-- The address of `y^k` by its name, and the word. -/
def powerPX (k : Nat) : PExpr := .load (pn (idxName "YP_" k) (D.A.spow + 32 * k)) "spow" k

/-- **Identity `j` into its accumulator**: `acc := acc + y^(m-1-j) · v` (Rust
    `FoldSite::statement`). The accumulators start at 0, and each identity is added once. -/
def foldPC' (t : Target) (j : Nat) (v : PExpr) : PCode :=
  let (a, r, i) : PExpr × RegionName × Nat := match t with
    | .main => (pn (targetName .main) D.A.numer, "numer", 0)
    | .sel s => (pn (targetName (.sel s)) (D.A.sel + 32 * s), "sel", s)
  .store a r i (paddmod (.load a r i) (pmulmod (powerPX D (D.P.m - 1 - j)) v (pv "r")) (pv "r"))

/-- The name of an identity's function. -/
def identityName (j : Nat) : String := idxName "q_identity_" j

/-- **The body of identity `j`**: the polynomial's value in `e`, then the fold. -/
def identityBody (j : Nat) (g : GateFn (Fr p)) : List PCode :=
  leavePC "identity" :: (gen D g.gate g.expr.strip 0 0).1 ++ [foldPC' D g.target j (pv (reg 0))]

/-- **The function of identity `j`** (Rust `identity_function`). -/
def identityPF (j : Nat) (g : GateFn (Fr p)) : PFn where
  pre := (identityNote D j g).map fun s => c' (note s)
  name := identityName j
  params := ["r"]
  rets := []
  body := identityBody D j g

/-! ### The table of products -/

/-- The products of entry `k`: the pairs `(i, j)` with `i + j = k`. -/
def pairsAt (nx ny k : Nat) : List (Nat × Nat) :=
  ((List.range nx).filter fun i => i ≤ k ∧ k - i < ny).map fun i => (i, k - i)

/-- **The body of the function for a table of products**: `t[k] := ∑ xs[i] · ys[j]` over
    `i + j = k`, for all `k`. The vectors have `nx` and `ny` limbs in the words `xs i` and `ys j`;
    entry `k` of the table is the word `msm[ts k]`. -/
def productBody (nx ny : Nat) (ts : Nat → Nat) (xs ys : Nat → RegionName × Nat) : List PCode :=
  barrierPC "t" [] (productName D nx ny) ["t", "xs", "ys"] :: loadR D "r" :: .let0 "s" ::
    (List.range (nx + ny - 1)).flatMap fun k =>
      let ps := pairsAt nx ny k
      let sum := dotPC (ps.map fun q => (wordPX "xs" q.1 (xs q.1).1 (xs q.1).2,
        wordPX "ys" q.2 (ys q.2).1 (ys q.2).2))
      prePC [c' s!"T[{k}] = {" + ".intercalate (ps.map fun q => s!"xs[{q.1}]*ys[{q.2}]")}"] sum ++
        [.store (if k = 0 then pv "t" else padd (pv "t") (pm (32 * k))) "msm" (ts k) (pv "s")]

/-! ### The helpers

The body in a definition is the one for no particular call: its annotations are not printed. -/

/-- **`sum_exprs`** for `n` terms. -/
def sumPF (n : Nat) : PFn where
  pre := []
  name := sumName D n
  params := ["coeffs", "exprs"]
  rets := ["s"]
  body := sumBody D (List.replicate n 0) fun i => ("msm", i)

/-- **`sum_exprs_by_degree`** for `n` terms. -/
def degreePF (n : Nat) : PFn where
  pre := []
  name := degreeName D n
  params := ["coeffs", "t"]
  rets := ["s"]
  body := degreeBody D (List.replicate n 0) id

/-- **`pair_wise_prod_by_degree`** for vectors of `n.1` and `n.2` limbs. -/
def productPF (n : Nat × Nat) : PFn where
  pre := []
  name := productName D n.1 n.2
  params := ["t", "xs", "ys"]
  rets := []
  body := productBody D n.1 n.2 id (fun i => ("msm", i)) fun i => ("msm", i)

/-- The comments `t` before the first function of a list. -/
def headed (t : List String) : List PFn → List PFn
  | [] => []
  | f :: fs => { f with pre := t.map .comment ++ f.pre } :: fs

/-- **The helpers that the gates call** (Rust `helper_functions`), each kind after its comment. -/
def helperPFs : List PFn :=
  headed ["sum_exprs(coeffs, exprs)   circuits/src/field/foreign/util.rs sum_exprs",
    "  Rust: exprs.zip(coeffs).map(|(v, b)| Constant(b) * v).fold(0, |acc, e| acc + e)",
    "  = sum_i coeffs[i] * exprs[i] over a VK coefficient run and a limb vector (memory pointers).",
    "  Zero coefficients are multiplied, not skipped (the Rust tree drops them; the value is the \
      same)."] ((sumSizes D).map (sumPF D)) ++
  headed ["sum_exprs_by_degree(coeffs, t)   sum_exprs over pair_wise_prod(xs, ys) after grouping \
      by i+j",
    "  = sum_t coeffs[t] * T[t], T = pair_wise_prod_by_degree(xs, ys); valid because the generator \
      checked",
    "  on the actual constants that the coefficient of xs[i]*ys[j] depends only on i+j \
      (coeffs[i+j])."] ((degreeSizes D).map (degreePF D)) ++
  headed ["pair_wise_prod_by_degree(t, xs, ys)   circuits/src/field/foreign/util.rs pair_wise_prod",
    "  pair_wise_prod(xs, ys) = [xs[i] * ys[j] for i, for j]; writes T[k] = sum_{i+j=k} xs[i] * \
      ys[j]",
    "  (every product once, summed by degree). Computed once per gate and pair of vectors."]
    ((productSizes D).map (productPF D))

/-! ### The other identities -/

/-- **The function of an argument**: its lines between the first check and the brace (Rust
    `family_function`). -/
def familyPF (name : String) (notes : List String) (body : List PCode) : PFn where
  pre := notes.map .comment
  name := name
  params := ["r"]
  rets := []
  body := leavePC "family" :: body

end

end Midfall.Gen.Direct
