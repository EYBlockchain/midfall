import Midfall.Gen.Plan.Quotient.Expr
import Midfall.Reference.Common.Curve

/-!
# Midfall.Gen.Plan.Quotient.Affine: an expression as a constant and a list of scaled terms

## Purpose
The recognisers of fused instructions do not look at the expression tree but at a flat form of it: a
constant and a list of (coefficient, term), in the order in which the terms stand in the tree
(SPEC §7.4; `docs/quotient-compiler-inventory.md` §10.2, file 2). This file computes it, and has the
operations on such lists that the recognisers share: grouping terms with the same key, dropping zero
coefficients, sorting, and splitting a list into the terms of one form and the others. Layer 3
(`Gen`) of SPEC §5.3.

The order of the list is not a detail: the first shape found in it decides which instruction is
emitted. So the order is Rust's everywhere.

## Main definitions
* `Lin`, `Terms`, `linDen`: linear combinations, and their value.
* `walk`: the flattening of a tree. `affine`: the constants are added up. `sumOnly`: nonzero
  constants are refused.
* `addTerm`, `group`, `nonzero`, `sortKeys`, `tidy`: normal form of a combination of memory words.
* `Factors`, `factors`: a product as constants, memory words and sums.
* `memTerm`, `memPair`: a term that is a scaled word, a scaled product of two words.
* `pick`: one term by its form. `others`: the terms that a test does not take.

## Main statements
None (definitions only).

## Proof strategy
Not applicable here; the proofs are in `Midfall/Proofs/Quotient/Affine.lean`. How the shape of the
definitions serves them:
* there is **one value function**, `linDen`, for the list of terms, for grouped memory words, for
  grouped products and for the terms of a limb block; they differ in the keys' values only;
* `group`, `nonzero` and `sortKeys` keep `linDen` for *any* values of the keys, so one lemma each
  serves all recognisers;
* `walk` is total and returns all constants, so the two Rust walks, which differ in what they do
  with a constant, have one correctness lemma: *the coefficient times the value is the sum of the
  constants plus the value of the terms*;
* `factors` is the only function that looks into products;
* a recogniser splits the list of terms with one test: the terms it takes (`List.filterMap`), and
  the `others`. There are no indices, so nothing has to be shown about them.

## Assumptions
None.

## Not covered
Rust's constants are words, and these passes fail on a word that is not below the field's order
(`quotient_fq_from_u256`, `vm/mod.rs:3533-3537`). Here constants are scalars (`QExpr`), so there is
no such case.

## Example
`3·(a + b) + (-(c)·5 + 7)` gives the constant 7 and the terms `(3, a)`, `(3, b)`, `(-5, c)`.

## References
`src/lowering/quotient_numerator/vm/mod.rs` of `proofs/solidity-verifier` at the pin `33281c58`:
2574-2605 (`collect_product_leaves`, `collect_product_expr_factors`), 2861-2882
(`remove_quotient_terms`, `add_grouped_product_coeff`), 3014-3107 (`collect_quotient_affine_terms`,
`collect_quotient_sum_terms`), 3449-3499 (`quotient_mem_term`, `quotient_product_mem_pair`,
`quotient_product_mem_factors`, `add_grouped_limb_coeff`). SPEC §7.4.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient
/-! ### Linear combinations -/

/-- **A linear combination** of things of type `κ`: (coefficient, key) pairs, in order. The keys are
    expressions (the terms of a flattened sum), addresses (scaled memory words), or pairs of
    addresses (scaled products of two words). Rust writes the grouped forms with the key first; here
    the coefficient is always first. -/
abbrev Lin (p : ℕ) (κ : Type) := List (Fr p × κ)

/-- **The terms of a flattened sum**: (coefficient, expression), in tree order. -/
abbrev Terms (p : ℕ) := Lin p (QExpr (Fr p))

/-- **The value of a linear combination** when the key `k` has the value `v k`. Used by the
    statements about the passes, never by the generator. -/
def linDen {p : ℕ} {κ : Type} (v : κ → Fr p) (l : Lin p κ) : Fr p :=
  (l.map fun t => t.1 * v t.2).sum

section
variable {p : ℕ} {κ : Type}

/-- **Add a term to a grouped combination**: to the coefficient of its key if the key is there, else
    at the end (Rust `add_grouped_limb_coeff`, `vm/mod.rs:3493-3499`, and
    `add_grouped_product_coeff`, 2872-2882, without the ordering of the pair). -/
def addTerm [DecidableEq κ] (c : Fr p) (k : κ) : Lin p κ → Lin p κ
  | [] => [(c, k)]
  | (c', k') :: l => if k' = k then (c' + c, k') :: l else (c', k') :: addTerm c k l

/-- Group a combination: each key once, in the order of first appearance, with the sum of its
    coefficients. -/
def group [DecidableEq κ] (l : Lin p κ) : Lin p κ :=
  l.foldl (fun g t => addTerm t.1 t.2 g) []

/-- Drop the terms whose coefficient is zero (Rust `retain(|(coeff, _)| *coeff != Fq::ZERO)`). -/
def nonzero (l : Lin p κ) : Lin p κ := l.filter fun t => t.1 ≠ 0

/-- Sort by key (Rust `sort_by_key`). The keys of a grouped combination are distinct, so the order
    is determined. -/
def sortKeys (le : κ → κ → Bool) (l : Lin p κ) : Lin p κ := l.mergeSort fun s t => le s.2 t.2

/-- **The normal form**: group by key, drop the zeros, sort. -/
def tidy [DecidableEq κ] (le : κ → κ → Bool) (l : Lin p κ) : Lin p κ :=
  sortKeys le (nonzero (group l))

/-- The order of addresses. -/
def leAddr (a b : Nat) : Bool := decide (a ≤ b)

/-- The lexicographic order of pairs of addresses. -/
def lePair (a b : Nat × Nat) : Bool := decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 ≤ b.2))

end

/-! ### Flattening a sum -/

/-- The scalar of a constant expression. -/
def constOf {F : Type} : QExpr F → Option F
  | .const w => some w
  | _ => none

/-- **Flatten the sum `c·e`**: its constants and its terms, both in tree order. Sums are opened, a
    negation changes the sign of the coefficient, a product with a constant on one side puts it into
    the coefficient, and every other expression is a term. A part whose coefficient is zero is
    skipped without looking at it.

    Rust has this walk twice: `collect_quotient_affine_terms` (`vm/mod.rs:3014-3058`) and
    `collect_quotient_sum_terms` (3065-3107). They differ only in what they do with a constant, see
    `affine` and `sumOnly`; here the constants are returned. -/
def walk {p : ℕ} : QExpr (Fr p) → Fr p → List (Fr p) × Terms p
  | e, c =>
    if c = 0 then ([], []) else
    match e with
    | .add a b =>
        let x := walk a c
        let y := walk b c
        (x.1 ++ y.1, x.2 ++ y.2)
    | .neg a => walk a (-c)
    | .mul a b =>
        match constOf a, constOf b with
        | some w, _ => walk b (c * w)
        | none, some w => walk a (c * w)
        | none, none => ([], [(c, .mul a b)])
    | .const w => ([c * w], [])
    | .mem m => ([], [(c, .mem m)])

/-- **The flat form of `c·e`**: constant and terms (Rust `collect_quotient_affine_terms`,
    `vm/mod.rs:3014-3058`). -/
def affine {p : ℕ} (e : QExpr (Fr p)) (c : Fr p) : Fr p × Terms p :=
  ((walk e c).1.sum, (walk e c).2)

/-- **The terms of `c·e` when it has no constant**: none as soon as one constant is not zero, also
    if the constants cancel (Rust `collect_quotient_sum_terms`, `vm/mod.rs:3065-3107`). -/
def sumOnly {p : ℕ} (e : QExpr (Fr p)) (c : Fr p) : Option (Terms p) :=
  if (walk e c).1.all (· = 0) then some (walk e c).2 else none

/-! ### Products -/

/-- **A product taken apart**: the constants, the memory words at `mems`, and the sums `sums`, each
    in tree order. -/
structure Factors (p : ℕ) where
  /-- The constants. -/
  consts : List (Fr p)
  /-- The addresses of the memory words. -/
  mems : List Nat
  /-- The factors that are sums or negations, unopened. -/
  sums : List (QExpr (Fr p))

/-- **The factors of an expression.** None when a memory operand cannot be named by a two-byte
    address (an address above `0xffff`, or a symbol).

    Rust has two walks over products: `collect_product_leaves` with
    `quotient_product_mem_factors` (`vm/mod.rs:2574-2589`, 3473-3490), which refuses sums, and
    `collect_product_expr_factors` (2592-2605), which keeps them. Both are this one: the first is
    the case `sums = []`. -/
def factors {p : ℕ} : QExpr (Fr p) → Option (Factors p)
  | .const c => some ⟨[c], [], []⟩
  | .mem (.lit q) => if q ≤ 65535 then some ⟨[], [q], []⟩ else none
  | .mem (.token _) => none
  | .mul a b => do
      let x ← factors a
      let y ← factors b
      some ⟨x.consts ++ y.consts, x.mems ++ y.mems, x.sums ++ y.sums⟩
  | .add a b => some ⟨[], [], [.add a b]⟩
  | .neg a => some ⟨[], [], [.neg a]⟩

/-- The expression as (coefficient, address), if it is a scaled memory word (Rust
    `quotient_mem_term`, `vm/mod.rs:3449-3456`). -/
def memTerm {p : ℕ} (e : QExpr (Fr p)) : Option (Fr p × Nat) :=
  match factors e with
  | some ⟨cs, [q], []⟩ => some (cs.prod, q)
  | _ => none

/-- The expression as (coefficient, two addresses), if it is a scaled product of two memory words
    (Rust `quotient_product_mem_pair`, `vm/mod.rs:3460-3467`). -/
def memPair {p : ℕ} (e : QExpr (Fr p)) : Option (Fr p × (Nat × Nat)) :=
  match factors e with
  | some ⟨cs, [l, r], []⟩ => some (cs.prod, (l, r))
  | _ => none

/-! ### Terms of one form -/

section
variable {p : ℕ} {κ : Type}

/-- **A term by its form**: `f` recognises the form and gives a coefficient and a key; the
    coefficient of the term is multiplied into it. -/
def pick (f : QExpr (Fr p) → Option (Fr p × κ)) (t : Fr p × QExpr (Fr p)) : Option (Fr p × κ) :=
  (f t.2).map fun u => (t.1 * u.1, u.2)

/-- **The terms that the test `h` does not take** (what is left after Rust
    `remove_quotient_terms`, `vm/mod.rs:2861-2869`). Those it takes are `ts.filterMap h`. -/
def others (h : Fr p × QExpr (Fr p) → Option (Fr p × κ)) (ts : Terms p) : Terms p :=
  ts.filter fun t => (h t).isNone

end

end Midfall.Gen.Quotient
