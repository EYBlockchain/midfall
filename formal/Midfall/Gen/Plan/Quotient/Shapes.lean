import Midfall.Gen.Plan.Quotient.Affine

/-!
# Midfall.Gen.Plan.Quotient.Shapes: blocks of seven limbs in a list of terms

## Purpose
Foreign-field gates are sums over the seven limbs of one number, or over the products of the limbs
of two. The interpreter has blocks for three forms: a sum of seven scaled words, a word times such
a sum, and the forty-nine products of two vectors. This file finds these blocks in the flat form of
an expression (`Affine.lean`). Layer 3 (`Gen`) of SPEC §5.3;
`docs/quotient-compiler-inventory.md` §10.2, file 3.

A recogniser returns the block **and the terms that are left**. So what must be proved about it is
one equation, *the value of the terms is the value of the block plus the value of what is left*.

## Main definitions
* `Block`, `Block.den`: a block and its value.
* `block7`: seven grouped terms, or nothing.
* `findLin`, `findRow`, `findFactoredRow`, `findPair`: one block inside a longer list.
* `findBlock`, `findBlockF`: the first of them that succeeds, in Rust's order.
* `wholeLin`, `whole`, `wholeBlock`: the block is the whole list.
* `limbShape`: the whole expression is one block.
* `splitBlock`: one block, and an expression for the rest.
* `pow5Base`: the base of a fifth power.

## Main statements
None (definitions only).

## Proof strategy
Not applicable here; the proofs are in `Midfall/Proofs/Quotient/Shapes.lean`. How the shape of the
definitions serves them:
* `findLin`, `findRow` and `findPair` have one form: a test that takes the terms of the candidate
  and renames their keys, then the grouping. The renaming keeps the value of each term; the
  grouping keeps the sum; both are lemmas about lists.
* The test "seven coefficients that are not zero" stands for four tests of Rust, see `findLin` and
  `findRow`; the proof does not need any of them, only that the block has seven terms.
* The recognisers of a whole list for rows and pairs are the ones for a part, plus the test that
  nothing is left. Rust has separate functions, see `whole`.

## Assumptions
None.

## Not covered
Nothing of the Rust recognisers is left out. The instructions `bilin7_row` and `bilin7_pairwise`,
the pairwise group of `modarith7` and `pow5` are recognised, because this decides what else is
emitted, and refused by the end of the compiler (`Program.lean`): no circuit of the corpus and not
Nightfall uses them.

## References
`src/lowering/quotient_numerator/vm/mod.rs` of `proofs/solidity-verifier` at the pin `33281c58`:
2299-2311 (`quotient_expr_key`), 2608-2687 (`quotient_sum_expr`, `quotient_scaled_term_expr`,
`quotient_limb_shape`, `quotient_pow5_base`, `quotient_limb_subshape`), 2937-2990 (the factored
row), 3114-3446 (the recognisers), 3502-3527 (`limb7_base_candidates`, `limb7_index`). SPEC §7.4.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient

/-! ### Blocks -/

/-- **A block of limbs** (Rust `QuotientLimbShape`). -/
inductive Block (p : ℕ)
  /-- `Lin7`: seven scaled memory words. -/
  | lin (ts : Lin p Nat)
  /-- `Bilin7Row`: the word at `l` times seven scaled memory words. -/
  | row (l : Nat) (ts : Lin p Nat)
  /-- `Bilin7Pairwise`: the sum over `i, j < 7` of `cs[i+j]` times limb `i` from `l` times limb `j`
      from `r`. `cs` has thirteen entries. -/
  | pair (l r : Nat) (cs : List (Fr p))

/-- **The value of a block** when the word at address `q` is the scalar `v q`. Used by the
    statements about the passes, never by the generator. -/
def Block.den {p : ℕ} (v : Nat → Fr p) : Block p → Fr p
  | .lin ts => linDen v ts
  | .row l ts => v l * linDen v ts
  | .pair l r cs => ((List.range 7).map fun i => ((List.range 7).map fun j =>
      cs.getD (i + j) 0 * (v (l + 32 * i) * v (r + 32 * j))).sum).sum

/-- A block with the terms that are left. -/
abbrev Found (p : ℕ) := Block p × Terms p

section
variable {p : ℕ}

/-- **Seven grouped terms**: group by address, drop the zeros; if exactly seven addresses are left,
    the terms in increasing order of addresses. -/
def block7 (l : Lin p Nat) : Option (Lin p Nat) :=
  let g := tidy leAddr l
  if g.length = 7 then some g else none

/-! ### One block inside a longer list -/

/-- The addresses in a list of selected terms, in increasing order, each once. They are the
    candidates for the start of a limb vector, or for the common factor of a row. Rust collects them
    in a hash set and sorts them (`vm/mod.rs:3286-3287`, 3330-3340). -/
def candidates (l : List Nat) : List Nat := l.eraseDups.mergeSort leAddr

/-- **A linear block**: seven consecutive words with coefficients that are not zero, at the lowest
    address where there are seven (Rust `try_quotient_lin7_subshape`, `vm/mod.rs:3276-3322`). All
    terms in the seven words are used, also if two of them name the same word.

    Rust first keeps the addresses `b` for which all of `b`, …, `b + 192` occur. A block with seven
    addresses in this range has them all, so the test in `block7` does the same. -/
def findLin (ts : Terms p) : Option (Found p) :=
  (candidates ((ts.filterMap (pick memTerm)).map (·.2))).findSome? fun b =>
    let h := fun t => (pick memTerm t).filter fun u => decide (b ≤ u.2) && decide (u.2 < b + 224) &&
      decide ((u.2 - b) % 32 = 0)
    (block7 (ts.filterMap h)).map fun g => (.lin g, others h ts)

/-- A product of two words as a scaled word, when one of the two is the word at `x`: the other one
    is returned. The first of the two is tried first; this matters for a square only, and there it
    makes no difference. -/
def partner (x : Nat) (u : Fr p × (Nat × Nat)) : Option (Fr p × Nat) :=
  if u.2.1 = x then some (u.1, u.2.2)
  else if u.2.2 = x then some (u.1, u.2.1)
  else none

/-- **A row**: a common factor of products of two words, with seven different other factors whose
    coefficients are not zero; the lowest such address (Rust `try_quotient_bilin7_row_subshape`,
    `vm/mod.rs:3325-3372`). All products with the common factor are used. The other factors need not
    be consecutive words. -/
def findRow (ts : Terms p) : Option (Found p) :=
  (candidates ((ts.filterMap (pick memPair)).flatMap fun u => [u.2.1, u.2.2])).findSome? fun x =>
    let h := fun t => (pick memPair t).bind (partner x)
    (block7 (ts.filterMap h)).map fun g => (.row x g, others h ts)

/-- **All terms are scaled words, seven different ones** (Rust `try_quotient_lin7_shape`,
    `vm/mod.rs:3114-3137`). The words need not be consecutive. -/
def wholeLin (ts : Terms p) : Option (Lin p Nat) := (ts.mapM (pick memTerm)).bind block7

/-- The term `c·e` as a row, when it is a word times a sum of seven scaled words (Rust
    `quotient_factored_bilin7_row_shape`, `vm/mod.rs:2949-2990`). -/
def factoredRow (c : Fr p) (e : QExpr (Fr p)) : Option (Block p) :=
  match factors e with
  | some ⟨cs, [l], [s]⟩ => ((sumOnly s (c * cs.prod)).bind wholeLin).map (.row l)
  | _ => none

/-- **A row that is one term**: the first term that is a word times a sum of seven scaled words
    (Rust `try_quotient_factored_bilin7_row_subshape`, `vm/mod.rs:2937-2946`). -/
def findFactoredRow : Terms p → Option (Found p)
  | [] => none
  | t :: ts => match factoredRow t.1 t.2 with
    | some b => some (b, ts)
    | none => (findFactoredRow ts).map fun f => (f.1, t :: f.2)

/-- The number of the word at `q` in the vector of seven words from `b` (Rust `limb7_index`,
    `vm/mod.rs:3519-3527`). -/
def limbIndex (b q : Nat) : Option Nat :=
  if b ≤ q ∧ q < b + 224 ∧ (q - b) % 32 = 0 then some ((q - b) / 32) else none

/-- The place of a product of two words in the table of the products of the vectors from `l` and
    `r`: row and column; first as it is written, then with the factors exchanged. -/
def gridPos (l r : Nat) (q : Nat × Nat) : Option (Nat × Nat) :=
  match limbIndex l q.1, limbIndex r q.2 with
  | some i, some j => some (i, j)
  | _, _ => match limbIndex l q.2, limbIndex r q.1 with
    | some i, some j => some (i, j)
    | _, _ => none

/-- The thirteen coefficients of a full table `g` of 49 products, keyed by row and column, when the
    coefficient depends on the sum of row and column only. -/
def diagonals (g : Lin p (Nat × Nat)) : Option (List (Fr p)) :=
  let cs := (List.range 13).map fun k =>
    ((g.find? fun t => t.2.1 + t.2.2 = k).map (·.1)).getD 0
  if g.length = 49 ∧ g.all (fun t => decide (cs.getD (t.2.1 + t.2.2) 0 = t.1)) then some cs
  else none

/-- **The products of two limb vectors**: two starts of seven consecutive words such that all
    forty-nine products occur and the coefficients depend on the sum of the limb numbers only; the
    lowest pair of starts, in lexicographic order (Rust `try_quotient_bilin7_pairwise_subshape`,
    `vm/mod.rs:3375-3446`). All products of a limb of one with a limb of the other are used. -/
def findPair (ts : Terms p) : Option (Found p) :=
  let qs := candidates ((ts.filterMap (pick memPair)).flatMap fun u => [u.2.1, u.2.2])
  let starts := qs.filter fun b => (List.range 7).all fun i => qs.contains (b + 32 * i)
  starts.findSome? fun l => starts.findSome? fun r =>
    let h := fun t => (pick memPair t).bind fun u => (gridPos l r u.2).map fun k => (u.1, k)
    (diagonals (group (ts.filterMap h))).map fun cs => (.pair l r cs, others h ts)

/-- **The first block, for `modarith7`**: products of two vectors, then a row that is one term, then
    a row, then a linear block (Rust, one turn of the loop at `vm/mod.rs:2733-2796`). -/
def findBlockF (ts : Terms p) : Option (Found p) :=
  (findPair ts).or ((findFactoredRow ts).or ((findRow ts).or (findLin ts)))

/-- **The first block, for the separate limb instructions**: as `findBlockF`, without the row that
    is one term (Rust `quotient_limb_subshape`, `vm/mod.rs:2671-2673`). -/
def findBlock (ts : Terms p) : Option (Found p) :=
  (findPair ts).or ((findRow ts).or (findLin ts))

/-! ### The whole list is one block -/

/-- **A block that uses every term**, from a list of `n` terms.

    Rust has separate functions for the whole list, `try_quotient_bilin7_pairwise_shape`
    (`vm/mod.rs:3196-3273`, 49 terms) and `try_quotient_bilin7_row_shape` (3143-3187, 7 terms).
    They ask that every term is a product of two words that belongs to the candidate, and find the
    same block as the functions for a part: with exactly 49 (7) terms, a full table (seven different
    partners) leaves no term over. The candidates of the row are tried there in the order of the
    first term, here in increasing order; at most one of the two can succeed. -/
def whole (n : Nat) (find : Terms p → Option (Found p)) (ts : Terms p) :
    Option (Block p) :=
  if ts.length = n then
    match find ts with
    | some (b, []) => some b
    | _ => none
  else none

/-- The list of terms as one block: products of two vectors, then a row, then a linear block (Rust
    `vm/mod.rs:2638-2640`). -/
def wholeBlock (ts : Terms p) : Option (Block p) :=
  (whole 49 findPair ts).or ((whole 7 findRow ts).or ((wholeLin ts).map .lin))

end

/-- **The expression as one block** (Rust `quotient_limb_shape`, `vm/mod.rs:2625-2641`). -/
def limbShape {p : ℕ} (e : QExpr (Fr p)) : Option (Block p) := do
  let ts ← sumOnly e 1
  wholeBlock (nonzero ts)

/-! ### One block and the rest -/

/-- The expression `c·e`, or `e` when `c` is 1 (Rust `quotient_scaled_term_expr`,
    `vm/mod.rs:2613-2622`). -/
def scaleE {p : ℕ} (c : Fr p) (e : QExpr (Fr p)) : QExpr (Fr p) :=
  if c = 1 then e else .mul (.const c) e

/-- **An expression with the value of a constant and a list of terms**: `k + c₁·e₁ + c₂·e₂ + …`,
    nested to the left. The constant is there also when it is zero (Rust `vm/mod.rs:2680-2686`). -/
def rebuild {p : ℕ} (k : Fr p) (ts : Terms p) : QExpr (Fr p) :=
  ts.foldl (fun a t => .add a (scaleE t.1 t.2)) (.const k)

/-- **One block, and an expression for the rest** (Rust `quotient_limb_subshape`,
    `vm/mod.rs:2658-2687`). Nothing when the expression has at most seven terms and no constant, or
    when the rest would be empty. -/
def splitBlock {p : ℕ} (e : QExpr (Fr p)) : Option (Block p × QExpr (Fr p)) :=
  let k := (affine e 1).1
  let ts := nonzero (affine e 1).2
  if ts.length ≤ 7 ∧ k = 0 then none else
  match findBlock ts with
  | none => none
  | some (b, rest) => if rest.isEmpty ∧ k = 0 then none else some (b, rebuild k rest)

/-! ### Fifth power -/

/-- The factors of a product, in order; an expression that is not a product is one factor (Rust
    `collect_product_expr_factors`, `vm/mod.rs:2592-2605`). -/
def flatFactors {F : Type} : QExpr F → List (QExpr F)
  | .mul a b => flatFactors a ++ flatFactors b
  | e => [e]

/-- **Equal up to the order of the operands of sums and products** (Rust compares the texts
    `quotient_expr_key`, `vm/mod.rs:2299-2311`, in which the operands are sorted). -/
def sameE {F : Type} [DecidableEq F] : QExpr F → QExpr F → Bool
  | .const w, .const w' => decide (w = w')
  | .mem m, .mem m' => decide (m = m')
  | .neg a, .neg a' => sameE a a'
  | .add a b, .add a' b' => sameE a a' && sameE b b' || sameE a b' && sameE b a'
  | .mul a b, .mul a' b' => sameE a a' && sameE b b' || sameE a b' && sameE b a'
  | _, _ => false

/-- **The base of a fifth power**: the first of exactly five equal factors (Rust
    `quotient_pow5_base`, `vm/mod.rs:2644-2655`). -/
def pow5Base {F : Type} [DecidableEq F] (e : QExpr F) : Option (QExpr F) :=
  match flatFactors e with
  | [a, b, c, d, f] => if [b, c, d, f].all (sameE a) then some a else none
  | _ => none

end Midfall.Gen.Quotient
