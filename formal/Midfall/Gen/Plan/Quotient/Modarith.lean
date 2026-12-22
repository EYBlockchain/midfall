import Midfall.Gen.Plan.Quotient.Shapes

/-!
# Midfall.Gen.Plan.Quotient.Modarith: a whole gate as one `modarith7`

## Purpose
`modarith7` is the instruction for a gate of foreign-field or curve arithmetic: a condition word
times the sum of a constant, blocks of seven limbs, scaled words, and scaled products of two words.
This file decides whether an expression has this form and computes the operands, with scalars where
the instruction has positions in the constant table. Layer 3 (`Gen`) of SPEC §5.3;
`docs/quotient-compiler-inventory.md` §10.2, file 4.

## Main definitions
* `Fused`, `Fused.den`: the operands and their value.
* `condSplit`: the condition word and what it multiplies.
* `takeBlocks`: the greedy loop, block after block.
* `spread`, `spreadAll`: the terms that are left, as scaled words and scaled products.
* `Fused.accepted`: the test that decides whether the instruction is worth it.
* `fuseSum`, `fuse`: the recogniser.

## Main statements
None (definitions only).

## Proof strategy
Not applicable here; the proofs are in `Midfall/Proofs/Quotient/Modarith.lean`. How the shape of the
definitions serves them:
* `takeBlocks` returns the blocks **in one list**, in the order found, and what is left. Its
  correctness is one equation, kept by every turn: *blocks + rest = the terms at the start*. The
  three lists of the instruction are read off afterwards (`Fused.lin`, `rows`, `pairs`).
* The bound of the loop is the number of terms. Reaching it is not an error and needs no proof: the
  equation holds for every bound.
* `spread` does not group. Grouping, dropping zeros and sorting is done once at the end, with the
  lemmas of `Affine.lean`.
* The acceptance test is a separate Boolean. Correctness of the value does not depend on it, only
  the choice of instruction does.

## Assumptions
None.

## Example
`q·(3·a·b + a·(b + 2·c) + d)` has the condition `q`, no block, the word term `1·d` and the product
terms `4·a·b` and `2·a·c`. It is accepted: a condition, a product, and three components.

## References
`src/lowering/quotient_numerator/vm/mod.rs` of `proofs/solidity-verifier` at the pin `33281c58`:
2691-2858 (`quotient_modarith7_shape`, `quotient_condition_factor`,
`quotient_modarith7_affine_shape`), 2886-2934 (`add_factored_affine_product_terms`). SPEC §7.4.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient

/-- **The operands of `modarith7`**, with scalars in the place of table positions (Rust
    `QuotientModarith7Shape`). -/
structure Fused (p : ℕ) where
  /-- The address of the condition word, if there is one. -/
  cond : Option Nat
  /-- The constant. -/
  seed : Fr p
  /-- The limb blocks, in the order in which they were found. -/
  blocks : List (Block p)
  /-- The scaled words, in increasing order of addresses, none with coefficient zero. -/
  mems : Lin p Nat
  /-- The scaled products of two words, in increasing order, none with coefficient zero. -/
  prods : Lin p (Nat × Nat)

section
variable {p : ℕ}

/-- **The value** when the word at address `q` is the scalar `v q`. Used by the statements about the
    passes, never by the generator. -/
def Fused.den (v : Nat → Fr p) (m : Fused p) : Fr p :=
  m.cond.elim 1 v * (m.seed + (m.blocks.map (Block.den v)).sum + linDen v m.mems +
    linDen (fun q => v q.1 * v q.2) m.prods)

/-- The linear blocks, in order. -/
def Fused.lin (m : Fused p) : List (Lin p Nat) :=
  m.blocks.filterMap fun | .lin ts => some ts | _ => none

/-- The rows, in order. -/
def Fused.rows (m : Fused p) : List (Nat × Lin p Nat) :=
  m.blocks.filterMap fun | .row l ts => some (l, ts) | _ => none

/-- The products of two vectors, in order. -/
def Fused.pairs (m : Fused p) : List (Nat × Nat × List (Fr p)) :=
  m.blocks.filterMap fun | .pair l r cs => some (l, r, cs) | _ => none

/-! ### The parts -/

/-- **The condition word**: for a product with a scaled word on the left, else on the right, the
    address of the word, and the other factor with the scale put on it (Rust
    `quotient_condition_factor`, `vm/mod.rs:2702-2714`). -/
def condSplit : QExpr (Fr p) → Option (Nat × QExpr (Fr p))
  | .mul a b =>
      match memTerm a, memTerm b with
      | some (c, q), _ => some (q, scaleE c b)
      | none, some (c, q) => some (q, scaleE c a)
      | none, none => none
  | _ => none

/-- **The greedy loop**: find the first block, remove its terms, start again, at most `n` times. The
    blocks found, and the terms left (Rust `vm/mod.rs:2733-2788`). Every block uses at least one
    term, so with `n` the number of terms it ends because no block is found. -/
def takeBlocks : Nat → Terms p → List (Block p) × Terms p
  | 0, ts => ([], ts)
  | n + 1, ts =>
    match findBlockF ts with
    | none => ([], ts)
    | some (b, rest) =>
      let r := takeBlocks n rest
      (b :: r.1, r.2)

/-- Two addresses in increasing order: a product is the same for both orders. -/
def ordered (a b : Nat) : Nat × Nat := if a ≤ b then (a, b) else (b, a)

/-- **A term that is left, as scaled words and scaled products** (Rust `vm/mod.rs:2797-2814` with
    `add_factored_affine_product_terms`, 2886-2934): a scaled word; a scaled product of two words;
    or a word times a sum of scaled words and a constant, multiplied out. None for any other
    term.

    Rust leaves out the word term of the last form when the inner constant is zero. Here it is there
    with coefficient zero; it is dropped with the others (`tidy`). -/
def spread (c : Fr p) (e : QExpr (Fr p)) : Option (Lin p Nat × Lin p (Nat × Nat)) :=
  match factors e with
  | some ⟨xs, [q], []⟩ => some ([(c * xs.prod, q)], [])
  | some ⟨xs, [q, r], []⟩ => some ([], [(c * xs.prod, ordered q r)])
  | some ⟨xs, [l], [s]⟩ =>
      ((affine s 1).2.mapM (pick memTerm)).map fun us =>
        ([(c * xs.prod * (affine s 1).1, l)],
          us.map fun u => (c * xs.prod * u.1, ordered l u.2))
  | _ => none

/-- All terms that are left, each by `spread`, in order. -/
def spreadAll (ts : Terms p) : Option (Lin p Nat × Lin p (Nat × Nat)) := do
  let xs ← ts.mapM fun t => spread t.1 t.2
  some (xs.flatMap (·.1), xs.flatMap (·.2))

/-! ### The recogniser -/

/-- **Is the instruction worth it?** (Rust `vm/mod.rs:2819-2842`.) There must be a limb block, or a
    condition and a product; and at least two components, except that one block is enough under a
    condition. A component is a block, a word, a product, or a constant that is not zero. Each count
    must fit one byte. -/
def Fused.accepted (m : Fused p) : Bool :=
  let n := m.blocks.length + m.mems.length + m.prods.length + (if m.seed = 0 then 0 else 1)
  decide (m.lin.length ≤ 255) && decide (m.rows.length ≤ 255) && decide (m.pairs.length ≤ 255) &&
  decide (m.mems.length ≤ 255) && decide (m.prods.length ≤ 255) &&
  (!m.blocks.isEmpty || (m.cond.isSome && !m.prods.isEmpty && decide (2 ≤ n))) &&
  (m.cond.isSome || decide (2 ≤ n))

/-- **`e`, under the condition `cond`, as the operands of `modarith7`** (Rust
    `quotient_modarith7_affine_shape`, `vm/mod.rs:2718-2858`). -/
def fuseSum (cond : Option Nat) (e : QExpr (Fr p)) : Option (Fused p) := do
  let ts := nonzero (affine e 1).2
  let found := takeBlocks ts.length ts
  let (ms, ps) ← spreadAll found.2
  let m : Fused p := ⟨cond, (affine e 1).1, found.1, tidy leAddr ms, tidy lePair ps⟩
  if m.accepted then some m else none

/-- **The expression as the operands of `modarith7`** (Rust `quotient_modarith7_shape`,
    `vm/mod.rs:2691-2698`): with the condition split off if that works, else without. -/
def fuse (e : QExpr (Fr p)) : Option (Fused p) :=
  ((condSplit e).bind fun c => fuseSum (some c.1) c.2).or (fuseSum none e)

end

end Midfall.Gen.Quotient
