import Midfall.Ir.Blocks.Opening
import Midfall.Ir.Blocks.Regions

/-!
# Midfall.Ir.Blocks.Opening.FEval: the evaluation of `f` in the multi-open argument

## Purpose
The opening's sub-block 8: from the prover's evaluations `q_s(x3)` and the batched evaluations at
the rotation points, the value `f(x3)`. For each point set `s`, with points `p_j`, evaluations
`e_j` and proof evaluation `q`, the block adds the term `(q - R(x3)) / Π_j (x3 - p_j)`, where `R`
is the polynomial of least degree with `R(p_j) = e_j`; the terms are combined by Horner's rule in
the challenge `x2`, from the last set to the first. It is written once, as decorated code
(`PCode`) that is printed and proved about, for every list of point sets. Layer 2 (`Ir`) of
SPEC §5.3. The meaning is in `Midfall.Proofs.Algebra.Meaning.FEval`.

## Main definitions
* `FEvalPlan`: what the block is generated from: the point sets as rotation indices, and the
  addresses. `rotIndices`: the index of each rotation, as the generator computes it.
* `fEvalPC P s`: the sub-block `{ … }`, and `fEvalBodyPC P s`, its statements without the braces.
  It uses `P.sets.length` precompile call sites, from `s`: one call of `scalar_inv` per set, the
  last set first.
* Its parts: `fHeadPC` (the variables of the whole block), `setsPC` (the sets, last first),
  `setPC` (one set), and for a set of two points or more `dxPC`, `lbasisPC`, `prefixPC`, `backPC`,
  `denPC`, `termsPC`; for a set of one point `onePC`.
* The names it declares: `rotV`, `dxV`, `lbV`, `bpV`, `dxiV`, `lbiV`, `termV` (built with
  `idxName`), and `inV`, `invV`, the names of the shared inversion's inputs and results.

For a set of two points (rotation indices 2 and 3), whose evaluations start at word 3, `setPC`
prints

```
// --- set 2 (cardinality 2) ---
{
let dx_0 := addmod(x3, sub(r, rot_pt_2), r)
let dx_1 := addmod(x3, sub(r, rot_pt_3), r)
let lbasis_0 := 1
lbasis_0 := mulmod(lbasis_0, addmod(rot_pt_2, sub(r, rot_pt_3), r), r)
let lbasis_1 := 1
lbasis_1 := mulmod(lbasis_1, addmod(rot_pt_3, sub(r, rot_pt_2), r), r)
let bp_0 := dx_0
let bp_1 := mulmod(bp_0, dx_1, r)
let bp_2 := mulmod(bp_1, lbasis_0, r)
let bp_3 := mulmod(bp_2, lbasis_1, r)
let bq := scalar_inv(bp_3)
let lbasis_inv_1 := mulmod(bq, bp_2, r)
bq := mulmod(bq, lbasis_1, r)
let lbasis_inv_0 := mulmod(bq, bp_1, r)
bq := mulmod(bq, lbasis_0, r)
let dx_inv_1 := mulmod(bq, bp_0, r)
bq := mulmod(bq, dx_1, r)
let dx_inv_0 := bq
let den_inv := dx_inv_0
den_inv := mulmod(den_inv, dx_inv_1, r)
let eval := mulmod(calldataload(add(Q_EVAL_CPTR, 0x40)), den_inv, r)
let term_0 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0x60)), dx_inv_0, r), lbasis_inv_0, r)
eval := addmod(eval, sub(r, term_0), r)
let term_1 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0x80)), dx_inv_1, r), lbasis_inv_1, r)
eval := addmod(eval, sub(r, term_1), r)
f_eval := addmod(mulmod(f_eval, x2, r), eval, r)
}
```

In words: `dx_j = x3 - p_j`; `lbasis_j = Π_{k≠j} (p_j - p_k)`; `bp_i` are the prefix products of
`dx_0 … dx_{m-1}, lbasis_0 … lbasis_{m-1}`; one inversion of the last prefix product, walked back,
gives every inverse; `eval = q / Π_j dx_j - Σ_j e_j / (dx_j · lbasis_j)`.

| Slot | Use | Meaning |
| --- | --- | --- |
| `data` at `X2_MPTR`, `X3_MPTR` | read | the challenges `x2`, `x3` |
| `data` at `Q_EVAL_CPTR_MPTR` | read | where the proof's evaluations are in calldata |
| `data` from `ROT_POINTS_MPTR` | read, `nRot` words | the rotation points |
| `data` from `Q_EVAL_SET_MPTR` | read | the evaluations at the points, set after set |
| `data` at `F_EVAL_MPTR` | written | `f(x3)` |
| `fr[0 … 5]` | written | the frame of `scalar_inv` |

Calldata words `Q_EVAL_CPTR + 32 s` are read, one per set. No loop.

**Layout of the text.** Rust pushes the lines of a set's block at the indentation of its brace
(`mod.rs:1352`, "local block"), where the printer (`Midfall.Gen.Print`) indents a nested block by
four. No decoration says "do not indent"; the test prints the inner blocks itself
(`test/nightfall/FEvalPieces.lean`, `flushLines`).

## Main statements
* `setsPC_nil`, `setsPC_cons`: the recursion over the sets (`rfl`).

## Proof strategy
Not applicable.

## Assumptions
None. **Precondition**: every set has a point. Rust panics on an empty set (`batch_inputs[0]`,
`mod.rs:1447`); this builder would print names that are not declared, which the check rejects.

## Not covered
Nothing of the Rust emitter's block: both of its branches (one point, several points) are here.

## References
Rust `proofs/solidity-verifier/src/lowering/kzg/mod.rs:1285-1511` ("Block 4"); deployed contract
lines 3022–3183; SPEC §8 (the multi-open family); PLAN §7.1 (trial T2).
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- **What the block is generated from.** The addresses are the values of the Solidity constants
    named in the comments. -/
structure FEvalPlan where
  /-- `CHALLENGE_MPTR`: where the region `data` starts. -/
  dataA : Nat
  /-- `X2_MPTR`. -/
  x2A : Nat
  /-- `X3_MPTR`. -/
  x3A : Nat
  /-- `Q_EVAL_CPTR_MPTR`: the word that holds the calldata position of the proof's evaluations. -/
  qCptrA : Nat
  /-- `ROT_POINTS_MPTR`: the first rotation point. -/
  rotA : Nat
  /-- `Q_EVAL_SET_MPTR`: the first evaluation. -/
  evalsA : Nat
  /-- `F_EVAL_MPTR`. -/
  fEvalA : Nat
  /-- The number of distinct rotations (`distinct_rotations.len()`, `mod.rs:841`). -/
  nRot : Nat
  /-- The point sets (`sets.point_sets`, `mod.rs:292`), smallest first; a point is given by the
      index of its rotation among the distinct rotations (`rotIndices`). -/
  sets : List (List Nat)
  /-- The address of `scalar_inv`'s frame (`scalar_inv_scratch_mptr`, `memory.rs:437`), which is
      printed in the helper, not in this block. -/
  siA : Nat := 0x2600

/-- The point sets as rotation indices: `rot_pt_ref` (`mod.rs:1328-1334`) looks each rotation up
    in the sorted list of distinct rotations. A rotation that is not in the list, where Rust
    panics, gets the list's length, an index no variable is declared for. -/
def rotIndices (distinct : List Int) (sets : List (List Int)) : List (List Nat) :=
  sets.map fun s => s.map fun r => distinct.idxOf r

/-! ### Names -/

/-- `rot_pt_i`: rotation point `i`. -/
abbrev rotV (i : Nat) : String := idxName "rot_pt_" i
/-- `dx_j`: `x3 - p_j`. -/
abbrev dxV (j : Nat) : String := idxName "dx_" j
/-- `lbasis_j`: `Π_{k≠j} (p_j - p_k)`. -/
abbrev lbV (j : Nat) : String := idxName "lbasis_" j
/-- `bp_i`: the product of the inversion's inputs `0 … i`. -/
abbrev bpV (i : Nat) : String := idxName "bp_" i
/-- `dx_inv_j`: the inverse of `dx_j`. -/
abbrev dxiV (j : Nat) : String := idxName "dx_inv_" j
/-- `lbasis_inv_j`: the inverse of `lbasis_j`. -/
abbrev lbiV (j : Nat) : String := idxName "lbasis_inv_" j
/-- `term_j`: the share of point `j` in the interpolation. -/
abbrev termV (j : Nat) : String := idxName "term_" j

/-- Input `i` of the shared inversion of a set of `m` points: `dx_0 … dx_{m-1}`, then
    `lbasis_0 … lbasis_{m-1}` (`batch_inputs`, `mod.rs:1432-1438`). -/
def inV (m i : Nat) : String := if i < m then dxV i else lbV (i - m)

/-- The inverse of input `i` (`inv_name`, `mod.rs:1466-1472`). -/
def invV (m i : Nat) : String := if i < m then dxiV i else lbiV (i - m)

/-! ### The builder -/

/-- `mulmod(a, b, r)`. -/
abbrev pmulr (a b : PExpr) : PExpr := pmulmod a b (pv "r")

/-- `addmod(a, sub(r, b), r)`: the difference `a - b` modulo `r`, for `b ≤ r`. -/
abbrev psubr (a b : PExpr) : PExpr := .op3 .addmod a (.op2 .sub (pv "r") b) (pv "r")

/-- The proof's evaluation of set `s`: `calldataload(add(Q_EVAL_CPTR, 32 s))`. -/
abbrev proofEvalP (s : Nat) : PExpr := .cd (padd (pv "Q_EVAL_CPTR") (pm (32 * s)))

/-- Evaluation `k`, counted over all sets: `mload(add(Q_EVAL_SET_MPTR, 32 k))`. -/
abbrev setEvalP (P : FEvalPlan) (k : Nat) : PExpr :=
  .load (padd (pn "Q_EVAL_SET_MPTR" P.evalsA) (pm (32 * k))) "data" (dataIx P.dataA P.evalsA + k)

/-- `name := mload(…)` for a word of `data` at the constant `c`, of value `a`. -/
abbrev dataP (P : FEvalPlan) (c : String) (a : Nat) : PExpr :=
  .load (pn c a) "data" (dataIx P.dataA a)

/-- The Horner step `f_eval := addmod(mulmod(f_eval, x2, r), eval, r)`. -/
def hornerPC : PCode :=
  .assign "f_eval" (.op3 .addmod (pmulr (pv "f_eval") (pv "x2")) (pv "eval") (pv "r"))

/-- The differences `let dx_j := addmod(x3, sub(r, p_j), r)` (`mod.rs:1408-1411`). `ix` lists the
    set's rotation indices, here and below. -/
def dxPC (ix : List Nat) : List PCode :=
  (List.range ix.length).map fun j => .letE (dxV j) (psubr (pv "x3") (pv (rotV (ix.getD j 0))))

/-- The factors of `lbasis_j`, one assignment per other point `k` (`mod.rs:1419-1427`). -/
def lbasisStepsPC (ix : List Nat) (j : Nat) : List PCode :=
  ((List.range ix.length).filter (· ≠ j)).map fun k =>
    .assign (lbV j) (pmulr (pv (lbV j)) (psubr (pv (rotV (ix.getD j 0))) (pv (rotV (ix.getD k 0)))))

/-- The basis denominators `lbasis_j = Π_{k≠j} (p_j - p_k)` (`mod.rs:1413-1428`). -/
def lbasisPC (ix : List Nat) : List PCode :=
  (List.range ix.length).flatMap fun j => .letE (lbV j) (pd 1) :: lbasisStepsPC ix j

/-- The prefix products of the `2m` inputs (`mod.rs:1447-1454`). -/
def prefixPC (m : Nat) : List PCode :=
  .letE (bpV 0) (pv (inV m 0)) ::
    (List.range (2 * m - 1)).map fun i =>
      .letE (bpV (i + 1)) (pmulr (pv (bpV i)) (pv (inV m (i + 1))))

/-- One step back: the inverse of input `i + 1`, then `bq` without that input
    (`mod.rs:1474-1479`). -/
def backStepPC (m i : Nat) : List PCode :=
  [.letE (invV m (i + 1)) (pmulr (pv "bq") (pv (bpV i))),
   .assign "bq" (pmulr (pv "bq") (pv (inV m (i + 1))))]

/-- The walk back, from the last input to the first (`mod.rs:1473-1481`). -/
def backPC (m : Nat) : List PCode :=
  (List.range (2 * m - 1)).reverse.flatMap (backStepPC m) ++ [.letE (invV m 0) (pv "bq")]

/-- `den_inv = Π_j dx_inv_j` (`mod.rs:1484-1487`). -/
def denPC (m : Nat) : List PCode :=
  .letE "den_inv" (pv (dxiV 0)) ::
    (List.range (m - 1)).map fun j => .assign "den_inv" (pmulr (pv "den_inv") (pv (dxiV (j + 1))))

/-- Point `j`'s term, subtracted from `eval`; its evaluation is number `off + j`
    (`mod.rs:1495-1504`). -/
def termPC (P : FEvalPlan) (off j : Nat) : List PCode :=
  [.letE (termV j) (pmulr (pmulr (setEvalP P (off + j)) (pv (dxiV j))) (pv (lbiV j))),
   .assign "eval" (psubr (pv "eval") (pv (termV j)))]

/-- `eval = q · den_inv - Σ_j term_j` (`mod.rs:1494-1504`). -/
def termsPC (P : FEvalPlan) (s off m : Nat) : List PCode :=
  .letE "eval" (pmulr (proofEvalP s) (pv "den_inv")) :: (List.range m).flatMap (termPC P off)

/-- The block of a set of one point, of rotation index `i` (`mod.rs:1361-1373`):
    `eval = (q - e) / (x3 - p)`. -/
def onePC (P : FEvalPlan) (s off site i : Nat) : List PCode :=
  [.letE "dx0" (psubr (pv "x3") (pv (rotV i))),
   siCallPC "dx0_inv" "dx0" site P.siA,
   .letE "eval" (pmulr (psubr (proofEvalP s) (setEvalP P off)) (pv "dx0_inv")),
   hornerPC]

/-- The block of a set of two points or more (`mod.rs:1408-1506`). -/
def manyPC (P : FEvalPlan) (s off site : Nat) (ix : List Nat) : List PCode :=
  dxPC ix ++ lbasisPC ix ++ prefixPC ix.length ++
    [siCallPC "bq" (bpV (2 * ix.length - 1)) site P.siA] ++
    backPC ix.length ++ denPC ix.length ++ termsPC P s off ix.length ++ [hornerPC]

/-- **One set**: number `s`, whose evaluations start at number `off`; its call of `scalar_inv` is
    call site `site`. A set of one point has a shorter form. -/
def setPC (P : FEvalPlan) (s off site : Nat) (ix : List Nat) : PCode :=
  .pre [c' s!"--- set {s} (cardinality {ix.length}) ---"]
    (.flush (.block
      (if ix.length = 1 then onePC P s off site (ix.getD 0 0) else manyPC P s off site ix)))

/-- **The sets, the last one first** (`for set_idx in (0..n_sets).rev()`, `mod.rs:1336`): the list
    starts with set `s`, whose evaluations start at number `off` (`set_eval_offset_words`, the
    sizes of the sets before it, `mod.rs:1347`). Call sites from `site`, in program order, so the
    first set of the list has the last one. -/
def setsPC (P : FEvalPlan) (s off site : Nat) : List (List Nat) → List PCode
  | [] => []
  | ix :: rest => setsPC P (s + 1) (off + ix.length) site rest ++
      [setPC P s off (site + rest.length) ix]

/-- The variables of the whole block (`mod.rs:1312-1325`): the challenges, the result, the calldata
    position, and every rotation point. -/
def fHeadPC (P : FEvalPlan) : List PCode :=
  [.pre [c' s!"f_eval via Horner over {P.sets.length} reversed set(s)"]
     (.letE "x2" (dataP P "X2_MPTR" P.x2A)),
   .letE "x3" (dataP P "X3_MPTR" P.x3A),
   .letE "f_eval" (pd 0),
   .letE "Q_EVAL_CPTR" (dataP P "Q_EVAL_CPTR_MPTR" P.qCptrA)] ++
  (List.range P.nRot).map fun i =>
    .letE (rotV i) (.load (padd (pn "ROT_POINTS_MPTR" P.rotA) (pm (32 * i))) "data"
      (dataIx P.dataA P.rotA + i))

/-- **The statements of the sub-block**: the variables, the sets, and
    `mstore(F_EVAL_MPTR, f_eval)`. They use `P.sets.length` call sites, from `site`. -/
def fEvalBodyPC (P : FEvalPlan) (site : Nat) : List PCode :=
  fHeadPC P ++ setsPC P 0 0 site P.sets ++
    [.store (pn "F_EVAL_MPTR" P.fEvalA) "data" (dataIx P.dataA P.fEvalA) (pv "f_eval")]

/-- **The sub-block**, in its braces. -/
def fEvalPC (P : FEvalPlan) (site : Nat) : PCode := .block (fEvalBodyPC P site)

/-- No set prints nothing. -/
theorem setsPC_nil (P : FEvalPlan) (s off site : Nat) : setsPC P s off site [] = [] := rfl

/-- The first set of a list is printed after the others. -/
theorem setsPC_cons (P : FEvalPlan) (s off site : Nat) (ix : List Nat) (rest : List (List Nat)) :
    setsPC P s off site (ix :: rest) = setsPC P (s + 1) (off + ix.length) site rest ++
      [setPC P s off (site + rest.length) ix] := rfl

end Midfall.Ir
