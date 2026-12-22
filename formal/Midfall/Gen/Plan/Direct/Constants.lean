import Midfall.Gen.Plan.Direct.Block
import Midfall.Gen.Plan.Direct.Comment

/-!
# Midfall.Gen.Plan.Direct.Constants: the constants of the direct quotient, in both contracts

## Purpose
The verifier names every word that the direct quotient uses by a Solidity constant, and the key
contract has the table of the coefficients. This file has the names with their values and comments,
and the words of the table with theirs. Layer 3 (`Gen`) of SPEC §5.3; design: ADR 0009.

## Main definitions
* `usedReads`: the evaluations that get a name, in order.
* `named`: **every name with its value and its comment**, in the order of the contract.
* `constants`: the constants of the verifier.
* `tableWordsOf`: the words of the key's table with their comments.

## Main statements
None (definitions only).

## Proof strategy
The names are made of a fixed beginning for each kind and of numbers, so that two names are equal
only for the same thing (the generator's text condition, `printable`, asks for this).

## Assumptions
None.

## Not covered
Nothing.

## References
Rust: `src/lowering/quotient_numerator/direct/emit.rs` lines 693-840 and `mod.rs` lines 640-690 on
the branch `quotient-hybrid`, commit `d5a7e306`. PLAN §3, decision 107;
`docs/adr/0009-the-direct-quotient-is-a-proved-option.md`.
-/
set_option autoImplicit false

namespace Midfall.Gen.Direct
open Midfall.Ir Midfall.Halo2 Midfall.Gen.Quotient

/-- The order of the evaluations: by kind, then by column, then by rotation. -/
def Read.key : Read → Nat × Nat × Int
  | .advice c rot => (0, c, rot)
  | .fixed c rot => (1, c, rot)
  | .inst c rot => (2, c, rot)
  | .challenge i => (3, i, 0)

/-- `a` is not after `b` in this order. -/
def Read.le (a b : Read) : Bool :=
  let (k, c, r) := a.key
  let (k', c', r') := b.key
  k < k' || (k == k' && (c < c' || (c == c' && r ≤ r')))

/-- An evaluation in words: `advice column 0 @ rotation -1`. -/
def Read.describe : Read → String
  | .advice c rot => s!"advice column {c} @ rotation {rot}"
  | .fixed c rot => s!"fixed column {c} @ rotation {rot}"
  | .inst c rot => s!"instance column {c} @ rotation {rot}"
  | .challenge i => s!"challenge {i}"

/-- **A name of the verifier**, with its value, how it is written, and its comment. -/
structure Named where
  /-- The name. -/
  name : String
  /-- The value. -/
  val : Nat
  /-- The comment. -/
  what : String
  /-- The number of digits of the value, at least. -/
  digits : Nat := 4

section
variable {p : ℕ} (D : Placed p)

/-- **The evaluations and challenges that a line reads by name**: those in the expressions and the
    limbs of the vectors, each once, in order. -/
def usedReads : List Read :=
  (D.P.gates.flatMap (·.expr.reads) ++ D.P.vectors.flatMap fun v => (List.range v.len).map v.read)
    |>.eraseDups.mergeSort Read.le

/-- What the contract says about a vector. -/
def howMade (v : Limbs (Fr p)) : String :=
  if v.shift.isSome then "view computed once by its first gate"
  else if D.adjacent v then s!"adjacent in the evaluation table (= {(v.read 0).name})"
  else "view copied once (limbs are not adjacent in the evaluation table)"

/-- **Every name of the direct quotient**, in the order of the contract. -/
def named : List Named :=
  D.P.cols.zipIdx.map (fun c => ⟨targetName (.sel c.2), D.A.sel + 32 * c.2,
    s!"simple selector, fixed column {c.1} (SELECTOR_ACC_MPTR + \
      {NumFmt.show (32 * c.2) .hexMin})", 4⟩) ++
  [⟨"Q_MAIN_ACC", D.A.numer, "fully evaluated identities (None bucket)", 4⟩,
   ⟨"Q_R_MPTR", D.msmAddr 1, "r (FR_MODULUS), stored once by the quotient section", 4⟩,
   ⟨"Y_POW_MPTR", D.A.spow, "Y_POW[k] = y^k at Y_POW_MPTR + 0x20*k", 4⟩] ++
  (List.range D.P.m).map (fun k => ⟨idxName "YP_" k, D.A.spow + 32 * k, s!"y^{k}", 4⟩) ++
  (usedReads D).map (fun s => ⟨s.name, D.addr s, s.describe, 4⟩) ++
  D.P.vectors.map (fun v => ⟨D.P.vecName v, D.vecAddr v, s!"{v.describe}: {howMade D v}", 4⟩) ++
  D.P.tables.map (fun t => ⟨tableName t, D.tableAddr t,
    s!"{t.2.1.len + t.2.2.len - 1} words: T[t] = sum_\{i+j=t} {D.P.vecName t.2.1}[i]*\
      {D.P.vecName t.2.2}[j] (gate {t.1})", 4⟩) ++
  D.P.runs.map (fun c => ⟨D.P.runName c, D.runAddr c,
    s!"VK table, {c.2.length} words: " ++ match c.1 with
      | .linear => "sum_exprs coefficients"
      | .byDegree => "pair_wise_prod coefficients by degree", 4⟩) ++
  D.P.pool.map (fun c => ⟨D.P.constName c, D.poolAddr c, s!"VK table: {symConst c}", 4⟩) ++
  D.P.smalls.map fun c => ⟨D.P.constName c, c.val, "identity constant (literal)", 1⟩

/-- **The constants of the verifier** (Rust `solidity_constants`), the values lined up. -/
def constants : List SolConst :=
  let ns := named D
  let width := (ns.map (·.name.length)).foldl max 0
  ns.map fun n =>
    { width := 0, name := n.name, val := n.val, fmt := .padded n.digits
      after := width - n.name.length + 1, trail := " // " ++ note n.what }

/-- Comment lines before the first word. -/
def headWords (t : List String) : List TableWord → List TableWord
  | [] => []
  | w :: ws => { w with heads := t } :: ws

/-- **The words of the key's table with their comments** (Rust `table_words`). -/
def tableWordsOf : List TableWord :=
  D.P.runs.flatMap (fun c =>
    let x := D.P.runName c
    let what := match c.1 with
      | .linear => "sum_exprs coefficients c[i] (zeros kept)"
      | .byDegree =>
          "pair_wise_prod coefficients grouped by degree: c[t] = c_ij for every i+j = t"
    headWords [s!"{x} ({c.2.length} words): {what}",
        s!"{x} = [{", ".intercalate (c.2.map symConst)}]"]
      (c.2.zipIdx.map fun w => { val := w.1.val, label := s!"{x}[{w.2}] = {symConst w.1}" })) ++
  headWords ["scalar constants QC_i of the identity trees, by first use"]
    (D.P.pool.map fun c => { val := c.val, label := s!"{D.P.constName c} = {symConst c}" })

end

end Midfall.Gen.Direct
