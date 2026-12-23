import Midfall.Gen.Plan.Direct.Place
import Midfall.Spec.Text

/-!
# Midfall.Gen.Plan.Direct.Comment: the comments of the direct quotient

## Purpose
The direct quotient is meant to be read next to the Rust verifier: every function has a header that
names the gate, and every line has the formula it computes. This file has these texts and nothing
else, so that the files that make code stay short. Layer 3 (`Gen`) of SPEC §5.3; design: ADR 0009.

## Main definitions
* `isDirectional`: the characters that change the direction in which a text is written.
* `note`: a comment that ends at the end of its line and has none of them. Every text that
  contains a name from the circuit goes through it.
* `symConst`, `Read.sym`, `sym`: a constant, an evaluation and an expression as a formula.
* `Limbs.describe`: a vector in words.
* `sumNote`, `pairsNote`: the lines before a call of `sum_exprs` or `sum_exprs_by_degree`.
* `identityNote`: the header of an identity's function.
* `barrierNote`, `termNote`: in a helper's body.
* `sectionNote`, `rNote`, `zeroNote`, `copiesNote`, `powersNote`, `shiftNote`, `tableNote`,
  `gateNote`, `streamNote`, `resultNote`: the comment lines of the section, in their order.

## Main statements
None (definitions only).

## Proof strategy
A comment has no meaning, so nothing is proved about these texts but that they are comments, and
`note` makes that true for any text (`noteOk_note`, `note_undirected` in
`Midfall.Proofs.Coverage.Text.Direct.Tree`).

## Assumptions
None.

## Not covered
**The formulas are not proved to be those of the code.** The theorems are about the code only.

## References
Rust: `src/lowering/quotient_numerator/direct/emit.rs` lines 88-330 and 383-540, `mod.rs` lines
140-250 and 747-775, on the branch `quotient-hybrid`, commit `d5a7e306`. PLAN §3, decision 107;
`docs/adr/0009-the-direct-quotient-is-a-proved-option.md`.
-/
set_option autoImplicit false

namespace Midfall.Gen.Direct
open Midfall.Ir Midfall.Halo2 Midfall.Gen.Quotient

/-- **The directional formatting characters of Unicode that solc counts in a comment**: the
    embeddings, the overrides and their end (U+202A to U+202E), and the isolates and their end
    (U+2066 to U+2069). Such a character changes the order in which an editor shows the text after
    it, so solc refuses a comment in which one is opened and not closed, or closed and not
    opened. -/
def isDirectional (c : Char) : Bool :=
  (0x202a ≤ c.toNat && c.toNat ≤ 0x202e) || (0x2066 ≤ c.toNat && c.toNat ≤ 0x2069)

/-- **A comment that is only a comment**: `s`, if it ends at the end of its line, tells the
    compiler nothing (`isInert`) and has no directional character (`isDirectional`), else a short
    text in its place.

    The names of gates and constraints are chosen by the author of a circuit. Rust prints them as
    they are, so a name with a line break would put the rest of the name into the code, and one with
    an unclosed directional override would make a contract that solc refuses. Here a comment with
    such a name is not printed. The test is stricter than solc's, which accepts these characters in
    matching pairs: a comment about code has no use for them. For all other names the text is
    Rust's.

    The reader of the texts (`Midfall.Spec.Text`) accepts a comment with directional characters.
    That is no error in it: it says what a text means if solc compiles it, not that solc does. -/
def note (s : String) : String :=
  if Midfall.Spec.Text.isInert s.toList && !s.toList.any isDirectional then s
  else "(not a one-line comment)"

/-! ### Formulas -/

/-- **A constant in a formula** (Rust `sym_const`): small numbers in decimal, powers of two as
    `2^k`, numbers near the modulus as negative ones, others in hexadecimal. -/
def symConst {p : ℕ} (c : Fr p) : String :=
  let show' (x : Nat) : String :=
    if x < 1024 then toString x
    else if 2 ^ x.log2 = x then s!"2^{x.log2}"
    else NumFmt.show x .hexMin
  if 2 ^ 160 ≤ c.val ∧ (-c).val < 2 ^ 160 then s!"(-{show' (-c).val})" else show' c.val

/-- An evaluation in a formula: `a0_next`, `f3`, `challenge_0`. -/
def Read.sym (s : Read) : String := (s.name.drop 3).toString.toLower

/-- **In parentheses, if needed**: not if `s` has no space or is one group already (Rust `par`). -/
def par (s : String) : String :=
  let cs := s.toList
  -- the depth after each character
  let depths := (cs.foldl (fun (a : List Int × Int) c =>
    let d := if c = '(' then a.2 + 1 else if c = ')' then a.2 - 1 else a.2
    (d :: a.1, d)) ([], 0)).1
  if !cs.contains ' ' then s
  else if cs.head? = some '(' ∧ cs.getLast? = some ')' ∧ (depths.drop 1).all (· ≠ 0) then s
  else s!"({s})"

/-- `a + b`, or `a - b'` if `b` is `-b'`. The operator is with the second operand. -/
def plus (b : String) : String :=
  match b.toList with
  | '-' :: rest => "- " ++ String.ofList rest
  | _ => "+ " ++ b

section
variable {p : ℕ} (D : Placed p)

/-- The name of a helper with several sizes: the size is in the name if the contract has the helper
    for more than one (Rust `HelperShapes`). -/
def sized {α : Type} (base : String) (sizes : List α) (size : String) : String :=
  if sizes.length ≤ 1 then base else base ++ "_" ++ size

/-- The sizes of the calls of `sum_exprs`, in order. -/
def sumSizes : List Nat :=
  (((D.P.runs.filter (·.1 = .linear)).map (·.2.length)).eraseDups).mergeSort

/-- The sizes of the calls of `sum_exprs_by_degree`, in order. -/
def degreeSizes : List Nat :=
  (((D.P.runs.filter (·.1 = .byDegree)).map (·.2.length)).eraseDups).mergeSort

/-- The sizes of the vectors whose products are summed up, in order. -/
def productSizes : List (Nat × Nat) :=
  ((D.P.tables.map fun t => (t.2.1.len, t.2.2.len)).eraseDups).mergeSort fun a b =>
    a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- The name of the function for a sum of `n` terms. -/
def sumName (n : Nat) : String := sized "sum_exprs" (sumSizes D) (toString n)

/-- The name of the function for a sum by degree of `n` terms. -/
def degreeName (n : Nat) : String := sized "sum_exprs_by_degree" (degreeSizes D) (toString n)

/-- The name of the function for the table of products of vectors of the lengths `nx` and `ny`. -/
def productName (nx ny : Nat) : String :=
  sized "pair_wise_prod_by_degree" (productSizes D) s!"{nx}x{ny}"

/-- A call of a sum in a formula: as in the code. The gate `g` is part of a table's name. -/
def symCall (g : Nat) : DExpr (Fr p) → String
  | .sum cs v => s!"{sumName D cs.length}({D.P.runName (.linear, cs)}, {D.P.vecName v})"
  | .pairs cs x y =>
      s!"{degreeName D cs.length}({D.P.runName (.byDegree, cs)}, {tableName (g, x, y)})"
  | _ => ""

/-- **An expression as a formula** (the comments of Rust `TreeEmitter::expr`). -/
def sym (g : Nat) : DExpr (Fr p) → String
  | .const c => symConst c
  | .one => "1"
  | .read s => s.sym
  | .neg a => "-" ++ par (sym g a)
  | .add a b => sym g a ++ " " ++ plus (sym g b)
  | .mul a b => par (sym g a) ++ " * " ++ par (sym g b)
  | .sum cs v => symCall D g (.sum cs v)
  | .pairs cs x y => symCall D g (.pairs cs x y)

/-! ### The lines before a call -/

/-- A vector in words: `a0..a3 @ rotation 0`. -/
def Limbs.describe (v : Limbs (Fr p)) : String :=
  let base := s!"a{v.first}..a{v.first + v.len - 1} @ rotation {v.rot}"
  match v.shift with
  | none => base
  | some s => s!"({base}) + {symConst s}"

/-- Limb `i` of a vector in a formula. -/
def symLimb (v : Limbs (Fr p)) (i : Nat) : String :=
  if v.shift.isNone then (v.read i).sym else s!"({(v.read i).sym} + s)"

/-- **Before a call of `sum_exprs`** (Rust `call_comment`): the sum, the two operands. -/
def sumNote (cs : List (Fr p)) (v : Limbs (Fr p)) : List String :=
  let r := D.P.runName (.linear, cs)
  let x := D.P.vecName v
  let terms := cs.zipIdx.map fun c => s!"{symConst c.1}*{symLimb v c.2}"
  [s!"sum_exprs({r}, {x}) = {" + ".intercalate terms}",
   s!"    coeffs = {r} (VK table, {cs.length} words, zeros kept), exprs = {x} = {v.describe}"] ++
  v.shift.toList.map fun s => s!"    s = {symConst s}"

/-- **Before a call of `sum_exprs_by_degree`**: the sum of products, the sum by degree, the
    table. -/
def pairsNote (g : Nat) (cs : List (Fr p)) (x y : Limbs (Fr p)) : List String :=
  let r := D.P.runName (.byDegree, cs)
  let terms := cs.zipIdx.map fun c => s!"{symConst c.1}*T[{c.2}]"
  [s!"sum_exprs_by_degree({r}, {tableName (g, x, y)}) = sum_\{i,j} c_ij * xs[i]*ys[j]  (a \
      pair_wise_prod sum; c_ij = {r}[i+j], checked on every coefficient)",
   s!"    = {" + ".intercalate terms}",
   s!"    T[t] = sum_\{i+j=t} xs[i]*ys[j],  xs = {D.P.vecName x} = {x.describe},  ys = \
      {D.P.vecName y} = {y.describe}"]

/-! ### The header of an identity -/

/-- The name of an accumulator. -/
def targetName : Target → String
  | .main => "Q_MAIN_ACC"
  | .sel s => s!"Q_BUCKET_{s}"

/-- The calls in an expression: of `sum_exprs`, and of `sum_exprs_by_degree`. -/
def callCounts : DExpr (Fr p) → Nat × Nat
  | .neg a => callCounts a
  | .add a b | .mul a b =>
      ((callCounts a).1 + (callCounts b).1, (callCounts a).2 + (callCounts b).2)
  | .sum .. => (1, 0)
  | .pairs .. => (0, 1)
  | _ => (0, 0)

/-- **The header of identity `j`** (Rust `identity_function`): which polynomial of which gate it is,
    where its value goes, and its weight. -/
def identityNote (j : Nat) (g : GateFn (Fr p)) : List String :=
  let bar := String.ofList (List.replicate 81 '-')
  let k := D.P.m - 1 - j
  let acc := targetName g.target
  let n := callCounts g.expr
  [bar,
   s!"identity j = {j}  (of m = {D.P.m})",
   s!"  source : cs.gates()[{g.gate}] \"{g.gateName}\" polynomial[{g.poly}]" ++
     (if g.constraint.isEmpty then "" else s!"  constraint \"{g.constraint}\""),
   match g.target with
    | .main => s!"  bucket : None = fully evaluated  ->  {acc}"
    | .sel s =>
        let c := D.P.cols[s]?.getD 0
        s!"  bucket : Some({c}) = simple selector, fixed column {c}  ->  {acc}",
   s!"  weight : y_pow = y^{k} = Y_POW[m-1-j]  ->  YP_{k}",
   "  form   : Expression tree, node by node" ++ (if n = (0, 0) then "" else
     s!"; {n.1} sum_exprs + {n.2} sum_exprs_by_degree helper calls"),
   bar]

/-! ### The comment lines of the functions and of the section

These are the lists of comment lines that `Direct.Tree`, `Direct.Functions` and `Direct.Section`
put before a statement (the one before the functions, which `Direct.Block` prints, is
`Midfall.Ir.Comments.Quotient.directFunctions`). They are `abbrev`s, so that `simp` sees through
them in the proofs about the printed text. -/

/-- Before the call that a helper never makes (Rust `barrier`). -/
abbrev barrierNote : List Trivia :=
  [c' "Never taken (the first operand is a non-zero memory pointer). The dead self call makes",
   c' "the function recursive, which keeps solc from inlining or cloning it per call site."]

/-- Before the sum of entry `k` of a table of products, whose pairs of limbs are `ps`. -/
abbrev termNote (k : Nat) (ps : List (Nat × Nat)) : List Trivia :=
  [c' s!"T[{k}] = {" + ".intercalate (ps.map fun q => s!"xs[{q.1}]*ys[{q.2}]")}"]

/-- Before the section. The numbers are those of the identities. -/
abbrev sectionNote : List Trivia :=
  let n := D.P.counts
  [c' "===============================================================",
   c' "Batched identity numerator / linearization target (QuotientLowering::Direct).",
   c' "",
   c' "Rust source of truth:",
   c' "  proofs/src/plonk/mod.rs::partially_evaluate_identities: identity stream in the order",
   c' s!"    gates -> permutation -> lookups -> trash, m = {D.P.m} identities ({D.P.gates.length} \
      gate, {n.perm} permutation, {n.lookup} lookup, {n.trash} trash)",
   c' "  proofs/src/plonk/linearization/verifier.rs::compute_linearization_commitment:",
   c' "    identity j carries y^(m-1-j); Some(col) identities go to the selector bucket of col, \
        None",
   c' "    identities are summed and negated into expected_eval (QUOTIENT_EVAL_MPTR).",
   c' "Every gate identity is one function q_identity_<j> (header: j, source gate/polynomial, \
        bucket,",
   c' "weight) whose body is the gate's Expression tree written node by node; sub-trees \
        recognised as",
   c' "sum_exprs / pair_wise_prod sums are helper calls, each preceded by its terms. At code",
   c' "generation, the lowered gate IR was checked against Expression::evaluate at random points",
   c' "(IR translation validation, not this Yul), and every fold below (gate functions and family",
   c' "loops) was checked against the identity manifest: each j once, weight Y_POW[m-1-j], its \
        bucket.",
   c' "==============================================================="]

/-- Before the store of `r`, the first statement of the section after `let y`. -/
abbrev rNote : List Trivia :=
  [c' "r is stored once and read back below, so that it is a run-time value inside the \
     section",
   c' "(a DUP / one mload) rather than a 32-byte literal re-materialised at every use."]

/-- Before the loop that sets the `n` selector buckets and the main sum to 0. -/
abbrev zeroNote (n : Nat) : List Trivia :=
  [c' s!"Selector buckets Q_BUCKET_0..{n - 1} and Q_MAIN_ACC (adjacent) start at zero."]

/-- Before the copies of the vectors whose limbs are apart. -/
abbrev copiesNote : List Trivia :=
  [c' "Limb views: these vectors' limbs are not adjacent in the evaluation table, so they \
     are",
   c' "copied once into adjacent words (the other vectors are read in place)."]

/-- Before the block of the powers of `y`. -/
abbrev powersNote : List Trivia :=
  [c' "Y_POW[k] = y^k for k in [0, m)   (Rust: y_pow = ONE; ...; y_pow *= y)."]

/-- Before the loop that makes the shifted vector `v`, whose shift is `c`. -/
abbrev shiftNote (v : Limbs (Fr p)) (c : Fr p) : List Trivia :=
  [c' (note s!"{D.P.vecName v} = {v.describe}: shifted limbs x_i + shift (as norm.rs \
      `shifted_x`), shift = {symConst c}")]

/-- Before the call that makes the table of products `t`, of the vectors `x` and `y`, for gate
    `g`. -/
abbrev tableNote (t : Nat × Limbs (Fr p) × Limbs (Fr p)) (g : Nat) (x y : Limbs (Fr p)) :
    List Trivia :=
  [c' (note s!"{tableName t} = pair_wise_prod({D.P.vecName x}, {D.P.vecName y}) summed by \
      i+j, shared by the polynomials of gate {g}")]

/-- Before what gate `g` of name `name` needs and the call of its first identity. -/
abbrev gateNote (g : Nat) (name : String) : List Trivia :=
  [c' (note s!"cs.gates()[{g}] \"{name}\"")]

/-- Before the calls of the identities. -/
abbrev streamNote : List Trivia :=
  [c' "Identities in Rust stream order."]

/-- Before the store of the result. -/
abbrev resultNote : List Trivia :=
  [c' "Rust: `None => expected_eval -= eval`."]

end

end Midfall.Gen.Direct
