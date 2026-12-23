import Midfall.Ir.Blocks.Comments.Helpers

/-!
# Midfall.Ir.Blocks.Comments.Lagrange: the comments printed in the Lagrange block

## Purpose
The comment lines that `Midfall.Ir.Blocks.Lagrange` prints, kept as data so that the builder reads
as code. Each definition is the list of lines printed before one statement; its docstring says
which and where it is in the deployed contract. They are `abbrev`s, so that `simp` sees through them
in the proofs about the printed text, as it did when the lines were written in the builder. Layer 2
(`Ir`) of SPEC §5.3.

## Main definitions
* `banner`: before the block.
* `xPow`, `denominators`, `noInstances`, `values`, `lBlind`, `instanceEval`, `results`: before the
  steps of the block.

## Main statements
None (data only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
The Lagrange partial of the template. The line numbers are those of the deployed
`Halo2VerifierFee12345B8.sol` (deployed lines 1233–1313).
-/
set_option autoImplicit false

namespace Midfall.Ir.Comments.Lagrange

/-- The banner before the block; its first line is shifted by the include tag's four spaces
    (deployed lines 1234–1236). -/
abbrev banner : List Trivia :=
  [.shifted 4 bar, c' "Lagrange & instance-evaluation block (pure Fr arithmetic).", c' bar]

/-- Before `let x_n`, the start of the squarings (deployed line 1240). -/
abbrev xPow : List Trivia :=
  [c' "Compute x^n by repeated squaring, with n = 2^k."]

/-- Before `let mptr`, the cursor of the denominators (deployed lines 1247–1251). -/
abbrev denominators : List Trivia :=
  [.blank, c' "First pass writes denominators (x - omega_i) for every",
   c' "Lagrange value needed below, then appends x^n - 1. The",
   c' "batch inversion pass turns all of them into inverses in one",
   c' "modexp call."]

/-- Before the extra slot of the table, printed only when there is no public input (not in the
    deployed contract, which has public inputs). -/
abbrev noInstances : List Trivia :=
  [c' "No public instances still need one denominator slot so",
   c' "L_0 can be recovered for boundary identities."]

/-- Before the cursor goes back to the start of the table, for the Lagrange values (deployed lines
    1263–1265). -/
abbrev values : List Trivia :=
  [.blank, c' "Convert inverted denominators into Lagrange evaluations:",
   c' "L_i(x) = (x^n - 1) * n^-1 * omega_i / (x - omega_i)."]

/-- Before `let l_blind` (deployed lines 1274–1276). -/
abbrev lBlind : List Trivia :=
  [.blank, c' "l_blind is the sum of the negative-rotation Lagrange terms",
   c' "used by the midnight-proofs blinding identity."]

/-- Before `let instance_eval` (deployed lines 1284–1287). -/
abbrev instanceEval : List Trivia :=
  [.blank, c' "Public instance polynomial evaluation at x. Instance words",
   c' "have already been range-checked and absorbed in transcript",
   c' "order; this loop only forms the linear combination."]

/-- Before `let x_n_minus_1_inv`, the first of the results (deployed lines 1298–1300). -/
abbrev results : List Trivia :=
  [.blank, c' "Persist the derived values into named memory slots consumed",
   c' "by quotient reconstruction and PCS preparation."]

end Midfall.Ir.Comments.Lagrange
