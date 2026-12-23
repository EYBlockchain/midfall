import Midfall.Ir.PCode

/-!
# Midfall.Ir.Blocks.Comments.Pairing: the comments printed in the final pairing

## Purpose
The comment lines that `Midfall.Ir.Blocks.Pairing` prints: in the helper `ec_pairing`, in the
batching of the accumulator, and before the final call. They are data, so that the builders read as
code. Each definition is the list of lines printed before one statement; its docstring says which
statement and where it is in the deployed contract. They are `abbrev`s, so that `simp` sees through
them in the proofs about the printed text, as it did when the lines were written in the builders.
Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `wrapper`, `layout`: in `ec_pairing`.
* `batchInputs`, `batchAlpha`, `foldRhs`, `foldLhs`: in the batching.
* `accBatch`, `finalCall`: before the batching and before the final call.

## Main statements
None (data only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
Template `proofs/solidity-verifier/templates/partials/verifier/FinalPairing.yul` and
`AssemblyHelpers.yul:211-232`. The line numbers are those of the deployed
`Halo2VerifierFee12345B8.sol` (deployed lines 526–548 and 3412–3485).
-/
set_option autoImplicit false

namespace Midfall.Ir.Comments.Pairing

/-! ### `ec_pairing` -/

/-- Before `function ec_pairing` (deployed lines 526–528). -/
abbrev wrapper : List Trivia :=
  [.blank, c' "Final EIP-2537 pairing wrapper. `lhs_mptr` and `rhs_mptr` are",
   c' "4-word G1 slots; G2 bases are loaded from the pinned VK payload."]

/-- Before `let scratch`, on the layout of the pairing's input (deployed lines 532–537). -/
abbrev layout : List Trivia :=
  [c' "Lay out two (G1, G2) pairs at scratch..scratch+0x300:",
   c' "  [lhs_g1 (0x80) | G2_BASE (0x100) | rhs_g1 (0x80) | NEG_S_G2_BASE (0x100)]",
   c' "Cancun MCOPY (3 + 3·words gas) replaces what used to",
   c' "be a 4-step mstore chain for each G1 (~60 gas) and an",
   c' "8-iter mstore loop for each G2 (~240 gas). Net saving",
   c' "here is ~500 gas per ec_pairing call."]

/-! ### The batching -/

/-- Before the store of the domain tag, the first word of the hashed inputs (deployed lines
    3428–3429). -/
abbrev batchInputs : List Trivia :=
  [.blank, c' "Domain || KZG rhs/lhs || accumulator rhs/lhs."]

/-- Before `let acc_pair_alpha` (deployed lines 3435–3437). -/
abbrev batchAlpha : List Trivia :=
  [c' "alpha is Fiat-Shamir over the fully materialized pairing",
   c' "inputs. Replace the negligible zero draw with one so the",
   c' "accumulator equation cannot be accidentally dropped."]

/-- Before the fold of the right sides, `PAIRING_RHS_MPTR += alpha · ACC_RHS_MPTR` (deployed lines
    3440–3443). -/
abbrev foldRhs : List Trivia :=
  [.blank, c' "PAIRING_RHS_MPTR += alpha * ACC_RHS_MPTR.",
   c' "First compute alpha * ACC_RHS with a one-pair G1MSM, then",
   c' "add it into the KZG RHS point."]

/-- Before the fold of the left sides, `PAIRING_LHS_MPTR += alpha · ACC_LHS_MPTR` (deployed lines
    3455–3457). -/
abbrev foldLhs : List Trivia :=
  [.blank, c' "PAIRING_LHS_MPTR += alpha * ACC_LHS_MPTR.",
   c' "Mirror the same randomized batching on the KZG LHS point."]

/-! ### The final pairing -/

/-- The comment on the batching (deployed lines 3412–3425), before the batching block with an
    accumulator, before the test of `success` without one: the template prints it in both cases.
    Its first line is shifted by the include tag's four spaces. -/
abbrev accBatch : List Trivia :=
  [.blank, .shifted 4 "Batch the prevalidated public IVC accumulator pairing equation",
   c' "into the final KZG pairing.", c' "",
   c' "We do not simply multiply the two pairing equations together:",
   c' "two bad equations could cancel. Instead, after all four G1",
   c' "pairing inputs are fixed, derive a verifier-local randomizer",
   c' "alpha and check:", c' "",
   c' "  e(kzg_rhs + alpha * acc_rhs, G2_BASE)",
   c' "* e(kzg_lhs + alpha * acc_lhs, NEG_S_G2_BASE) == 1", c' "",
   c' "If either original equation is bad, this combined equation",
   c' "holds for at most one alpha in Fr."]

/-- The comment on the final call, before the test of `success` (deployed lines 3470–3483). -/
abbrev finalCall : List Trivia :=
  [.blank, c' "The Yul `ec_pairing` helper checks",
   c' "  e(arg0, G2_BASE) * e(arg1, NEG_S_G2_BASE) == 1",
   c' "i.e.  e(arg0, [1]_2) = e(arg1, [s]_2).", c' "",
   c' "The KZG pairing identity is",
   c' "  e(final_com - v*G + x3*pi, [1]_2) = e(pi, [s]_2),",
   c' "so arg0 must be (final_com - v*G + x3*pi) and arg1 must be",
   c' "pi. The PAIRING_*_MPTR slots store",
   c' "  PAIRING_LHS_MPTR := pi",
   c' "  PAIRING_RHS_MPTR := final_com - v*G + x3*pi",
   c' "-- the historical \"LHS\"/\"RHS\" naming follows the dual MSM",
   c' "accumulator (left = pi, right = combined) and *not* the",
   c' "pairing argument order. Pass them swapped to ec_pairing."]

end Midfall.Ir.Comments.Pairing
