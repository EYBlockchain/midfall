import Midfall.Ir.PCode
import Midfall.Ir.Blocks.Regions
import Midfall.Ir.Helpers

/-!
# Midfall.Ir.Blocks.Linearization: the scalars of the linearized commitment

## Purpose
The block after the quotient. The commitment to the quotient polynomial comes in limbs `Q_i`, and
the opening needs the point `(1 - x^n) · Σ_i (x^(n-1))^i · Q_i`. The contract does not compute this
point: the last multi-scalar multiplication takes the limbs themselves. This block computes the two
scalars it needs, `x^(n-1)` and `1 - x^n` with `n = 2^k`, and leaves them in the first two words at
`QUOTIENT_MPTR`. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `LinPlan`: the four numbers the block depends on.
* `linBannerTrivia`: the comment before the block.
* `linearizationPC`: **the block**.

## Slots
| Slot | Use |
| --- | --- |
| `data[…]` (`X_MPTR`) | read: `x` |
| `data[q]` (`QUOTIENT_MPTR`) | written: `x^(n-1)` |
| `data[q+1]` | written: `1 - x^n` |

## Emitted Yul
The whole text is the builder below; its loop is

    for { let idx := 0 } lt(idx, k) { idx := add(idx, 1) } {
        x_pow_2i_minus1 := mulmod(
            mulmod(x_pow_2i_minus1, x_pow_2i_minus1, r),
            x,
            r
        )
        x_pow_2i := mulmod(x_pow_2i, x_pow_2i, r)
    }

## Loop invariant
Before iteration `i`, `x_pow_2i = x^(2^i)` and `x_pow_2i_minus1 = x^(2^i - 1)`. After `k` iterations
they are `x^n` and `x^(n-1)`.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
The trace render's extra block (template lines 97–129) and the gas checkpoints (52–54, 131–133).

## References
Template `partials/verifier/QuotientAndLinearization.yul` lines 55–95; Rust
`src/lowering/render/models.rs` (field `k`). Deployed lines 2743–2783. The Reference:
`proofs/src/plonk/linearization/verifier.rs`.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- **What the block depends on.** -/
structure LinPlan where
  /-- Rust `k`: the circuit has `2^k` rows. -/
  k : Nat
  /-- `CHALLENGE_MPTR`: the address of the region `data`. -/
  dataBase : Nat
  /-- `X_MPTR`. -/
  xMptr : Nat
  /-- `QUOTIENT_MPTR`. -/
  quotMptr : Nat
  deriving Repr

/-- The comment before the block (template lines 55–71; deployed lines 2743–2759). -/
def linBannerTrivia : List Trivia :=
  [.blank,
   c' bar,
   c' "Prepare linearization scalars for the final PCS MSM.",
   c' "",
   c' "The linearized commitment is",
   c' "  (1 - x^n) * Σ_i x_split^i * Q_i",
   c' "+ Σ_j sel_acc_j * S_j_com,",
   c' "where x_split = x^(n-1). Instead of materializing that point",
   c' "with a standalone G1MSM here, PCS block 5 expands the",
   c' "linearized commitment into its quotient and selector",
   c' "pairs inside the already-fused final MSM.",
   c' "",
   c' "QUOTIENT_MPTR is no longer a G1 point in this path. Its first",
   c' "two words carry:",
   c' "  word 0: x_split",
   c' "  word 1: one_minus_x_n",
   c' bar]

/-- **The linearization block** (template lines 55–95; deployed lines 2743–2783). -/
def linearizationPC (p : LinPlan) : PCode :=
  let r := pv "r"
  let q := dataIx p.dataBase p.quotMptr
  let hi := pv "x_pow_2i"
  let lo := pv "x_pow_2i_minus1"
  .pre linBannerTrivia (.block
    [.letE "x" (.load (pn "X_MPTR" p.xMptr) "data" (dataIx p.dataBase p.xMptr)),
     .letE "k" (pd p.k),
     .pre [c' "Compute both x^n and x^(n-1) with the same squaring walk:",
           c' "x_pow_2i tracks x^(2^i), while x_pow_2i_minus1 tracks",
           c' "x^(2^i - 1)."]
       (.letE "x_pow_2i" (pv "x")),
     .letE "x_pow_2i_minus1" (pd 1),
     .forN p.k [.letE "idx" (pd 0)] (.op2 .lt (pv "idx") (pv "k"))
       (fun _ => [.assign "idx" (padd (pv "idx") (pd 1))])
       (fun _ =>
         [.assign "x_pow_2i_minus1" (.brk (pmulmod (pmulmod lo lo r) (pv "x") r)),
          .assign "x_pow_2i" (pmulmod hi hi r)]) .line,
     .letE "x_split" lo,
     .letE "one_minus_x_n" (.op3 .addmod (pd 1) (.op2 .sub r hi) r),
     .pre [.blank,
           c' "PCS block 5 interprets this 2-word payload as scalar",
           c' "metadata, not as a materialized G1 point."]
       (.store (pn "QUOTIENT_MPTR" p.quotMptr) "data" q (pv "x_split")),
     .store (padd (pn "QUOTIENT_MPTR" p.quotMptr) (ph 0x20)) "data" (q + 1)
       (pv "one_minus_x_n")])

end Midfall.Ir
