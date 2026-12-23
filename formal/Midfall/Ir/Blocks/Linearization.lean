import Midfall.Ir.PCode
import Midfall.Ir.Blocks.Regions
import Midfall.Ir.Helpers
import Midfall.Ir.Blocks.Comments.Linearization

/-!
# Midfall.Ir.Blocks.Linearization: the scalars of the linearized commitment

## Purpose
The block after the quotient. The commitment to the quotient polynomial comes in limbs `Q_i`, and
the opening needs the point `(1 - x^n) · Σ_i (x^(n-1))^i · Q_i`. The contract does not compute this
point: the last multi-scalar multiplication takes the limbs themselves. This block computes the two
scalars it needs, `x^(n-1)` and `1 - x^n` with `n = 2^k`, and leaves them in the first two words at
`QUOTIENT_MPTR`. Layer 2 (`Ir`) of SPEC §5.3.

The comment lines it prints are data, in `Midfall.Ir.Blocks.Comments.Linearization`; the code
refers to them by name.

## Main definitions
* `LinPlan`: the four numbers the block depends on.
* `linearizationPC`: **the block**.
* `linSquareA`, `linStepA`, `linLoopA k`: its loop with the decorations dropped: the body, the
  post block, the loop.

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
* `linearizationPC_toACode`: the block with the decorations dropped, written out (`rfl`). The
  check's proof (`Midfall.Proofs.Coverage.lin_ok`) and the semantics' proof
  (`Midfall.Proofs.Algebra.Stages.linearization_refines`) both rewrite with it.

## Proof strategy
`rfl`.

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

/-- **The linearization block** (template lines 55–95; deployed lines 2743–2783). -/
def linearizationPC (p : LinPlan) : PCode :=
  let r := pv "r"
  let q := dataIx p.dataBase p.quotMptr
  let hi := pv "x_pow_2i"
  let lo := pv "x_pow_2i_minus1"
  .pre Comments.Linearization.banner (.block
    [.letE "x" (.load (pn "X_MPTR" p.xMptr) .data (dataIx p.dataBase p.xMptr)),
     .letE "k" (pd p.k),
     .pre Comments.Linearization.squaring (.letE "x_pow_2i" (pv "x")),
     .letE "x_pow_2i_minus1" (pd 1),
     .forN p.k [.letE "idx" (pd 0)] (.op2 .lt (pv "idx") (pv "k"))
       (fun _ => [.assign "idx" (padd (pv "idx") (pd 1))])
       (fun _ =>
         [.assign "x_pow_2i_minus1" (.brk (pmulmod (pmulmod lo lo r) (pv "x") r)),
          .assign "x_pow_2i" (pmulmod hi hi r)]) .line,
     .letE "x_split" lo,
     .letE "one_minus_x_n" (.op3 .addmod (pd 1) (.op2 .sub r hi) r),
     .pre Comments.Linearization.payload
       (.store (pn "QUOTIENT_MPTR" p.quotMptr) .data q (pv "x_split")),
     .store (padd (pn "QUOTIENT_MPTR" p.quotMptr) (ph 0x20)) .data (q + 1)
       (pv "one_minus_x_n")])

/-! ### The block with the decorations dropped -/

/-- The body of the squaring loop, decorations dropped: `x_pow_2i_minus1` is squared and
    multiplied by `x`, `x_pow_2i` is squared. -/
def linSquareA : List ACode :=
  [.assign "x_pow_2i_minus1" (.op3 .mulmod (.op3 .mulmod (.var "x_pow_2i_minus1")
      (.var "x_pow_2i_minus1") (.var "r")) (.var "x") (.var "r")),
   .assign "x_pow_2i" (.op3 .mulmod (.var "x_pow_2i") (.var "x_pow_2i") (.var "r"))]

/-- The post block of the squaring loop, decorations dropped: `idx` goes up by one. -/
def linStepA : List ACode := [.assign "idx" (.op2 .add (.var "idx") (.lit 1))]

/-- **The squaring loop**, decorations dropped: `k` iterations of `linSquareA`, counted by `idx`. -/
def linLoopA (k : Nat) : ACode :=
  .forN k [.letE "idx" (.lit 0)] (.op2 .lt (.var "idx") (.var "k")) (fun _ => linStepA)
    (fun _ => linSquareA)

/-- **The block with the decorations dropped.** The comments and the line breaks go; the names of
    the addresses become their numbers. The statements are those of `linearizationPC`, in order,
    with the loop as `linLoopA`. -/
theorem linearizationPC_toACode (p : LinPlan) : (linearizationPC p).toACode = .block
    [.letE "x" (.load (.lit p.xMptr) .data (dataIx p.dataBase p.xMptr)),
     .letE "k" (.lit p.k), .letE "x_pow_2i" (.var "x"), .letE "x_pow_2i_minus1" (.lit 1),
     linLoopA p.k,
     .letE "x_split" (.var "x_pow_2i_minus1"),
     .letE "one_minus_x_n" (.op3 .addmod (.lit 1) (.op2 .sub (.var "r") (.var "x_pow_2i"))
       (.var "r")),
     .store (.lit p.quotMptr) .data (dataIx p.dataBase p.quotMptr) (.var "x_split"),
     .store (.op2 .add (.lit p.quotMptr) (.lit 0x20)) .data (dataIx p.dataBase p.quotMptr + 1)
       (.var "one_minus_x_n")] := rfl

end Midfall.Ir
