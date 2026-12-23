import Midfall.Ir.Blocks.BatchInvert
import Midfall.Ir.Blocks.Regions
import Midfall.Ir.Blocks.VkLoad
import Midfall.Ir.Blocks.Comments.Lagrange

/-!
# Midfall.Ir.Blocks.Lagrange: the Lagrange values and the public-input evaluation

## Purpose
The block between the transcript and the quotient: from the evaluation point `x` it computes the
values at `x` of the Lagrange polynomials the verifier needs, and the evaluation at `x` of the
polynomial that interpolates the public inputs. Written once as a decorated code value (`PCode`),
printed and checked. Layer 2 (`Ir`) of SPEC §5.3.

## What it computes
Write `n = 2^k` for the domain size, `ω` for its generator, `l` for the number of negative
rotations (`|rotation_last|`), `m` for the number of public inputs, and `N = l + m` (`N = l + 1`
when `m = 0`). Entry `e < N` of the table belongs to the row `e - l`: `ω_e = ω^(e - l)`.

1. `x_n := x^n`, by `k` squarings.
2. The table gets the denominators `x - ω_e`, then `x^n - 1` in entry `N`.
3. `batch_invert` inverts all `N + 1` entries in place, with one precompile call.
4. Entry `e < N` becomes `L_e = (x^n - 1) · n⁻¹ · ω_e / (x - ω_e)`, the Lagrange value of its row.
5. `l_blind := L_1 + … + L_{l-1}`, the rows `1 - l … -1`.
6. `instance_eval := Σ_{j < m} L_{l+j} · instance_j`.
7. Six results are stored; the first six entries of the table are overwritten by them.

Then `success` is tested: it is 0 when a denominator is 0 (`x` is one of the rows, or a root of
unity) or when the precompile call failed.

| Slot | Use | Meaning |
| --- | --- | --- |
| `vk[3]`, `vk[4]`, `vk[6]` | read | `n⁻¹`, `ω`, `ω^(-l)` |
| `data[X_MPTR]` | read | `x` |
| `data[X_N_MPTR + e]`, `e ≤ N` | written, read | the table |
| `data[X_N_MPTR … + 5]` | written at the end | `x^n`, `(x^n - 1)⁻¹`, `L_0` (row `-l`, the last
  usable row), `l_blind`, `L_l` (row 0), `instance_eval` |
| `inv[0 … N + 4]` | scratch of `batch_invert` | see `Midfall.Ir.Blocks.BatchInvert` |

Calldata words `INSTANCE_CPTR + 32 j`, `j < m`, are read.

The table starts at a named slot and runs over the slots after it. The transcript is over, so the
challenges are the only live words near it, and they lie before it; what lies after it is written
later, except the saved cursor `Q_EVAL_CPTR_MPTR` and the decoded evaluations, which the table
reaches when `N ≥ 175` (`docs/contract-improvements.md`, F1). The check does not see that, because
all these words have one region name: it is a condition on the layout.

The comment lines it prints are data, in `Midfall.Ir.Blocks.Comments.Lagrange`; the code
refers to them by name.

## Main definitions
* `LagrangePlan`: the values the block is generated from; `LagrangePlan.den` is `N`.
* `lagrangeBlockPC`: the block `{ … }` with its banner.
* `lagrangePC`: the block and the test of `success` after it.
* `denHeadA`, `denTailA`: the first lines of the denominators and the two lines after their loop,
  with the decorations dropped.

## Main statements
* `denominatorsPC_toACode`: the denominators with the decorations dropped, in the pieces their
  proof (`Midfall.Proofs.Algebra.Stages.denominators_sem`) runs one after the other.

## Proof strategy
A case split on the `if` of the builder, then `rfl`.

## Assumptions
None for the text. The values are the intended ones only if `l ≥ 2`
(`docs/contract-improvements.md`, F5): with `l < 2` the instance loop starts at entry 2, as the
annotations say, and not at entry `l`. Midnight's `rotation_last` is at most `-7`.

Not covered: the gas checkpoint after the block (`self.gas_checkpoints`, a diagnostic option).

## References
Template `proofs/solidity-verifier/templates/partials/verifier/Lagrange.yul` (whole file); values
from `src/lowering/artifacts.rs:212-233`, slots from `ThetaSlot` and `VkHeaderSlot`
(`src/lowering/layout/mod.rs:215-249`, `:486-544`). Deployed contract lines 1233–1313. SPEC §6
(row 24), §9 ("Text").
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- **What the block is generated from**: counts and addresses. -/
structure LagrangePlan where
  /-- Rust `k` (`render/models.rs:440`): the domain has `2^k` rows. -/
  k : Nat
  /-- Rust `num_instances` (`render/models.rs:438`): the number of public inputs. -/
  numInstances : Nat
  /-- Rust `num_neg_lagranges` (`render/models.rs:462`): `|rotation_last|`, one more than the
      number of blinding factors (`protocol/mod.rs:402`). -/
  numNegLagranges : Nat
  /-- Rust `memory.vk_mptr` (`layout/memory.rs:435`): `VK_MPTR`. -/
  vkMptr : Nat
  /-- Rust `challenge_mptr` (`render/models.rs:446`): `CHALLENGE_MPTR`, the address of `data[0]`. -/
  challengeMptr : Nat
  /-- Rust `theta_mptr` (`render/models.rs:447`): `THETA_MPTR`; the named slots follow it. -/
  thetaMptr : Nat
  /-- Rust `instance_cptr` (`render/models.rs:460`): `INSTANCE_CPTR`. -/
  instanceCptr : Nat
  /-- Rust `memory.batch_invert_scratch_mptr` (`layout/memory.rs:488`): `BATCH_INV_SCRATCH_MPTR`,
      the address of `inv[0]`. -/
  batchInvMptr : Nat
  deriving Repr

namespace LagrangePlan

variable (P : LagrangePlan)

/-- `N`, the number of Lagrange values: one per negative rotation and per public input, and one
    for row 0 when there is no public input (template lines 20–25). -/
def den : Nat := P.numInstances + P.numNegLagranges + (if P.numInstances = 0 then 1 else 0)

/-- The address of the slot `w` words after `THETA_MPTR` (`ThetaSlot`). -/
def at' (w : Nat) : Nat := P.thetaMptr + 32 * w

/-- `X_N_MPTR` (`ThetaSlot::XN`, word 26): the first entry of the table. -/
def xN : Nat := P.at' 26

/-- The index in `data` of entry `e` of the table. -/
def tab (e : Nat) : Nat := dataIx P.challengeMptr P.xN + e

/-- The call of `batch_invert`: the `N` denominators and `x^n - 1`, with the scratch from its first
    word; its precompile calls have the numbers `s` and `s + 1`. -/
def batchAt (s : Nat) : BatchAt := ⟨P.den + 1, .data, P.tab 0, .inv, 0, s⟩

/-- The constant `X_N_MPTR`. -/
def xNE : PExpr := pn "X_N_MPTR" P.xN

/-- `add(X_N_MPTR, 32 e)`: the address of entry `e`. -/
def entryE (e : Nat) : PExpr := padd P.xNE (ph (32 * e))

end LagrangePlan

/-- A loop over the table entries `0 … N-1` with the running power `pow_of_omega`, starting from
    `ω^(-l)`; round `e` is `body e` and then the step of the power (template lines 26–31 and
    40–45). -/
def overTablePC (P : LagrangePlan) (body : Nat → PCode) : PCode :=
  .forN P.den
    [.letE "pow_of_omega" (.load (pn "OMEGA_INV_TO_L_MPTR" (P.vkMptr + 32 * 6)) .vk 6)]
    (.op2 .lt (pv "mptr") (pv "mptr_end"))
    (fun _ => [.assign "mptr" (padd (pv "mptr") (ph 0x20))])
    (fun e => [body e,
      .assign "pow_of_omega" (pmulmod (pv "pow_of_omega") (pv "omega") (pv "r"))]) .broken

/-- `x` and `x^n` (template lines 5–11): `k` squarings. -/
def xPowPC (P : LagrangePlan) : List PCode :=
  [.letE "k" (pd P.k),
   .letE "x" (.load (pn "X_MPTR" (P.at' 5)) .data (dataIx P.challengeMptr (P.at' 5))),
   .pre Comments.Lagrange.xPow (.letE "x_n" (pv "x")),
   .forN P.k [.letE "idx" (pd 0)] (.op2 .lt (pv "idx") (pv "k"))
     (fun _ => [.assign "idx" (padd (pv "idx") (pd 1))])
     (fun _ => [.assign "x_n" (pmulmod (pv "x_n") (pv "x_n") (pv "r"))]) .line]

/-- The denominators, and their inversion (template lines 13–34); the call of `batch_invert` uses
    the numbers `s` and `s + 1`. -/
def denominatorsPC (P : LagrangePlan) (s : Nat) : List PCode :=
  [.pre [.blank] (.letE "omega" (.load (pn "OMEGA_MPTR" (P.vkMptr + 32 * 4)) .vk 4)),
   .pre Comments.Lagrange.denominators (.letE "mptr" P.xNE),
   .letE "mptr_end" (padd (pv "mptr") (ph (32 * (P.numInstances + P.numNegLagranges))))] ++
  (if P.numInstances = 0 then
    [.pre Comments.Lagrange.noInstances (.assign "mptr_end" (padd (pv "mptr_end") (ph 0x20)))]
   else []) ++
  [overTablePC P fun e => .store (pv "mptr") .data (P.tab e)
     (.op3 .addmod (pv "x") (.op2 .sub (pv "r") (pv "pow_of_omega")) (pv "r")),
   .letE "x_n_minus_1" (.op3 .addmod (pv "x_n") (.op2 .sub (pv "r") (pd 1)) (pv "r")),
   .store (pv "mptr_end") .data (P.tab P.den) (pv "x_n_minus_1"),
   .call false ["success"] "batch_invert"
     [pv "success", P.xNE, padd (pv "mptr_end") (ph 0x20),
      pn "BATCH_INV_SCRATCH_MPTR" P.batchInvMptr, pv "r"] (batchInvertI (P.batchAt s))]

/-- The first lines of `denominatorsPC`, decorations dropped: `omega`, the cursor `mptr`, and the
    end `mptr_end` of the table, one word further when there is no public input. -/
def denHeadA (P : LagrangePlan) : List ACode :=
  [.letE "omega" (.load (al (P.vkMptr + 32 * 4)) .vk 4), .letE "mptr" (al P.xN),
   .letE "mptr_end" (aadd (av "mptr") (al (32 * (P.numInstances + P.numNegLagranges))))] ++
  (if P.numInstances = 0 then [.assign "mptr_end" (aadd (av "mptr_end") (al 0x20))] else [])

/-- The two lines of `denominatorsPC` after its loop, decorations dropped: `x^n - 1`, and its store
    in the entry after the table. -/
def denTailA (P : LagrangePlan) : List ACode :=
  [.letE "x_n_minus_1" (.op3 .addmod (av "x_n") (.op2 .sub (av "r") (al 1)) (av "r")),
   .store (av "mptr_end") .data (P.tab P.den) (av "x_n_minus_1")]

/-- **The denominators with the decorations dropped**: the first lines `denHeadA`, the loop that
    writes the table, the lines `denTailA`, and the call of `batch_invert` over the table. -/
theorem denominatorsPC_toACode (P : LagrangePlan) (s : Nat) : toACodeL (denominatorsPC P s) =
    denHeadA P ++
      (overTablePC P fun e => .store (pv "mptr") .data (P.tab e)
        (.op3 .addmod (pv "x") (.op2 .sub (pv "r") (pv "pow_of_omega")) (pv "r"))).toACode ::
      (denTailA P ++
        [.call false ["success"] "batch_invert"
          [av "success", al P.xN, aadd (av "mptr_end") (al 0x20), al P.batchInvMptr, av "r"]
          (batchInvertI (P.batchAt s))]) := by
  rw [denominatorsPC, toACodeL_append, toACodeL_append, denHeadA]
  split <;> rfl

/-- From inverses to Lagrange values (template lines 36–45). -/
def lagrangeValuesPC (P : LagrangePlan) : List PCode :=
  [.pre Comments.Lagrange.values (.assign "mptr" P.xNE),
   .letE "l_i_common" (pmulmod (pv "x_n_minus_1")
     (.load (pn "N_INV_MPTR" (P.vkMptr + 32 * 3)) .vk 3) (pv "r")),
   overTablePC P fun e => .store (pv "mptr") .data (P.tab e)
     (pmulmod (pv "l_i_common")
       (pmulmod (.load (pv "mptr") .data (P.tab e)) (pv "pow_of_omega") (pv "r")) (pv "r"))]

/-- `l_blind`, the sum of the entries `1 … l-1` (template lines 47–55). -/
def lBlindPC (P : LagrangePlan) : List PCode :=
  [.pre Comments.Lagrange.lBlind (.letE "l_blind" (.load (P.entryE 1) .data (P.tab 1))),
   .letE "l_i_cptr" (P.entryE 2),
   .forN (P.numNegLagranges - 2) [.letE "l_i_cptr_end" (P.entryE P.numNegLagranges)]
     (.op2 .lt (pv "l_i_cptr") (pv "l_i_cptr_end"))
     (fun _ => [.assign "l_i_cptr" (padd (pv "l_i_cptr") (ph 0x20))])
     (fun j => [.assign "l_blind" (.op3 .addmod (pv "l_blind")
       (.load (pv "l_i_cptr") .data (P.tab (2 + j))) (pv "r"))]) .broken]

/-- The evaluation of the public inputs (template lines 57–70). The Lagrange cursor goes on from
    where the previous loop left it, entry `max l 2`. -/
def instanceEvalPC (P : LagrangePlan) : List PCode :=
  [.pre Comments.Lagrange.instanceEval (.letE "instance_eval" (pd 0)),
   .forN P.numInstances
     [.letE "instance_cptr" (pn "INSTANCE_CPTR" P.instanceCptr),
      .letE "instance_cptr_end" (padd (pv "instance_cptr") (ph (32 * P.numInstances)))]
     (.op2 .lt (pv "instance_cptr") (pv "instance_cptr_end"))
     (fun _ => [.assign "instance_cptr" (padd (pv "instance_cptr") (ph 0x20)),
                .assign "l_i_cptr" (padd (pv "l_i_cptr") (ph 0x20))])
     (fun j => [.assign "instance_eval" (.op3 .addmod (pv "instance_eval")
       (pmulmod (.load (pv "l_i_cptr") .data (P.tab (2 + (P.numNegLagranges - 2) + j)))
         (.cd (pv "instance_cptr")) (pv "r")) (pv "r"))]) .tall]

/-- The six results (template lines 72–83). The three read from the table are read before the
    stores, which overwrite its first six entries. -/
def lagrangeResultsPC (P : LagrangePlan) : List PCode :=
  let put (name : String) (e : Nat) (x : String) : PCode :=
    .store (pn name (P.at' (26 + e))) .data (P.tab e) (pv x)
  [.pre Comments.Lagrange.results
     (.letE "x_n_minus_1_inv" (.load (pv "mptr_end") .data (P.tab P.den))),
   .letE "l_last" (.load P.xNE .data (P.tab 0)),
   .letE "l_0" (.load (P.entryE P.numNegLagranges) .data (P.tab P.numNegLagranges)),
   .pre [.blank] (put "X_N_MPTR" 0 "x_n"),
   put "X_N_MINUS_1_INV_MPTR" 1 "x_n_minus_1_inv",
   put "L_LAST_MPTR" 2 "l_last",
   put "L_BLIND_MPTR" 3 "l_blind",
   put "L_0_MPTR" 4 "l_0",
   put "INSTANCE_EVAL_MPTR" 5 "instance_eval"]

/-- **The Lagrange block**, with its banner (the first line of an included partial is shifted by the
    include tag's four spaces). It uses the call numbers `s` and `s + 1`; the first is that of the
    one-input path, which never runs here. -/
def lagrangeBlockPC (P : LagrangePlan) (s : Nat) : PCode :=
  .pre Comments.Lagrange.banner
    (.block (xPowPC P ++ denominatorsPC P s ++ lagrangeValuesPC P ++ lBlindPC P ++
      instanceEvalPC P ++ lagrangeResultsPC P))

/-- **The Lagrange section**: a blank line, the block, and the test of `success` (deployed lines
    1233–1313). It uses two call numbers, from `s`. -/
def lagrangePC (P : LagrangePlan) (s : Nat) : List PCode :=
  [.pre [.blank] (lagrangeBlockPC P s), .pre [.blank] requireSuccess]

end Midfall.Ir
