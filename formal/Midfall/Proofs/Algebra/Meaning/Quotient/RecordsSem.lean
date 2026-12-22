import Midfall.Ir.Blocks.Quotient.Records
import Midfall.Proofs.Algebra.Meaning.Quotient.Ma7Sem

/-!
# Midfall.Proofs.Algebra.Meaning.Quotient.RecordsSem: what the arms with a loop compute

## Purpose
The meaning of the arms of `Ir/Blocks/Quotient/Records.lean` that have a loop: `lin7` pushes the sum
of its seven terms, a run adds its products to the top. The arms without a loop
are evaluated where they are used (`iter_sem`).
Layer: algebra (SPEC §3).

## Main definitions
* `runAcc`: a run's products added to an accumulator. (The sum of `lin7` is `linBlock` from 0,
  `Ma7Sem.lean`.)

## Main statements
* `lin7_sem`: the arm `lin7`; `run_sem`: the arm `run_add_mul_mem_mem_const_u8`.

## Proof strategy
`cloop_sem` (or `forIter_exact`, for the loop without a counter) with the accumulator after `j`
terms and `q_pc` at term `j`; one record is one evaluation (`m7sem`).

## Assumptions
None.

## References
Template `QuotientNumeratorBlock.yul` lines 659–683 (`0x15`), 771–801
(`0x1c`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Algebra Midfall.Proofs.Quotient

/-- **A run's products added to `acc`, in order**: term `(p, q, c)` is the word at `p` times the
    word at `q` times constant `c`, all modulo `r`. -/
def runAcc (cfg : QCfg) (len : Nat) (r : U256) (σ : Store) (ts : List (Nat × Nat × Nat))
    (acc : U256) : U256 :=
  accN (fun i => let t := ts.getD i (0, 0, 0); prodTerm cfg len r σ (t.2.2, t.1, t.2.1)) ts.length
    acc

section
variable (C : Ctx) (env : ExecEnv) (ω : Oracle) (cfg : QCfg) (len : Nat) (ro : Rom)

/-- **`lin7`'s meaning**: from the register file at the head of the arm, it ends normally with the
    sum of the seven terms (`linBlock` from 0, on the store after the spill) as the live top, the
    old top spilled, `q_pc` past the operands. -/
theorem lin7_sem (a : QAbs) (ts : List (Nat × Nat)) (top y : U256) (V0 : Vars) (σ : Store) :
    let v := linBlock cfg len ((look V0 "r").getD 0) (spillS a top σ) ts 0
    semL C env ω (toACodeL (lin7PC cfg len ro (a.off + 1) a.depth ts))
      (("q_op", BitVec.ofNat 256 28) :: Vq cfg len ⟨a.off + 1, a.depth, a.top⟩ top y V0) σ =
    .next (("q_acc", v) :: ("q_op", BitVec.ofNat 256 28) ::
      Vq cfg len ⟨a.off + 1 + 3 * 7, a.pushD, true⟩ v y V0) (spillS a top σ) := by
  -- Strategy: the spill, by cases on the live top; the loop by `cloop_sem`; then the push.
  intro v
  let FV : Nat → Vars := fun j =>
    ("q_acc", accN (fun i => linTerm cfg len ((look V0 "r").getD 0) (spillS a top σ)
      (ts.getD i (0, 0))) j 0) :: ("q_op", BitVec.ofNat 256 28) ::
      Vq cfg len ⟨a.off + 1 + 3 * j, a.pushD, a.top⟩ top y V0
  have hs : (spillPC a.depth).toACode.sem C env ω (("q_op", BitVec.ofNat 256 28) ::
      Vq cfg len ⟨a.off + 1, a.depth, a.top⟩ top y V0) σ = .next (("q_op", BitVec.ofNat 256 28) ::
      Vq cfg len ⟨a.off + 1, a.pushD, a.top⟩ top y V0) (spillS a top σ) := by
    cases ht : a.top <;> m7sem
  have hl := cloop_sem C env ω 7 "q_i" (pd 7) (fun j =>
    term3PC cfg ro (a.off + 1 + 3 * j) "q_ptr" ++
      [accAddPC (linTermPX cfg len (ts.getD j (0, 0)))]) FV (fun _ => spillS a top σ)
    (fun j => by simp [FV, Vq]) fun j _ => by
      simp only [FV, accN_succ]
      generalize spillS a top σ = τ
      m7sem
      simp [linTerm]
  rw [lin7PC_toACode, semL, hs]
  dsimp only
  rw [semL, ACode.sem]
  dsimp only
  rw [semL, show ("q_acc", AExpr.eval _ _ _ (al 0)) :: _ = FV 0 from rfl, hl]
  simp [FV, Vq, semL, ACode.sem, vset, AExpr.eval, look_cons, v, linBlock]

/-- **A run's meaning**: from the register file at the head of the arm, it ends normally with the
    run's products added to the top, `q_pc` past the terms; the store is not changed. -/
theorem run_sem (a : QAbs) (ts : List (Nat × Nat × Nat)) (top y : U256) (V0 : Vars) (σ : Store) :
    let k := a.off + 1 + 2 + 5 * ts.length
    semL C env ω (toACodeL (runPC cfg len ro (a.off + 1) ts))
      (("q_op", BitVec.ofNat 256 21) :: Vq cfg len ⟨a.off + 1, a.depth, a.top⟩ top y V0) σ =
    .next (("q_run_end", BitVec.ofNat 256 (cfg.progAddr + k)) ::
      ("q_count", BitVec.ofNat 256 ts.length) :: ("q_op", BitVec.ofNat 256 21) ::
      Vq cfg len ⟨k, a.depth, a.top⟩ (runAcc cfg len ((look V0 "r").getD 0) σ ts top) y V0) σ := by
  -- Strategy: the three statements before the loop are evaluated; the loop is `forIter_exact`
  -- with the top after `j` terms at iteration `j`; the empty post block changes nothing.
  intro k
  let FV : Nat → Vars := fun j => ("q_run_end", BitVec.ofNat 256 (cfg.progAddr + k)) ::
    ("q_count", BitVec.ofNat 256 ts.length) :: ("q_op", BitVec.ofNat 256 21) ::
    Vq cfg len ⟨a.off + 1 + 2 + 5 * j, a.depth, a.top⟩ (accN (fun i =>
      let t := ts.getD i (0, 0, 0)
      prodTerm cfg len ((look V0 "r").getD 0) σ (t.2.2, t.1, t.2.1)) j top) y V0
  have hst := forIter_exact (iterStep
    (fun j W τ => blockRes W (semL C env ω (toACodeL (runItemPC cfg len ro
      (a.off + 1 + 2 + 5 * j) (ts.getD j (0, 0, 0)))) W τ))
    (fun j W τ => blockRes W (.next W τ))) FV (fun _ => σ) (fun _ => True) ts.length 0
    (fun j _ _ => by
      simp only [iterStep, FV, accN_succ, runItemPC_toACode]
      m7sem
      simp [prodTerm])
  have hm : BitVec.ofNat 256 ts.length * 5#256 = BitVec.ofNat 256 (5 * ts.length) := by
    rw [Nat.mul_comm, BitVec.ofNat_mul]
  have h0 : ∀ e, e = BitVec.ofNat 256 (cfg.progAddr + k) → ("q_run_end", e) ::
      ("q_count", BitVec.ofNat 256 ts.length) :: ("q_op", BitVec.ofNat 256 21) ::
      Vq cfg len ⟨a.off + 1 + 2, a.depth, a.top⟩ top y V0 = FV 0 := by rintro _ rfl; rfl
  simp only [runPC_toACode, semL, ACode.sem]
  rw [show vset _ "q_pc" _ = ("q_count", BitVec.ofNat 256 ts.length) ::
    ("q_op", BitVec.ofNat 256 21) :: Vq cfg len ⟨a.off + 1 + 2, a.depth, a.top⟩ top y V0 by
      m7sem, h0 _ (by
        simp only [AExpr.eval, look_cons, Vq, Op2.eval, hm, Yul.bv_add, k, List.cons_append,
          String.reduceEq, ite_true, ite_false, Option.getD_some, Nat.add_assoc]), hst]
  simp [blockRes, FV, runAcc, k, restoreV, Vq]

end

end Midfall.Proofs.Algebra.Qvm
