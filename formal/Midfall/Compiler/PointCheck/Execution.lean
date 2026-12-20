import Midfall.Compiler.PointCheck.External

/-!
Execution certificates for copying a single raw point from calldata, writing
a zero scalar and checking the result of G1MSM. The source offset may be
either the loop variable or a literal.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.PointCheck

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.Yul (PairingProduct bytesAppend g1Of? g1PointMsmValid g1MsmPairs? g1MsmValidInput
  g1MsmOutput g1MsmRelation)
open Midfall.LoweringV2 (callsOf)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)

variable {product : PairingProduct} {gas : ExternalGas}
  {funs : FunEnv (Dialect (callsOf product) gas)}
  {V : VEnv (Dialect (callsOf product) gas)}
  {s t : EvmState} {dst p : Nat} {cd : Bytes}

theorem run_copy {src : Expr}
    (hs : EvalExpr (Dialect (callsOf product) gas) funs V s src (.vals [word p] s))
    (hd : dst+160 ≤ 2^256) (hp : p < 2^256) :
    ExecStmt (Dialect (callsOf product) gas) funs V s (copy dst src) V (copied s dst p)
      .normal := by
  refine Step.exprStmt (Step.builtinOk (Step.argsCons (Step.argsCons
    (Step.argsCons Step.argsNil (number_eval _ _ _ 128)) hs) (number_eval _ _ _ dst)) ?_)
  have h : (Dialect (callsOf product) gas).Builtin .calldatacopy
      [word dst,word p,word 128] s (.ok [] (copied s (word dst).toNat (word p).toNat)) := rfl
  rw [word_nat (n := dst) (by omega), word_nat hp] at h
  exact h

theorem run_zero (hd : dst+160 ≤ 2^256) (p : Nat) :
    ExecStmt (Dialect (callsOf product) gas) funs V (copied s dst p) (zero dst) V
      (prepared s dst p) .normal := by
  refine Step.exprStmt (Step.builtinOk (Step.argsCons
    (Step.argsCons Step.argsNil (number_eval _ _ _ 0)) (number_eval _ _ _ (dst+128))) ?_)
  let t := copied s dst p
  let i := (word (dst+128)).toNat
  have h : (Dialect (callsOf product) gas).Builtin .mstore
      [word (dst+128),word 0] t
      (.ok [] {touchMemory t i 32 with memory := storeWord t.memory i 0}) := rfl
  dsimp only [i] at h
  rw [word_nat (n := dst+128) (by omega)] at h
  exact h

theorem run_point {src : Expr}
    (hs : EvalExpr (Dialect (callsOf product) gas) funs V s src (.vals [word p] s))
    (hd : dst+160 ≤ 2^256) (hc : s.env.calldata = cd.data.toList)
    (hp : p+128 ≤ cd.size) (hn : cd.size < 2^256) :
    Checks funs V s dst (point dst src) (ValidAt cd p) := by
  have testExec := test_run funs V (prepared s dst p) hd
  rw [prepared_valid hc hp] at testExec
  have h₁ := run_copy hs hd (by omega)
  have h₂ := run_zero (s := s) (funs := funs) (V := V) hd p
  have frame := prepared_frame s p hd
  cases testExec with
  | pass good run hf =>
    exact .pass good (Step.seqCons h₁ (Step.seqCons h₂ (Sequence.cons run))) (frame.trans hf)
  | fail bad run hf =>
    exact .fail bad (Step.seqCons h₁ (Step.seqCons h₂ (Sequence.cons run))) (frame.trans hf)

theorem Checks.append {a b : Block} {P Q : Prop} (ha : Checks funs V s dst a P)
    (hb : ∀ t, Frame dst s t → Checks funs V t dst b Q) :
    Checks funs V s dst (a ++ b) (P ∧ Q) := by
  cases ha with
  | fail hp run h =>
    exact .fail (fun z => hp z.1) (Sequence.stop run (by decide) b) h
  | pass hp run h =>
    cases hb _ h with
    | pass hq run' h' =>
      exact .pass ⟨hp,hq⟩ (Sequence.append run run') (h.trans h')
    | fail hq run' h' =>
      exact .fail (fun z => hq z.2) (Sequence.append run run') (h.trans h')

theorem Checks.scope {b : Block} {P : Prop}
    (run : Checks (YulSemantics.hoist _ b :: funs) V s dst b P) :
    Checked dst s P (fun t o => ExecStmt (Dialect (callsOf product) gas) funs V s
      (.block b) V t o) := by
  cases run with
  | pass hp he h => exact .pass hp (Sequence.scope he (by simp [YulSemantics.restore])) h
  | fail hp he h => exact .fail hp (Sequence.scope he (by simp [YulSemantics.restore])) h

#assert_axioms run_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checks.append [propext, Quot.sound] native []
#assert_axioms Checks.scope [propext, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck
