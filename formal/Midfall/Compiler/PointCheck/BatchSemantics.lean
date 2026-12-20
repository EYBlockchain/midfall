import Midfall.Compiler.PointCheck.BatchExecution
import Midfall.Compiler.PointCheck.BatchReturn

/-! Complete successful and reverting executions for the fixed batch.
A full key copy absorbs both the scratch writes and memory expansion.
The key bytes themselves can be arbitrary. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.PointCheck.IVCBatch

open Midfall Midfall.Lowering
open YulSemantics (Step EvalExpr ExecStmt ExecStmts FunEnv VEnv)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic failResp)
open Midfall.Yul (PairingProduct g1MsmValidInput g1MsmOutput g1MsmRelation)
open Midfall.LoweringV2 (callsOf)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)
open BatchLayout

variable {product : PairingProduct} {gas : ExternalGas}
  (funs : FunEnv (Dialect (callsOf product) gas))
  (V : VEnv (Dialect (callsOf product) gas))
  {s t : EvmState} {cd : Bytes}


def finished (s : EvmState) : EvmState :=
  Opening.returned (populated s) 13952 5440 0 0 (Yul.g1PointBytes (0,0))

theorem success (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256)
    (hg : All cd positions) :
    ExecStmts (Dialect (callsOf product) gas) funs V s (code batched) V (finished s) .normal := by
  let f := YulSemantics.hoist (Dialect (callsOf product) gas) batched :: funs
  have hl := enough hg
  have len := lt_eval (size_eval f V hc) hn (y := 7876) (by decide)
  rw [decide_eq_false (Nat.not_lt.mpr hl)] at len
  have hv := (packed_valid hc hl).mpr hg
  have ho : g1MsmOutput (bytesAt (populated s) 13952 5440) =
      some (Yul.g1PointBytes (0,0)) := by
    rw [populated, ivc_input hc hl] at hv ⊢
    exact BatchMSM.frame_output (ivc_sizes hl) hv
  have innerRun : ExecStmts (Dialect (callsOf product) gas) f V s batched V (finished s) .normal :=
    Step.seqCons (Step.ifFalse len rfl)
      (Sequence.append (run_packed f V s) (Sequence.cons (guard_pass f V hv ho)))
  exact Sequence.cons (Sequence.scope innerRun (by simp [YulSemantics.restore]))

theorem failure (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256)
    (hb : ¬All cd positions) :
    ∃ t, ExecStmts (Dialect (callsOf product) gas) funs V s (code batched) V (reverted t) .halt ∧
      Yul.Bridge.WorldEq s t := by
  let f := YulSemantics.hoist (Dialect (callsOf product) gas) batched :: funs
  have len := lt_eval (size_eval f V hc) hn (y := 7876) (by decide)
  by_cases short : cd.size < 7876
  · rw [decide_eq_true short] at len
    have innerRun : ExecStmts (Dialect (callsOf product) gas) f V s batched V (reverted s) .halt :=
      Step.seqStop (Step.ifTrue len (by change (1 : U256) ≠ 0; decide)
        (reject_run f V s)) (by decide)
    exact ⟨s,Sequence.cons (Sequence.scope innerRun (by simp [YulSemantics.restore])),
      Yul.Bridge.WorldEq.refl _⟩
  · rw [decide_eq_false short] at len
    have hv := Bool.eq_false_iff.mpr (mt (packed_valid hc (Nat.le_of_not_lt short)).mp hb)
    let u := populated s
    let z := finishCall .staticcall u (failResp u) 13952 5440 0 0
    have innerRun : ExecStmts (Dialect (callsOf product) gas) f V s batched V (reverted z) .halt :=
      Step.seqCons (Step.ifFalse len rfl)
        (Sequence.append (run_packed f V s) (Sequence.cons (guard_fail f V hv)))
    have eq : Yul.Bridge.WorldEq s u := by
      unfold u populated
      rw [ivc_state s]
      exact Yul.Bridge.WorldEq.refl s
    exact ⟨z,Sequence.cons (Sequence.scope innerRun (by simp [YulSemantics.restore])),
      eq.trans (Yul.Bridge.finishCall_staticcall_worldEq ..)⟩

/-- The state transformation when loading a key payload at the IVC VK pointer. -/
def loadKey (n off : Nat) (bs : List UInt8) (s : EvmState) : EvmState :=
  {touchMemory s 13952 n with memory := copyInto s.memory 13952 off n bs}

theorem finished_state (s : EvmState) :
    finished s = {s with
      memory := (populated s).memory
      activeWords := (finished s).activeWords
      returndata := (Yul.g1PointBytes (0,0)).data.toList} := by
  have hx (u : EvmState) (b : Bytes) :
      Opening.returned u 13952 5440 0 0 b =
      {u with activeWords := (Opening.returned u 13952 5440 0 0 b).activeWords,
              returndata := b.data.toList} := by
    simp [Opening.returned, Opening.response, finishCall,
      touchMemory2, touchMemory, Yul.Bridge.ofOutcome]
    funext a
    simp [copyReturn]
  unfold finished populated
  rw [hx, ivc_state s]

theorem finished_active (s : EvmState) {n : Nat} (hn : 5440 ≤ n) :
    activeWordsAfter (finished s).activeWords.toNat 13952 n =
      activeWordsAfter s.activeWords.toNat 13952 n := by
  let u := touchMemory (populated s) 13952 5440
  have h0 := touch_covered u (p := 0) (n := 0) (base := 13952) (len := n)
    (by decide) (by omega) (by omega)
  have h1 := touch_covered (populated s) (p := 13952) (n := 5440) (base := 13952) (len := n)
    (by decide) (by omega) (by omega)
  exact h0.trans (h1.trans (ivc_active s hn))

theorem finished_erased (s : EvmState) {n : Nat} (hn : 5440 ≤ n)
    (off : Nat) (bs : List UInt8) :
    loadKey n off bs (finished s) = {loadKey n off bs s with
      returndata := (Yul.g1PointBytes (0,0)).data.toList} := by
  have mem : copyInto (finished s).memory 13952 off n bs = copyInto s.memory 13952 off n bs := by
    funext i
    by_cases hi : 13952 ≤ i ∧ i < 13952 + n
    · rw [copyInto,copyInto,ite_eq_left hi,ite_eq_left hi]
    · rw [copyInto,copyInto,ite_eq_right hi,ite_eq_right hi,finished_state]
      exact ivc_outside s i (by omega)
  unfold loadKey touchMemory
  rw [mem,finished_active s hn,finished_state]

#assert_axioms success [propext, Classical.choice, Quot.sound] native []
#assert_axioms failure [propext, Classical.choice, Quot.sound] native []
#assert_axioms finished_erased [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck.IVCBatch
