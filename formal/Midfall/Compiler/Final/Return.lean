import Midfall.Compiler.Final.Helper

/-!
The final return stores one, returns exactly its 32 bytes, and preserves
the caller's world. The rejection path bypasses this return and exposes
the proof error. Apply commit or rollback at the same call boundary
used by the source-level verifier semantics.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Final

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  Outcome lookupFun hoist)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)
open Midfall.LoweringV2.Blocks

def stored (s : EvmState) (p : Nat) : EvmState :=
  {touchMemory s p 32 with memory := storeWord s.memory p 1}

def returned (s : EvmState) (p : Nat) : EvmState :=
  {touchMemory s p 32 with halted := some (.ret,readBytes s.memory p 32)}

def terminal (l : Layout) (s : EvmState) (bit : Bool) : EvmState :=
  let t := result l s bit
  if bit then returned (stored t l.result) l.result else t

def observed (s₀ : EvmState) (l : Layout) (s : EvmState) (bit : Bool) : Obs :=
  ⟨committedState s₀ (terminal l s bit),.halt⟩

variable {c : ExternalCalls} {g : ExternalGas} {l : Layout} {s t : EvmState}
  {f : FunEnv (Dialect c g)} {V : VEnv (Dialect c g)}

theorem store_step (p : Nat) (hp : p < 2^256) :
    ExecStmt (Dialect c g) f V s (.exprStmt (.builtin .mstore [num p,num 1])) V
      (stored s p) .normal := by
  have he : (Dialect c g).Builtin .mstore [word p,word 1] s
      (.ok [] (stored s (word p).toNat)) := rfl
  rw [word_nat hp] at he
  exact Step.exprStmt (Step.builtinOk (Step.argsCons
    (Step.argsCons Step.argsNil (number_eval _ _ _ 1)) (number_eval _ _ _ p)) he)

theorem return_step (p : Nat) (hp : p < 2^256) :
    ExecStmt (Dialect c g) f V s (.exprStmt (.builtin .ret [num p,num 32])) V
      (returned s p) .halt := by
  have he : (Dialect c g).Builtin .ret [word p,word 32] s
      (.halt (returned s (word p).toNat)) := rfl
  rw [word_nat hp] at he
  exact Step.exprStmtHalt (Step.builtinHalt (Step.argsCons
    (Step.argsCons Step.argsNil (number_eval _ _ _ 32)) (number_eval _ _ _ p)) he)

theorem run_finish (h : l.Fits) (hs : VEnv.get V "success" = some 1) :
    ExecStmts (Dialect c g) f V s (finish l) V (returned (stored s l.result) l.result) .halt := by
  have hp : l.result < 2^256 := by have := h.2.1; omega
  exact Step.seqCons (flag_ok hs proofError) (Step.seqCons (store_step l.result hp)
    (Step.seqStop (return_step l.result hp) (by decide)))

theorem terminal_ret (l : Layout) (s : EvmState) :
    (terminal l s true).halted = some (.ret,(natToBytesBE 1 32).data.toList) := by
  change some (HaltKind.ret,readBytes (storeWord (result l s true).memory l.result 1)
    l.result 32) = _
  rw [TraceReturn.readBytes_storeWord_one]
  rfl

theorem terminal_revert (l : Layout) (s : EvmState) :
    ∃ bs, (terminal l s false).halted = some (.revert,bs) :=
  result_revert l s

theorem terminal_world (l : Layout) (s : EvmState) (bit : Bool) :
    WorldEq s (terminal l s bit) := by
  have h := result_world l s bit
  cases bit <;> exact h

theorem accepts {s₀ : EvmState} (h : WorldEq s₀ s) (l : Layout) :
    Solidity.Yes s₀ (observed s₀ l s true) := by
  have hc : committedState s₀ (terminal l s true) = terminal l s true := by
    rw [committedState,terminal_ret]
    rfl
  rw [observed,hc]
  exact ⟨rfl,terminal_ret _ _,h.trans (terminal_world ..)⟩

theorem rejects (s₀ s : EvmState) (l : Layout) :
    Solidity.No s₀ (observed s₀ l s false) := by
  obtain ⟨_,h⟩ := terminal_revert l s
  exact Solidity.revert_no _ _ h

theorem observations {s₀ : EvmState} (h : WorldEq s₀ s) (l : Layout) (bit : Bool) :
    (Solidity.Yes s₀ (observed s₀ l s bit) ↔ bit = true) ∧
    (Solidity.No s₀ (observed s₀ l s bit) ↔ bit = false) := by
  cases bit with
  | false =>
    have hn := rejects s₀ s l
    exact ⟨⟨fun hy => (Solidity.no_not_yes s₀ hn hy).elim,by simp⟩,⟨fun _ => rfl,fun _ => hn⟩⟩
  | true =>
    have hy := accepts h l
    exact ⟨⟨fun _ => rfl,fun _ => hy⟩,⟨fun hn => (Solidity.no_not_yes s₀ hn hy).elim,by simp⟩⟩

variable {product : PairingProduct} {bit : Bool}

theorem run_terminal {f : FunEnv (Dialect (callsOf product) g)}
    {V : VEnv (Dialect (callsOf product) g)} (h : l.Fits) (hf : Routines l f)
    (hs : VEnv.get V "success" = some 1)
    (hv : pairingValidInput (input l s) = true) (ha : product (input l s) = bit) :
    ExecStmts (Dialect (callsOf product) g) f V s (pairing l ++ finish l) V
      (terminal l s bit) .halt := by
  have hp := run_pairing h hf hs hv ha
  cases bit with
  | true => exact Sequence.append hp (run_finish h hs)
  | false => exact Sequence.stop hp (by decide) _

#assert_axioms run_finish [propext, Quot.sound] native []
#assert_axioms terminal_ret [propext, Classical.choice, Quot.sound] native []
#assert_axioms terminal_world [propext] native []
#assert_axioms observations [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_terminal [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Final
