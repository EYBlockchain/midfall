import Midfall.Compiler.Final.Memory

/-!
The helper's fixed-arity calling convention and the four gapless memory
moves. All arithmetic in the Yul execution is over 256-bit words.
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

def params (l : Layout) (ret : U256) : List (String × U256) :=
  [("success",1),("lhs_mptr",word l.rhs),("rhs_mptr",word l.lhs),("ret",ret)]

def locals (l : Layout) (ret : U256) : List (String × U256) :=
  ("scratch",word l.scratch) :: params l ret

def init (l : Layout) : Block :=
  [.assign ["ret"] (.var "success"),
   .cond (.builtin .iszero [.var "ret"]) [.leave],
   .letDecl ["scratch"] (some (num l.scratch))]

def addOffset (n : Nat) : Expr := .builtin .add [.var "scratch",num n]

def copy (dst src : Expr) (n : Nat) : Stmt := .exprStmt (.builtin .mcopy [dst,src,num n])

def moves (l : Layout) : Block :=
  [copy (.var "scratch") (.var "lhs_mptr") 128,
   copy (addOffset 128) (num l.base) 256,
   copy (addOffset 384) (.var "rhs_mptr") 128,
   copy (addOffset 512) (num l.neg) 256]

variable {c : ExternalCalls} {g : ExternalGas} {l : Layout} {s t : EvmState}
  {f : FunEnv (Dialect c g)} {V : VEnv (Dialect c g)}

theorem iszero_one {name : String} (h : VEnv.get V name = some 1) :
    EvalExpr (Dialect c g) f V s (.builtin .iszero [.var name]) (.vals [0] s) :=
  Step.builtinOk (Step.argsCons Step.argsNil (Step.var h)) rfl

theorem flag_ok {name : String} (h : VEnv.get V name = some 1) (err : Nat) :
    ExecStmt (Dialect c g) f V s (requireFlag name err) V s .normal :=
  Step.ifFalse (iszero_one h) rfl

theorem flag_fail {name : String} (h : VEnv.get V name = some 0) (err : Nat)
    (hf : Solidity.HasFail f) :
    ExecStmt (Dialect c g) f V s (requireFlag name err) V (Solidity.reject s err) .halt := by
  have hz : EvalExpr (Dialect c g) f V s (.builtin .iszero [.var name]) (.vals [1] s) :=
    Step.builtinOk (Step.argsCons Step.argsNil (Step.var h)) rfl
  refine Step.ifTrue hz (by change (1 : U256) ≠ 0; decide)
    (Sequence.scope (W := V) ?_ (by simp [YulSemantics.restore]))
  exact Sequence.cons (Solidity.fail_call _ s (hf.push rfl) V err)

theorem run_init (f : FunEnv (Dialect c g)) (l : Layout) (s : EvmState) :
    ExecStmts (Dialect c g) f (params l 0) s (init l) (locals l 1) s .normal := by
  have ok : VEnv.get (D := Dialect c g) (params l 1) "ret" = some 1 := rfl
  refine Step.seqCons (V1 := params l 1) (st1 := s) ?_
    (Step.seqCons (Step.ifFalse (iszero_one ok) rfl) ?_)
  · have hs : EvalExpr (Dialect c g) f (params l 0) s (.var "success") (.vals [1] s) :=
      Step.var rfl
    exact Step.assignVal (D := Dialect c g) (vars := ["ret"]) hs rfl
  · exact Step.seqCons (Step.letVal (vars := ["scratch"]) (number_eval _ _ _ _) rfl) Step.seqNil

theorem run_copy {dst src : Expr} {p q n : Nat}
    (hd : EvalExpr (Dialect c g) f V s dst (.vals [word p] s))
    (hs : EvalExpr (Dialect c g) f V s src (.vals [word q] s))
    (hp : p < 2^256) (hq : q < 2^256) (hn : n < 2^256) :
    ExecStmt (Dialect c g) f V s (copy dst src n) V (move s p q n) .normal := by
  refine Step.exprStmt (Step.builtinOk (Step.argsCons (Step.argsCons
    (Step.argsCons Step.argsNil (number_eval _ _ _ n)) hs) hd) ?_)
  have h : (Dialect c g).Builtin .mcopy [word p, word q, word n] s
      (.ok [] (move s (word p).toNat (word q).toNat (word n).toNat)) := rfl
  rw [word_nat hp,word_nat hq,word_nat hn] at h
  exact h

theorem run_add (n : Nat) :
    EvalExpr (Dialect c g) f (locals l 1) s (addOffset n) (.vals [word (l.scratch+n)] s) := by
  rw [show word (l.scratch+n) = word l.scratch + word n from BitVec.ofNat_add _ _]
  have hv : EvalExpr (Dialect c g) f (locals l 1) s (.var "scratch")
      (.vals [word l.scratch] s) := Step.var rfl
  exact Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ n)) hv) rfl

theorem run_moves (f : FunEnv (Dialect c g)) (s : EvmState) (h : l.Fits) :
    ExecStmts (Dialect c g) f (locals l 1) s (moves l) (locals l 1) (prepared l s) .normal := by
  obtain ⟨hs,_,hr,hb,hl,hn,_⟩ := h
  refine Step.seqCons (run_copy (p := l.scratch) (q := l.rhs)
    (Step.var rfl) (Step.var rfl) (by omega) (by omega) (by decide)) ?_
  refine Step.seqCons (run_copy (run_add 128) (number_eval _ _ _ l.base)
    (by omega) (by omega) (by decide)) ?_
  refine Step.seqCons (run_copy (q := l.lhs) (run_add 384) (Step.var rfl)
    (by omega) (by omega) (by decide)) ?_
  exact Step.seqCons (run_copy (run_add 512) (number_eval _ _ _ l.neg)
    (by omega) (by omega) (by decide)) Step.seqNil

#assert_axioms flag_fail [propext, Quot.sound] native []
#assert_axioms run_init [propext, Quot.sound] native []
#assert_axioms run_moves [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Final
