import Midfall.Compiler.Batch.Pack
import Midfall.Compiler.Transcript.Memory

/-! Derive the native batching scalar including the zero-to-one rule. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Batch

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open Midfall.Yul YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  Outcome lookupFun hoist)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Direct (num word number_eval)
open Vm.Execution (Expr Stmt Block)
open Opening (Outside Frame store copy copy_read returned returned_bytes returned_outside
  returned_frame returned_buffer bytesAt_add Curve)
open Midfall.LoweringV2.Blocks

variable {G : Type}
variable {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {s t u : EvmState} {codec : G1Codec G} {a : Fr r} {p q n m : Nat}


variable {l : Layout} {V : VEnv (Dialect c gas)} {f : FunEnv (Dialect c gas)}

variable {digest : Word256} {x y left right : G}

def useHash (s : EvmState) : Prop :=
  s.env.keccakOf = fun bs => keccak256 (ByteArray.mk bs.toArray)

def touched (l : Layout) (s : EvmState) (d : Word256) :=
  touchMemory (message l s d) l.ptr 576

def sampled (a : Fr r) (V : VEnv (Dialect c gas)) : VEnv (Dialect c gas) :=
  (alphaName,frWord a) :: V

def nonzero (a : Fr r) : Fr r := if a = 0 then 1 else a

theorem correct_zero :
    ExecStmt (Dialect c gas) f (sampled a V) s
      (.cond (.builtin .iszero [.var alphaName]) [.assign [alphaName] (num 1)])
      (sampled (nonzero a) V) s .normal := by
  unfold nonzero
  split
  · rename_i h
    subst a
    have he : EvalExpr (Dialect c gas) f (sampled 0 V) s
        (.builtin .iszero [.var alphaName]) (.vals [1] s) :=
      Step.builtinOk (Step.argsCons Step.argsNil (Step.var rfl)) rfl
    refine Step.ifTrue he (by change (1 : U256) ≠ 0; decide)
      (Sequence.scope (W := sampled 1 V) ?_ ?_)
    · have hv : EvalExpr (Dialect c gas) ([]::f) (sampled 0 V) s (num 1)
          (.vals [frWord (1 : Fr r)] s) := by
        rw [LoweringV3.LagrangeRows.frWord_one]
        exact number_eval _ _ _ 1
      exact Step.seqCons (Step.assignVal (vars := [alphaName]) hv rfl) Step.seqNil
    · simp [sampled,YulSemantics.restore]
  · rename_i h
    exact Opening.guard_skipped (Step.var (show VEnv.get (D := Dialect c gas)
      (sampled a V) alphaName = some (frWord a) from rfl)) (Opening.frWord_ne_zero h) _

theorem run_hash (h : Fits l) (b : Live codec l s digest x y left right) (hh : useHash s) :
    EvalExpr (Dialect c gas) f (based l V) (message l s digest) digestExpr
      (.vals [keccak256 (preimage codec digest x y left right)] (touched l s digest)) := by
  let t := message l s digest
  have hb : EvalExpr (Dialect c gas) f (based l V) t ptr (.vals [word l.ptr] t) := Step.var rfl
  have he : EvalExpr (Dialect c gas) f (based l V) t digestExpr
      (.vals [t.env.keccakOf (readBytes t.memory (word l.ptr).toNat 576)]
        (touchMemory t (word l.ptr).toNat 576)) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ 576)) hb) rfl
  rw [Opening.word_val (by have := h.1; omega),show t.env = s.env from rfl,hh] at he
  rw [← b.bytes h]
  exact he

theorem run_challenge (h : Fits l) (b : Live codec l s digest x y left right) (hh : useHash s)
    (hr : V.get "r" = some (word r)) :
    ExecStmts (Dialect c gas) f (based l V) (message l s digest) challenge
      (sampled (alphaOf (p := r) keccak256 digest codec x y left right) (based l V))
      (touched l s digest) .normal := by
  let hash := keccak256 (preimage codec digest x y left right)
  let a := frOfDigest (p := r) hash
  have hr' : VEnv.get (D := Dialect c gas) (based l V) "r" = some (word r) := hr
  have he : EvalExpr (Dialect c gas) f (based l V) (message l s digest)
      (.builtin .mod [digestExpr,.var "r"]) (.vals [hash % word r] (touched l s digest)) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (Step.var hr'))
      (run_hash h b hh)) rfl
  rw [Parser.digest_word] at he
  refine Step.seqCons (V1 := sampled a (based l V))
    (Step.letVal (vars := [alphaName]) he rfl) ?_
  exact Step.seqCons correct_zero Step.seqNil


#assert_axioms correct_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_hash [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_challenge [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Batch
