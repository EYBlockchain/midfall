import Midfall.Compiler.Weights.Instance
import Midfall.Compiler.Weights.Triple

/-! Materialize every output before leaving the block. All three final
loads occur before any of the six output stores. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun restore)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst (yop yvar ylit yexpr ylet yset ysetN yif yfor ycall)
open Direct (word num heap number_eval)
open Opening (store Frame)
open Source (Body)

variable {c : ExternalCalls} {gas : ExternalGas} {f : FunEnv (Dialect c gas)}
    {V : VEnv (Dialect c gas)} {s : EvmState} {w : Config} {p q i : Nat}
    {x xn omega base weight common value : FrR}

def writeAll (s : EvmState) (p : Nat) : List FrR → EvmState
  | [] => s
  | x::xs => writeAll (store s p (frWord x)) (p+32) xs

theorem writeAll_correct (s : EvmState) (p : Nat) (xs : List FrR) :
    Writes s (writeAll s p xs) p (p+32*xs.length) ∧ stored (writeAll s p xs) p xs := by
  induction xs generalizing s p with
  | nil => exact ⟨Writes.refl ..,stored_nil _ _⟩
  | cons x xs ih =>
    obtain ⟨hw,hs⟩ := ih (store s p (frWord x)) (p+32)
    rw [writeAll,List.length_cons,show p+32*(xs.length+1)=p+32+32*xs.length by omega]
    exact ⟨(Writes.put ..).merge hw (by omega) (by omega),
      stored_cons.mpr ⟨(hw.word (.inl le_rfl)).trans (Writes.cell _),hs⟩⟩

def outputs (xn : FrR) (tri : LagrangeTriple FrR) (value : FrR) :=
  [xn,(xn-1)⁻¹,tri.lLast,tri.lBlind,tri.l0,value]

def finalVars (V : Vars) (w : Config) (x xn omega common : FrR) (tri : LagrangeTriple FrR)
    (value : FrR) : Vars :=
  [("l_0",frWord tri.l0), ("l_last",frWord tri.lLast), ("x_n_minus_1_inv",frWord (xn-1)⁻¹)] ++
    publicVars V w x xn omega common tri.lBlind value w.publicStop

theorem restore_final (w : Config) (x xn omega common : FrR) (tri : LagrangeTriple FrR)
    (value : FrR) : restore V (finalVars V w x xn omega common tri value) = V := by
  simp [restore,finalVars,publicVars,blindVars,secondVars,testVars,firstVars,squareVars,Nat.add_assoc]

def readsForSave (s : EvmState) (w : Config) :=
  touchMemory (touchMemory (touchMemory s w.stop 32) w.d 32) w.zero 32

theorem save_exec (f : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) (hf : Fits w)
    (x xn omega common : FrR) (tri : LagrangeTriple FrR) (value : FrR)
    (hi : heap s w.stop = frWord (xn-1)⁻¹)
    (hl : heap s w.d = frWord tri.lLast) (hz : heap s w.zero = frWord tri.l0) :
    ∃ t, Run f (publicVars V w x xn omega common tri.lBlind value w.publicStop) s w.save
        (finalVars V w x xn omega common tri value) t ∧
      Writes s t w.out (w.out+192) ∧ stored t w.out (outputs xn tri value) := by
  have hb := hf.bounds
  have ho := hf.out
  have ht : Untouched s (readsForSave s w) :=
    (Untouched.touch _ _).trans ((Untouched.touch _ _).trans (Untouched.touch _ _))
  obtain ⟨hw,hs⟩ := writeAll_correct (readsForSave s w) w.out (outputs xn tri value)
  refine ⟨_,?_,(ht.writes w.out (w.out+192)).trans hw,hs⟩
  unfold Config.save
  refine Step.seqCons (declare _ (deref (Step.var rfl) hb.2.2.2 hi)) ?_
  refine Step.seqCons (declare _ (deref (number_eval _ _ _ w.d) (by omega) hl)) ?_
  have haddr : w.d+w.m*32 = w.zero := by rw [Nat.mul_comm w.m]; rfl
  have hload : Eval f
      (("l_last",frWord tri.lLast)::("x_n_minus_1_inv",frWord (xn-1)⁻¹)::
       publicVars V w x xn omega common tri.lBlind value w.publicStop)
      (touchMemory (touchMemory s w.stop 32) w.d 32) (yop .add [ylit w.d,ylit (w.m*32)])
      (word w.zero) (touchMemory (touchMemory s w.stop 32) w.d 32) := by
    rw [← haddr]
    exact add (number_eval _ _ _ w.d) (number_eval _ _ _ _)
  refine Step.seqCons (declare _ (deref hload (by omega) hz)) ?_
  refine Step.seqCons (put (number_eval _ _ _ w.out) (by omega) (Step.var (v := frWord xn) rfl)) ?_
  refine Step.seqCons (put (number_eval _ _ _ (w.out+32)) (by omega)
    (Step.var (v := frWord (xn-1)⁻¹) rfl)) ?_
  refine Step.seqCons (put (number_eval _ _ _ (w.out+64)) (by omega)
    (Step.var (v := frWord tri.lLast) rfl)) ?_
  refine Step.seqCons (put (number_eval _ _ _ (w.out+96)) (by omega)
    (Step.var (v := frWord tri.lBlind) rfl)) ?_
  refine Step.seqCons (put (number_eval _ _ _ (w.out+128)) (by omega)
    (Step.var (v := frWord tri.l0) rfl)) ?_
  refine Step.seqCons (put (number_eval _ _ _ (w.out+160)) (by omega)
    (Step.var (v := frWord value) rfl)) ?_
  exact Step.seqNil

#assert_axioms restore_final [propext, Classical.choice, Quot.sound] native []
#assert_axioms save_exec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

