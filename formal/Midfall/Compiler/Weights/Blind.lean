import Midfall.Compiler.Weights.Square

/-! Evaluation of the sum over the blinding rows. The first term is
loaded before the loop. Its exit cursor points to the first public row. -/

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

structure Untouched (s t : EvmState) : Prop extends Frame s t where
  memory : t.memory = s.memory

variable {t u : EvmState} {xs : List FrR}

theorem Untouched.refl (s : EvmState) : Untouched s s := ⟨Frame.refl _,rfl⟩

theorem Untouched.touch (s : EvmState) (p : Nat) : Untouched s (touchMemory s p 32) :=
  ⟨⟨Yul.Bridge.WorldEq.refl _,rfl,rfl⟩,rfl⟩

theorem Untouched.trans (h : Untouched s t) (k : Untouched t u) : Untouched s u :=
  ⟨h.toFrame.trans k.toFrame, k.memory.trans h.memory⟩

theorem Untouched.writes (h : Untouched s t) (p q : Nat) : Writes s t p q :=
  ⟨h.toFrame,fun _ _ => congrFun h.memory _⟩

theorem Untouched.heap (h : Untouched s t) (p : Nat) : heap t p = heap s p := by
  rw [Direct.heap, Direct.heap, h.memory]

theorem Untouched.stored (h : Untouched s t) (hs : stored s p xs) : stored t p xs :=
  fun i v hi => (h.heap _).trans (hs i v hi)

def summing (V : Vars) (w : Config) (x xn omega common acc : FrR) (p : Nat) : Vars :=
  ("l_i_cptr_end",word w.zero)::blindVars V w x xn omega common acc p

variable {acc : FrR}

theorem blind_step (hr : V.get "r" = some (word r)) (hb : p < 2^256)
    (hv : heap s p = frWord value) :
    One f (summing V w x xn omega common acc p) s (.block Config.blindBody)
      (summing V w x xn omega common (acc+value) p) (touchMemory s p 32) := by
  refine Sequence.scope (W := summing V w x xn omega common (acc+value) p) ?_ (restore_keep rfl)
  unfold Config.blindBody
  refine Step.seqCons (assign _ (plus (x := acc) hr (Step.var rfl)
    (deref (Step.var rfl) hb hv))) ?_
  exact Step.seqNil

theorem blind_tick :
    One f (summing V w x xn omega common acc p) s (.block Config.blindPost)
      (summing V w x xn omega common acc (p+32)) s := by
  refine Sequence.scope (W := summing V w x xn omega common acc (p+32)) ?_ (restore_keep rfl)
  unfold Config.blindPost
  exact Step.seqCons (assign _ (add (p := p) (Step.var rfl) (number_eval _ _ _ 32))) Step.seqNil

theorem blind_loop (f : FunEnv (Dialect c gas)) (hr : V.get "r" = some (word r)) (hf : Fits w)
    (hp : p+32*xs.length=w.zero) (hs : stored s p xs) (x xn omega common acc : FrR) :
    ∃ t, Loop f (summing V w x xn omega common acc p) s Config.blindTest Config.blindPost
      Config.blindBody (summing V w x xn omega common (xs.foldl (·+·) acc) w.zero) t ∧
      Untouched s t := by
  have hb := hf.bounds.2.2.1.trans hf.bounds.2.2.2
  induction xs generalizing s p acc with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hp
    subst p
    exact ⟨s,Step.loopDone (lt_false (p := w.zero) (q := w.zero) (Step.var rfl) (Step.var rfl)
      le_rfl hb) rfl, Untouched.refl _⟩
  | cons v vs ih =>
    obtain ⟨hv,ht⟩ := stored_cons.mp hs
    rw [List.length_cons] at hp
    obtain ⟨u,he,hw⟩ := ih (p := p+32) (by omega) (ht.touch p) (acc+v)
    refine ⟨u,?_,(Untouched.touch _ _).trans hw⟩
    exact iter (lt_true (p := p) (q := w.zero) (Step.var rfl) (Step.var rfl)
      (by omega) hb) (blind_step hr (by omega) hv) blind_tick he

theorem blind_exec (f : FunEnv (Dialect c gas)) (hr : V.get "r" = some (word r)) (hf : Fits w)
    (hlen : xs.length+2=w.m) (hs : stored s (w.d+32) (value::xs))
    (x xn omega common : FrR) :
    ∃ t, Run f (secondVars V w x xn omega common w.stop) s w.blind
      (blindVars V w x xn omega common (xs.foldl (·+·) value) w.zero) t ∧ Untouched s t := by
  obtain ⟨hv,ht⟩ := stored_cons.mp hs
  have hzero : w.d+64+32*xs.length = w.zero := by unfold Config.zero; omega
  have hb := hf.bounds.2.2.1.trans hf.bounds.2.2.2
  have h64 : w.d+32+32 = w.d+64 := by omega
  rw [h64] at ht
  let u := touchMemory s (w.d+32) 32
  obtain ⟨t,he,hw⟩ := blind_loop ([]::f) hr hf hzero (ht.touch (w.d+32)) x xn omega common value
  have hi : Run ([]::f) (blindVars V w x xn omega common value (w.d+64)) u w.blindInit
      (summing V w x xn omega common value (w.d+64)) u := by
    unfold Config.blindInit
    refine Step.seqCons (declare _ (add (number_eval _ _ _ w.d) (number_eval _ _ _ (w.m*32)))) ?_
    rw [Nat.mul_comm w.m]
    exact Step.seqNil
  refine ⟨t,?_,(Untouched.touch _ _).trans hw⟩
  unfold Config.blind
  refine Step.seqCons (declare _ (deref (add (number_eval _ _ _ w.d) (number_eval _ _ _ 32))
    (by omega) hv)) ?_
  refine Step.seqCons (declare _ (add (number_eval _ _ _ w.d) (number_eval _ _ _ 64))) ?_
  exact Step.seqCons (scoped_for hi he (restore_pop rfl _)) Step.seqNil

#assert_axioms blind_exec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

