import Midfall.Compiler.Weights.Sweep

/-! Instantiate the loop judgment for the two generated bodies. The
first sweep writes exactly x−ω^i. The second reads either those same
words or their inverses according to the branch taken. -/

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

theorem first_sweep (hr : V.get "r" = some (word r)) (hf : Fits w) :
    Sweep f w (firstVars V w x xn omega) Config.denomExpr omega none (x-·) := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨rfl,rfl⟩, ?_, ?_⟩
  · intro s p z hp _
    have hb := hp.trans hf.bounds.2.2.2
    refine ⟨_,?_,Writes.put s p (frWord (x-z)),Writes.cell _⟩
    refine Sequence.scope (W := walking (firstVars V w x xn omega) p (z*omega)) ?_ (restore_keep rfl)
    unfold Config.sweepBody Config.denomExpr
    refine Step.seqCons (put (Step.var rfl) hb
      (minus (x := x) (y := z) hr (Step.var rfl) (Step.var rfl))) ?_
    exact Step.seqCons (assign _ (times (x := z) (y := omega) hr (Step.var rfl) (Step.var rfl))) Step.seqNil
  · intro s p z
    refine Sequence.scope (W := walking (firstVars V w x xn omega) (p+32) z) ?_ (restore_keep rfl)
    unfold Config.sweepPost
    exact Step.seqCons (assign _ (add (p := p) (Step.var rfl) (number_eval _ _ _ 32))) Step.seqNil

theorem second_sweep (hr : V.get "r" = some (word r)) (hf : Fits w) :
    Sweep f w (secondVars V w x xn omega (numerator xn weight)) Config.weightExpr omega
      (some (prepared x xn)) (slot x xn weight) := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨rfl,rfl⟩, ?_, ?_⟩
  · intro s p z hp h
    have hb := hp.trans hf.bounds.2.2.2
    let val := numerator xn weight * (prepared x xn z * z)
    refine ⟨store (touchMemory s p 32) p (frWord val),?_,
      (Writes.touch _ _ _ _).trans (Writes.put ..),?_⟩
    · refine Sequence.scope (W := walking (secondVars V w x xn omega (numerator xn weight)) p
        (z*omega)) ?_ (restore_keep rfl)
      unfold Config.sweepBody Config.weightExpr
      refine Step.seqCons (put (Step.var rfl) hb (times (x := numerator xn weight)
        (y := prepared x xn z * z) hr (Step.var rfl) (times hr
          (deref (Step.var rfl) hb (h _ rfl)) (Step.var rfl)))) ?_
      exact Step.seqCons (assign _ (times (x := z) (y := omega) hr (Step.var rfl) (Step.var rfl))) Step.seqNil
    · rw [Writes.cell, ← combine]
  · intro s p z
    refine Sequence.scope (W := walking (secondVars V w x xn omega (numerator xn weight)) (p+32) z) ?_
      (restore_keep rfl)
    unfold Config.sweepPost
    exact Step.seqCons (assign _ (add (p := p) (Step.var rfl) (number_eval _ _ _ 32))) Step.seqNil

theorem first_exec {G : Type} (vk : VerifyingKey FrR G) (hr : V.get "r" = some (word r))
    (hf : Fits w) (hb : heap s w.first = frWord (vk.domain.omegaInv ^ w.m)) :
    ∃ t, One f (firstVars V w x xn vk.domain.omega w.d) s (w.sweep Config.denomExpr)
        (firstVars V w x xn vk.domain.omega w.stop) t ∧
      Writes s t w.d w.stop ∧ stored t w.d ((nodes vk w).map (x-·)) :=
  sweep_exec (first_sweep hr hf) hf hb (by intro _ h; cases h)

theorem second_exec {G : Type} (vk : VerifyingKey FrR G) (hr : V.get "r" = some (word r))
    (hf : Fits w) (hb : heap s w.first = frWord (vk.domain.omegaInv ^ w.m))
    (hs : stored s w.d ((nodes vk w).map (prepared x xn))) :
    ∃ t, One f (secondVars V w x xn vk.domain.omega (numerator xn vk.domain.barycentricWeight) w.d)
        s (w.sweep Config.weightExpr)
        (secondVars V w x xn vk.domain.omega (numerator xn vk.domain.barycentricWeight) w.stop) t ∧
      Writes s t w.d w.stop ∧ stored t w.d ((nodes vk w).map (slot x xn vk.domain.barycentricWeight)) :=
  sweep_exec (second_sweep hr hf) hf hb (by intro _ h; cases h; exact hs)

#assert_axioms first_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms second_exec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

