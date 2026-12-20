import Midfall.Compiler.Weights.Square

/-! Both Lagrange sweeps use the same loop judgment. The first has no
input requirement. The second requires an initialized word at each
iteration, including when the common multiplier is zero. -/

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

def walking (stack : Nat → Vars) (p : Nat) (root : FrR) : Vars :=
  ("pow_of_omega",frWord root) :: stack p

structure Sweep (f : FunEnv (Dialect c gas)) (w : Config) (stack : Nat → Vars)
    (e : Expr) (omega : FrR) (read : Option (FrR → FrR)) (write : FrR → FrR) : Prop where
  length : ∀ p q, (stack p).length = (stack q).length
  test : ∀ (p : Nat) (z : FrR), VEnv.get (D := Dialect c gas) (walking stack p z) "mptr" = some (word p) ∧
    VEnv.get (D := Dialect c gas) (walking stack p z) "mptr_end" = some (word w.stop)
  step : ∀ (s : EvmState) (p : Nat) (z : FrR), p < w.stop →
    (∀ g, read = some g → heap s p = frWord (g z)) →
    ∃ u, One f (walking stack p z) s (.block (Config.sweepBody e))
      (walking stack p (z*omega)) u ∧ Writes s u p (p+32) ∧ heap u p = frWord (write z)
  tick : ∀ (s : EvmState) (p : Nat) (z : FrR),
    One f (walking stack p z) s (.block Config.sweepPost) (walking stack (p+32) z) s

variable {stack : Nat → Vars} {e : Expr} {read : Option (FrR → FrR)} {write : FrR → FrR}

theorem Sweep.loop (h : Sweep f w stack e omega read write) (hf : Fits w)
    (n : Nat) (hp : p+32*n=w.stop)
    (hr : ∀ g, read = some g → stored s p ((powers base omega n).map g)) :
    ∃ t endRoot, Loop f (walking stack p base) s Config.sweepTest Config.sweepPost (Config.sweepBody e)
        (walking stack w.stop endRoot) t ∧ Writes s t p w.stop ∧
      stored t p ((powers base omega n).map write) := by
  have hb := hf.bounds.2.2.2
  induction n generalizing s p base with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at hp
    subst p
    obtain ⟨hm,he⟩ := h.test w.stop base
    exact ⟨s,base,Step.loopDone (lt_false (Step.var hm) (Step.var he) le_rfl hb) rfl,
      Writes.refl .., stored_nil _ _⟩
  | succ n ih =>
    rw [powers_cons] at hr ⊢
    obtain ⟨hm,he⟩ := h.test p base
    obtain ⟨u,hstep,hw,hval⟩ := h.step s p base (by omega)
      (fun g hg => (stored_cons.mp (hr g hg)).1)
    have ht : ∀ g, read = some g → stored u (p+32) ((powers (base*omega) omega n).map g) :=
      fun g hg => hw.preserve (.inr le_rfl) (stored_cons.mp (hr g hg)).2
    obtain ⟨t,z,hloop,hw',hs⟩ := ih (by omega : p+32+32*n=w.stop) ht
    refine ⟨t,z,?_,hw.merge hw' (by omega) (by omega),?_⟩
    · exact iter (lt_true (p := p) (q := w.stop) (Step.var hm) (Step.var he) (by omega) hb) hstep (h.tick ..) hloop
    · exact stored_cons.mpr ⟨(hw'.word (.inl le_rfl)).trans hval,hs⟩

theorem sweep_exec (h : Sweep ([]::f) w stack e omega read write) (hf : Fits w)
    (hx : heap s w.first = frWord base)
    (hr : ∀ g, read = some g → stored s w.d ((powers base omega w.count).map g)) :
    ∃ t, One f (stack w.d) s (w.sweep e) (stack w.stop) t ∧
      Writes s t w.d w.stop ∧ stored t w.d ((powers base omega w.count).map write) := by
  have hi : Run ([]::f) (stack w.d) s w.sweepInit (walking stack w.d base) (touchMemory s w.first 32) :=
    Sequence.cons (declare _ (deref (number_eval _ _ _ _) hf.read_bounds.2.2.1 hx))
  obtain ⟨t,z,hl,hw,hv⟩ := h.loop (base := base) (s := touchMemory s w.first 32) hf
    w.count (p := w.d) rfl (fun g hg => (hr g hg).touch _)
  refine ⟨t,?_,(Writes.touch _ _ _ _).trans hw,hv⟩
  unfold Config.sweep
  exact scoped_for hi hl (restore_pop (h.length ..) _)

#assert_axioms Sweep.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms sweep_exec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

