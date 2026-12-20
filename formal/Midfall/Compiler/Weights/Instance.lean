import Midfall.Compiler.Weights.Blind
import Midfall.Compiler.Weights.Conditional

/-! The public-instance loop consumes one calldata word and one weight
in each iteration. Their two cursors remain synchronized along the
full native zip, without relying on truncation. -/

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

def dotVars (V : Vars) (w : Config) (x xn omega common blind acc : FrR) (p q : Nat) : Vars :=
  [("instance_cptr_end",word (w.instanceBase+32*w.n)),("instance_cptr",word q)] ++
    publicVars V w x xn omega common blind acc p

def dot (xs ys : List FrR) (acc : FrR) :=
  (xs.zip ys).foldl (fun a e => a + e.1*e.2) acc

variable {blind acc z : FrR} {xs ys : List FrR}

theorem dot_step (hr : V.get "r" = some (word r)) (hp : p < 2^256) (hq : q < 2^256)
    (hz : heap s p = frWord z) (hv : wordFrom s.env.calldata q = frWord value) :
    One f (dotVars V w x xn omega common blind acc p q) s (.block Config.instanceBody)
      (dotVars V w x xn omega common blind (acc+value*z) p q) (touchMemory s p 32) := by
  refine Sequence.scope (W := dotVars V w x xn omega common blind (acc+value*z) p q) ?_ (restore_keep rfl)
  unfold Config.instanceBody
  refine Step.seqCons (assign _ (plus (x := acc) hr (Step.var rfl) (times hr
    (deref (Step.var rfl) hp hz) (cdata (Step.var rfl) hq hv)))) ?_
  rw [mul_comm z value]
  exact Step.seqNil

theorem dot_tick :
    One f (dotVars V w x xn omega common blind acc p q) s (.block Config.instancePost)
      (dotVars V w x xn omega common blind acc (p+32) (q+32)) s := by
  refine Sequence.scope (W := dotVars V w x xn omega common blind acc (p+32) (q+32)) ?_ (restore_keep rfl)
  unfold Config.instancePost
  refine Step.seqCons (assign _ (add (p := q) (Step.var rfl) (number_eval _ _ _ 32))) ?_
  exact Step.seqCons (assign _ (add (p := p) (Step.var rfl) (number_eval _ _ _ 32))) Step.seqNil

theorem dot_loop (f : FunEnv (Dialect c gas)) (hr : V.get "r" = some (word r)) (hf : Fits w)
    (he : xs.length = ys.length)
    (hp : p+32*xs.length=w.publicStop) (hq : q+32*xs.length=w.instanceBase+32*w.n)
    (hs : stored s p ys) (hi : Instances s q xs) (x xn omega common blind acc : FrR) :
    ∃ t, Loop f (dotVars V w x xn omega common blind acc p q) s
      Config.instanceTest Config.instancePost Config.instanceBody
      (dotVars V w x xn omega common blind (dot xs ys acc) w.publicStop (w.instanceBase+32*w.n)) t ∧
      Untouched s t := by
  have hb := lt_of_le_of_lt w.publicStop_le hf.bounds.2.2.2
  have hc := hf.input
  induction xs generalizing ys s p q acc with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hp hq
    subst p q
    exact ⟨s,Step.loopDone (lt_false (p := w.instanceBase+32*w.n) (q := w.instanceBase+32*w.n)
      (Step.var rfl) (Step.var rfl) le_rfl hc) rfl,Untouched.refl _⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      obtain ⟨hx,ht⟩ := hi.cons
      obtain ⟨hy,hu⟩ := stored_cons.mp hs
      simp only [List.length_cons] at hp hq he
      obtain ⟨u,hloop,hw⟩ := ih (p := p+32) (q := q+32) (Nat.succ.inj he) (by omega) (by omega)
        (hu.touch p) ht (acc+x*y)
      refine ⟨u,?_,(Untouched.touch _ _).trans hw⟩
      exact iter (lt_true (p := q) (q := w.instanceBase+32*w.n) (Step.var rfl) (Step.var rfl)
        (by omega) hc) (dot_step hr (by omega) (by omega) hy hx) dot_tick hloop

/-- The extra L₀ slot is consumed by `save`. A zero-length dot product
    reads no public scalar or weight. -/
theorem public_prefix {G : Type} {vk : VerifyingKey FrR G} {n : Nat}
    (h : stored s p (publicWeights vk x xn (max n 1)).toList) :
    stored s p (publicWeights vk x xn n).toList := by
  cases n with
  | zero =>
    rw [public_nodes]
    exact stored_nil _ _
  | succ n => rwa [max_eq_left (by omega : 1 ≤ n+1)] at h

theorem instance_exec (f : FunEnv (Dialect c gas)) (hr : V.get "r" = some (word r)) (hf : Fits w)
    {inst : Array FrR} (hn : inst.size = w.n) (hi : Instances s w.instanceBase inst.toList)
    {G : Type} (vk : VerifyingKey FrR G) (x xn omega common blind : FrR)
    (hs : stored s w.zero (publicWeights vk x xn w.n).toList) :
    ∃ t, Run f (blindVars V w x xn omega common blind w.zero) s w.evaluateInstance
      (publicVars V w x xn omega common blind (publicValue vk x xn inst) w.publicStop) t ∧ Untouched s t := by
  have hp : w.zero + 32*inst.toList.length = w.publicStop := by
    rw [Array.length_toList,hn,Config.publicStop]
  have hq : w.instanceBase+32*inst.toList.length=w.instanceBase+32*w.n := by rw [Array.length_toList,hn]
  obtain ⟨t,hl,hw⟩ := dot_loop ([]::f) hr hf
    (by rw [Array.length_toList,Array.length_toList,publicWeights_size,hn])
    hp hq hs hi x xn omega common blind 0
  have hdot : dot inst.toList (publicWeights vk x xn w.n).toList 0 = publicValue vk x xn inst := by
    rw [publicValue,hn]
    rfl
  rw [hdot] at hl
  have hinit : Run ([]::f) (publicVars V w x xn omega common blind 0 w.zero) s w.instanceInit
      (dotVars V w x xn omega common blind 0 w.zero w.instanceBase) s := by
    unfold Config.instanceInit
    refine Step.seqCons (declare _ (number_eval _ _ _ w.instanceBase)) ?_
    refine Step.seqCons (declare _ (add (p := w.instanceBase) (Step.var rfl) (number_eval _ _ _ (w.n*32)))) ?_
    rw [Nat.mul_comm w.n]
    exact Step.seqNil
  refine ⟨t,?_,hw⟩
  have hz : Eval f (blindVars V w x xn omega common blind w.zero) s (ylit 0) (frWord (0 : FrR)) s :=
    by rw [zero_word]; exact number_eval _ _ _ 0
  unfold Config.evaluateInstance
  refine Step.seqCons (declare _ hz) ?_
  refine Step.seqCons (scoped_for hinit hl ?_) Step.seqNil
  simp [restore,dotVars,publicVars,blindVars,secondVars,testVars,firstVars,squareVars]

#assert_axioms instance_exec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

