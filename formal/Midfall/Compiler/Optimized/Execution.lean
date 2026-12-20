import Midfall.Compiler.Optimized.Deliver

/-! The optimized Direct block uses the same denominator check and
the same native success and rejection contract as the literal Direct
renderer. There is no assumption on the value of a runtime divisor. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)

open Direct (Build Layout Gates Write heap word prime_internal)
open Direct.Structured (Bindings Output Supported Setup Changes modified one_change
  extend extend_eval start covered equivalent equivalent_sound rows Delivered Matches)
open Vm.Execution (nativeRows specialize horner)

variable {b : Build} {B : Bindings} {O : Output} {y : FrR} {m : Memory}
  {fuel : Nat} {body : Block} {s t : EvmState} {ws : Cells}
  {c : ExternalCalls} {gas : ExternalGas}
  {outer : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)}


open Direct.Structured (guardBody guard_pass guard_fail guardValid native_correct)
open Direct (native compileGates)
open YulSemantics (Outcome)

def guardedCode (b : Build) (O : Output) (body : Block) : Block :=
  guardBody O ++ program b body

variable {G : Type} {vk : VerifyingKey FrR G}

theorem guarded (outer : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))
    (ok : verify fuel b B O body = true) (valid : guardValid B O = true)
    (ho : Direct.Structured.compile vk B.input = .ok O)
    (hg : compileGates vk.cs vk.cs.gates.toList = some b.gs)
    (h : Setup b B m y s)
    (htri : lagrangeTriple vk (B.input.x.eval m) (B.input.xn.eval m) = .ok (B.input.lagrange m)) :
    ∃ t o, ExecStmts (Dialect c gas) outer V s (guardedCode b O body) V t o ∧
      Matches b s t y (native vk (B.input.args m) (B.input.values vk.cs m)) o := by
  rw [guardedCode,native_correct ho hg m htri]
  by_cases good : O.good m
  · obtain ⟨u,hu,same⟩ := guard_pass outer V h.inputs valid good
    obtain ⟨t,ht,post,_⟩ := verify_sound ok (h.after same) outer V
    rw [ite_eq_left good]
    exact ⟨t,.normal,Sequence.append hu ht,.success
      ⟨post.main,post.buckets,(Changes.after same).trans post.frame⟩⟩
  · obtain ⟨t,ht,same⟩ := guard_fail outer V h.inputs valid good
    rw [ite_eq_right good]
    exact ⟨t,.halt,Sequence.stop ht (by decide) _,.inverse same⟩

theorem guarded_all (ok : verify fuel b B O body = true) (valid : guardValid B O = true)
    (ho : Direct.Structured.compile vk B.input = .ok O)
    (hg : compileGates vk.cs vk.cs.gates.toList = some b.gs) (h : Setup b B m y s)
    (htri : lagrangeTriple vk (B.input.x.eval m) (B.input.xn.eval m) = .ok (B.input.lagrange m))
    (hc : c.Functional) (hgas : gas.Functional) {W : VEnv (Dialect c gas)} {o : Outcome}
    (he : ExecStmts (Dialect c gas) outer V s (guardedCode b O body) W t o) :
    W = V ∧ Matches b s t y (native vk (B.input.args m) (B.input.values vk.cs m)) o := by
  obtain ⟨_,_,he',hm⟩ := guarded outer V ok valid ho hg h htri
  obtain ⟨rfl,rfl,rfl⟩ := ExecStmts.det (dialect_deterministic hc hgas) he he'
  exact ⟨rfl, hm⟩

theorem same_as_literal {cs : Source.Table} {fs : Block}
    (ok : verify fuel b B O body = true) (valid : guardValid B O = true)
    (literal : Direct.Structured.verify fuel cs b fs B O = true)
    (ho : Direct.Structured.compile vk B.input = .ok O)
    (hg : compileGates vk.cs vk.cs.gates.toList = some b.gs) (h : Setup b B m y s)
    (htri : lagrangeTriple vk (B.input.x.eval m) (B.input.xn.eval m) = .ok (B.input.lagrange m))
    (outer : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) (hr : V.get "r" = some (word r)) :
    ∃ t₁ t₂ o, ExecStmts (Dialect c gas) outer V s (guardedCode b O body) V t₁ o ∧
      ExecStmts (Dialect c gas) outer V s (Direct.Structured.guardedCode cs b fs O) V t₂ o ∧
      t₁.halted = t₂.halted ∧
      (o = .normal → heap t₁ b.dest = heap t₂ b.dest ∧
        ∀ i ∈ b.layout.buckets, heap t₁ (b.layout.bucket i) = heap t₂ (b.layout.bucket i)) := by
  obtain ⟨t₁,o₁,h₁,p₁⟩ := guarded outer V ok valid ho hg h htri
  obtain ⟨t₂,o₂,h₂,p₂⟩ := Direct.Structured.guarded outer V literal valid ho hg hr h htri
  generalize native vk _ _ = result at p₁ p₂
  cases p₁ with
  | inverse h₁' =>
    cases p₂ with
    | inverse h₂' => exact ⟨_,_,_,h₁,h₂,by rw [h₁',h₂'],by intro bad; contradiction⟩
  | success q₁ =>
    cases p₂ with
    | success q₂ =>
      refine ⟨_,_,_,h₁,h₂,?_,fun _ => ⟨q₁.main.trans q₂.main.symm,?_⟩⟩
      · rw [q₁.frame.state,q₂.frame.state]
      · intro i hi
        exact (q₁.buckets i hi).trans (q₂.buckets i hi).symm

#assert_axioms guarded [propext, Classical.choice, Quot.sound] native []
#assert_axioms guarded_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms same_as_literal [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

