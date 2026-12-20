import Midfall.Compiler.Coverage.Flow.PcsSimCallAccess

/-! A successful symbolic precompile call computes exactly the next point at the checked output. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

variable {call : Opening.Call} {point : Opening.Point}

theorem reads (call : Opening.Call) :
    Opening.readCall (yvar "success") call.body = some call := by cases call; rfl

theorem eval_call (hc : CallSafe call) (hs : get "success" s.vars = none)
    (hp : Opening.callPoints s.heap call = some point) :
    Opening.call s.machine (yvar "success") call.body =
      some (s.copy call.output point).machine := by
  obtain ⟨hi,ho⟩ := hc
  have hl : call.len < 2^256 := by have := hi.2; omega
  simp only [Opening.call,reads,State.machine,get_erase,hs,Option.map_none,
    hi.small,hl,ho.small,true_and,ite_true,Option.bind_eq_bind,Option.bind_some,hp]
  rfl

theorem Exec.invoke (hc : CallSafe call) (hs : get "success" s.vars = none)
    (hl : Loose s.vars) (hp : Opening.callPoints s.heap call = some point) :
    Exec ctx 35 s (.cond (yvar "success") call.body) (s.copy call.output point) := by
  refine ⟨rfl,⟨[],(List.append_nil _).symm,?_⟩,?_⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ =>
      change Option.map Opening.plain (Opening.call s.machine (yvar "success") call.body) = _
      rw [eval_call hc hs hp]; rfl
  · intro amb xs h ha
    have hv : "success" ∈ Access.keys xs := by
      rw [ha.vars.keys]
      exact List.mem_append_right _ amb.success
    apply (invoke_access hc hv).weaken _ (Nat.le_refl _)
    intro ys h' hy
    exact ⟨loose_aligned hl (Eq.trans hy ha.vars.keys), fun _ _ hx => by cases hx⟩

theorem Steps.invoke (hk : 35 ≤ k) (hc : CallSafe call) (hs : get "success" s.vars = none)
    (hl : Loose s.vars) (hp : Opening.callPoints s.heap call = some point) :
    Steps ctx d k s
      [PcsCode.invoke (ylit call.gasN) call.address call.input call.len (ylit call.output)]
      (s.copy call.output point) :=
  (Exec.invoke hc hs hl hp).steps (by decide) hk

#assert_axioms Steps.invoke [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
