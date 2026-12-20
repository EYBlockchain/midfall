import Midfall.Compiler.Coverage.Flow.PcsSimWrites

/-! Point copying uses a 128-byte checked range on both sides. -/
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

variable {point : Opening.Point}

theorem Exec.copy (he : Read ctx 0 s e (.known p)) (hf : Read ctx 0 s f (.known q))
    (hp : Safe p 128) (hq : Safe q 128) (hr : Opening.pointAt s.heap q = some point) :
    Exec ctx 261 s (yexpr (yop .mcopy [e,f,ylit g1Bytes])) (s.copy p point) := by
  refine ⟨rfl,⟨[],(List.append_nil _).symm,?_⟩,?_⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      have hn' : layer 0 ≤ n := by unfold layer; omega
      have hg := (Read.number (s := s) (ctx := ctx) (d := 0) (by decide) g1Bytes).replay n hn'
      change Option.map Opening.plain (Opening.action ctx s.machine n .mcopy [e,f,ylit g1Bytes]) = _
      simp only [Opening.action,Vm.Execution.arguments,Option.bind_eq_bind,
        Option.bind_some,he.replay n hn',hf.replay n hn',hg,pure,Opening.write,
        Reading.value,Vm.Execution.Value.concrete,hp.nat,hq.nat]
      simp only [State.machine,hr,Option.bind_some]
      rfl
  · intro amb xs h hs
    have hp' : Permissions.Range boundary (tag p).toNat (tag g1Bytes).toNat := by
      rw [hp.nat]; exact hp.range
    have hq' : Permissions.Range boundary (tag q).toNat (tag g1Bytes).toNat := by
      rw [hq.nat]; exact hq.range
    apply Access.Exec.effect (Access.Eval.copy (he.exact hs) (hf.exact hs)
      (.num g1Bytes (by decide)) (by decide) hp' hq' (d := 260) (by decide))
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨hs.vars,fun _ _ hx => by cases hx⟩

theorem Steps.copy (hk : 261 ≤ k) (he : Read ctx 0 s e (.known p)) (hf : Read ctx 0 s f (.known q))
    (hp : Safe p 128) (hq : Safe q 128) (hr : Opening.pointAt s.heap q = some point) :
    Steps ctx d k s [yexpr (yop .mcopy [e,f,ylit g1Bytes])] (s.copy p point) :=
  (Exec.copy he hf hp hq hr).steps (by decide) hk

#assert_axioms Steps.copy [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
