import Midfall.Compiler.Coverage.Flow.PcsSimArithmetic

/-! Variable declarations, reassignment and guarded inverse calls update the paired state. -/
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

variable {a₀ b₀ : Vm.Term}

theorem declare (he : Opening.expression ctx s.machine n e = some v.value) :
    Opening.declare ctx s.machine n x e =
    some (Opening.plain (s.push x v).machine) := by
  have hb : Opening.bindLet ctx s.machine n x e = some (s.push x v).machine := by
    rw [Opening.bindLet,he]; rfl
  unfold Opening.declare
  split
  next => cases n <;> cases he
  next => rw [hb]; rfl

theorem Exec.init (he : Read ctx 0 s e v) : Exec ctx 257 s (ylet x e) (s.push x v) := by
  refine ⟨rfl,⟨[],(List.append_nil _).symm,?_⟩,?_⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ n => exact declare (he.replay n (by exact Nat.le_of_succ_le_succ hn))
  · intro amb xs h hs
    obtain ⟨w,hv,hw⟩ := he.access hs
    apply Access.Exec.init hw
    rintro _ _ ⟨rfl,rfl⟩
    exact hs.push hv

theorem Exec.assign (he : Read ctx 0 s e v) (hx : set x v s.vars = some ls) :
    Exec ctx 257 s (yset x e) {s with vars := ls} := by
  refine ⟨rfl,⟨[],(List.append_nil _).symm,?_⟩,?_⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      have h' : Vm.Execution.update x v.value s.machine.vars = some (erase ls) := by
        rw [State.machine,set_erase,hx]; rfl
      change Option.map Opening.plain (Opening.assign ctx s.machine n x e) = _
      simp only [Opening.assign,he.replay _ (Nat.le_of_succ_le_succ hn),Option.bind_eq_bind,
        Option.bind_some,h']
      rfl
  · intro amb xs h hs
    obtain ⟨w,hv,hw⟩ := he.access hs
    apply Access.Exec.assign hw
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨hs.vars.set hv hx,hs.table⟩

def State.inverse (s : State) (scratch : Nat) (x : String) (guard result : Vm.Term) : State :=
  ⟨(x,.field result)::s.vars, Opening.forget s.heap scratch 192, s.guards ++ [guard], []⟩

theorem Exec.inverse (he : Scalar ctx 0 s e a₀) (hc : ctx.inverses.lookup a₀ = some b₀) :
    Exec ctx 259 s (ylet x (ycall "scalar_inv" [e])) (s.inverse ctx.scratch x a₀ b₀) := by
  obtain ⟨v,hv,hv'⟩ := he
  refine ⟨rfl,⟨[a₀],rfl,?_⟩,?_⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      change Opening.inverse ctx s.machine n x e = _
      simp only [Opening.inverse,hv.replay n (by unfold layer; omega),Option.bind_eq_bind,
        Option.bind_some,hv',hc]
      rfl
  · intro amb xs h hs
    obtain ⟨w,_,hw⟩ := hv.access hs
    apply Access.Exec.init (amb.external.inverse hw (by decide) (d := 258) (by decide))
    rintro _ _ rfl
    exact ⟨.cons trivial hs.vars,fun _ _ h => by cases h⟩

theorem Steps.init (hk : 257 ≤ k) (he : Read ctx 0 s e v) :
    Steps ctx d k s [ylet x e] (s.push x v) := (Exec.init he).steps (by decide) hk

theorem Steps.assign (hk : 257 ≤ k) (he : Read ctx 0 s e v) (hx : set x v s.vars = some ls) :
    Steps ctx d k s [yset x e] {s with vars := ls} := (Exec.assign he hx).steps (by decide) hk

theorem Steps.inverse (hk : 259 ≤ k) (he : Scalar ctx 0 s e a₀)
    (hc : ctx.inverses.lookup a₀ = some b₀) :
    Steps ctx d k s [ylet x (ycall "scalar_inv" [e])] (s.inverse ctx.scratch x a₀ b₀) :=
  (Exec.inverse he hc).steps (by decide) hk

#assert_axioms Exec.init [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.assign [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.inverse [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
