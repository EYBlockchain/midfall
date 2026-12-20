import Midfall.Compiler.Coverage.Flow.PcsSimTable

/-! Whole-word and G₁ staging semantics on the symbolic and permissions heaps. -/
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

def State.write (s : State) (p : Nat) (v : Reading) (tab : Table := []) : State :=
  s.effect (Opening.insert s.heap p (.word v.value)) tab

def State.copy (s : State) (p : Nat) (point : Opening.Point) : State :=
  s.effect (Opening.insert s.heap p (.point point))

theorem Exec.write {tab : Table} (he : Read ctx 0 s e (.known p)) (hf : Read ctx 0 s f v)
    (hp : Safe p 32) (hw : ∀ v₀, v.Agrees v₀ → tab = [] ∨ ∃ q, v₀ = .number (tag q) ∧
      tab = (p,q)::s.table ∧ Fresh s.table p) :
    Exec ctx 260 s (yexpr (yop .mstore [e,f])) (s.write p v tab) := by
  refine ⟨rfl,⟨[],(List.append_nil _).symm,?_⟩,?_⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      have hn' : layer 0 ≤ n := by unfold layer; omega
      change Option.map Opening.plain (Opening.action ctx s.machine n .mstore [e,f]) = _
      simp only [Opening.action,Vm.Execution.arguments,Option.bind_eq_bind,
        Option.bind_some,he.replay n hn',hf.replay n hn',pure,Opening.write,
        Reading.value,Vm.Execution.Value.concrete,hp.nat,ite_true]
      rfl
  · intro amb xs h hs
    obtain ⟨w,hv,hw'⟩ := hf.access hs
    have hp' : Permissions.Range boundary (tag p).toNat 32 := by rw [hp.nat]; exact hp.range
    apply Access.Exec.effect (Access.Eval.store (he.exact hs) hw' (by decide) hp' (d := 259) (by decide))
    rintro _ _ ⟨rfl,rfl⟩
    rw [hp.nat]
    exact ⟨hs.vars,store_table hs.table hw hv⟩

theorem Steps.store (hk : 260 ≤ k) (he : Read ctx 0 s e (.known p)) (hf : Read ctx 0 s f v)
    (hp : Safe p 32) :
    Steps ctx d k s [yexpr (yop .mstore [e,f])] (s.write p v) :=
  (Exec.write he hf hp (fun _ _ => .inl rfl)).steps (by decide) hk

theorem Steps.stage (hk : 260 ≤ k) (he : Read ctx 0 s e (.known p))
    (hf : Read ctx 0 s f (.known q)) (hp : Safe p 32) (ht : Fresh s.table p) :
    Steps ctx d k s [yexpr (yop .mstore [e,f])] (s.write p (.known q) ((p,q)::s.table)) :=
  (Exec.write he hf hp (fun _ hv => .inr ⟨q,hv,rfl,ht⟩)).steps (by decide) hk

#assert_axioms Steps.stage [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
