import Midfall.Compiler.Coverage.Flow.PcsSimSequence

/-! Block closure restores both environments. The common size budget covers nested scopes. -/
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

open YulSemantics (hoist)

theorem noFuncs (h : Opening.localOnly b = true) : hoist evm b = [] := by
  induction b with
  | nil => rfl
  | cons a rest ih =>
    simp only [Opening.localOnly,List.all_cons,Bool.and_eq_true] at h
    have ht := ih h.2
    unfold hoist at ht ⊢
    rw [List.filterMap_cons]
    cases a <;> first | exact ht | cases h.1

theorem Seq.block (hb : Seq ctx n s b t) : Exec ctx (n+1) s (.block b) (s.pop t) := by
  refine ⟨rfl,?_,?_⟩
  · obtain ⟨gs,hgs,hr⟩ := hb.replay
    refine ⟨gs,hgs,?_⟩
    intro w hw
    cases w with
    | zero => omega
    | succ w =>
      change Opening.block (Opening.execute ctx w) s.machine b = _
      rw [Opening.block,ite_eq_left hb.simple,hr w (by omega),State.pop_machine]
      rfl
  · intro amb xs h hs
    apply Access.Exec.block (after := Holds amb.push t)
    · rw [noFuncs hb.simple]
      exact hb.access hs.inner
    · exact fun _ _ ht => hs.pop ht

def Steps (ctx : Context) (d k : Nat) (s : State) (b : Body) (t : State) :=
  Seq ctx (k + count d b) s b t

theorem Steps.nil (hk : 1 ≤ k) : Steps ctx d k s [] s :=
  Seq.nil.cost (by omega)

theorem Steps.cost (h : Steps ctx d k s b t) (hk : k ≤ n) : Steps ctx d n s b t :=
  Seq.cost h (by omega)

theorem Steps.append (ha : Steps ctx d k s a t) (hb : Steps ctx d k t b u) :
    Steps ctx d k s (a ++ b) u := by
  unfold Steps
  rw [Budget.append]
  exact Seq.append ha hb (by omega) (by have := Budget.length d a; omega)

theorem Steps.cons (ha : Steps ctx d k s [st] t) (hb : Steps ctx d k t b u) :
    Steps ctx d k s (st::b) u := ha.append hb

theorem Exec.steps (h : Exec ctx n s st t) (hn : 1 ≤ n) (hk : n ≤ k) :
    Steps ctx d k s [st] t :=
  (h.one hn).cost (by have h' := Budget.length d [st]; rw [List.length_singleton] at h'; omega)

theorem Steps.block (h : Steps ctx d k s b t) (hk : 1 ≤ k) (hn : k+1 ≤ n) :
    Steps ctx (d+1) n s [.block b] (s.pop t) := by
  unfold Steps
  rw [Budget.block]
  exact ((Seq.block h).one (by omega)).cost (by omega)

theorem Steps.pcs (h : Steps ctx 62 k s b t) (hs : s.vars = []) (ht : s.table = [])
    (hk : k < 34000) : Access.Pcs b := by
  intro key fs xs env hv hr heap w hw
  let amb : Ambient := ⟨key,fs,Access.keys xs,env,hv,hr⟩
  have hp : Holds amb s xs heap := ⟨by rw [hs]; exact .nil rfl,by
    rw [ht]; exact fun _ _ hx => by cases hx⟩
  have hg : (s.pop t).vars = [] := by simp [State.pop,hs]
  exact (((Seq.block h).access hp) w (by omega)).weaken (fun _ _ hy => hy.same hg rfl)

theorem Steps.run (h : Steps ctx 64 k s b t) (hs : s.vars = []) (ht : t.vars = [])
    (hg : s.guards = []) (hk : k ≤ 4096) :
    Opening.run ctx (Opening.testFuel b) s.heap b = some (t.heap,t.guards) := by
  obtain ⟨gs,hgs,hr⟩ := Seq.replay h
  have he := hr (Opening.testFuel b) (Nat.add_le_add_right hk _)
  simp only [State.machine,hs,ht,erase,List.map_nil] at he
  rw [Opening.run,he,hgs,hg]
  rfl

#assert_axioms Steps.pcs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Steps.run [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
