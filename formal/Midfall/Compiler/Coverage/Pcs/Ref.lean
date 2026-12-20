import Midfall.Compiler.Coverage.Pcs.Banks

/-! Native slot and rotation of every generator query, independent of its physical address. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw Allocation.columns_lawful
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {a : PcsQuerySource} {d : Data}


def ref (s : Streams) : PcsQuerySource → Slot × Int
  | .advice q => (some (.advice 0 q.column),q.rotation)
  | .committedInstance q => (some (.instance_ 0 q.column),q.rotation)
  | .permutationZ i .cur => (some (.permProduct 0 i),0)
  | .permutationZ i .next => (some (.permProduct 0 i),1)
  | .permutationZ i .last => (some (.permProduct 0 i),s.rotation)
  | .lookupMultiplicity i => (some (.lookupM 0 i),0)
  | .lookupHelper i j => (some (.lookupHelper 0 i j),0)
  | .lookupAccumulator i r => (some (.lookupAcc 0 i),r)
  | .trash i => (some (.trash 0 i),0)
  | .fixed q => (some (.fixed q.column),q.rotation)
  | .permutationCommon c => (some (.sigma (s.columns.idxOf c)),0)
  | .linearization => (none,0)

def go (s : Streams) (d : Data) (a : PcsQuerySource) :=
  (queryFromPlan a s.metadata d).toOption.getD (Query.new g1Identity 0 d.computedQuotientEval)

structure Linked (s : Streams) (d : Data) (a : PcsQuerySource) : Prop where
  ok : queryFromPlan a s.metadata d = .ok (go s d a)
  ptr : address d (ref s a).1 = some (go s d a).comm
  rot : (go s d a).rotation = (ref s a).2

theorem link {p : EcPoint} {r : Int} {v : Generator.Word}
    (ok : queryFromPlan a s.metadata d = .ok (Query.new p r v))
    (ptr : address d (ref s a).1 = some p) (hr : r = (ref s a).2) : Linked s d a := by
  have he : go s d a = Query.new p r v := by unfold go; rw [ok]; rfl
  exact ⟨ok.trans (congrArg Except.ok he.symm),by rw [he]; exact ptr,by rw [he]; exact hr⟩

structure Available (s : Streams) (d : Data) : Prop where
  separated : (Flow.commitments d).Nodup
  identity : d.committedInstanceComms = [g1Identity]
  size : d.permutationZComms.length = s.sets
  links : ∀ a ∈ s.pcs, Linked s d a

theorem Available.proper (h : Available s d) : Proper s (go s d) := by
  intro x hx ha
  have hh : address d (some (.instance_ 0 0)) = some g1Identity := by
    simp [address,h.identity]
  have he := injective h.separated ((h.links _ hx).ptr.trans (congrArg some ha)) hh
  cases x <;> simp [ref] at he
  · rfl
  · rename_i i k
    cases k <;> simp at he

theorem Available.single (h : Available s d) (nd : (s.pcs.map (ref s)).Nodup) :
    Unique (s.pcs.map (go s d)) := by
  rw [Unique,List.map_map]
  apply sub_inj _ nd
  intro x hx y hy he
  have h₁ : (go s d x).comm = (go s d y).comm := congrArg Prod.fst he
  have h₂ : (go s d x).rotation = (go s d y).rotation := congrArg Prod.snd he
  exact Prod.ext
    (injective h.separated (((h.links x hx).ptr).trans (congrArg some h₁)) (h.links y hy).ptr)
    ((h.links x hx).rot.symm.trans (h₂.trans (h.links y hy).rot))

theorem instance_slot (s : Streams) (d : Data) (x : PcsQuerySource) (hx : Linked s d x)
    {i : Nat} {r : Int} (he : ref s x = (some (.permProduct 0 i),r))
    {p : EcPoint} (hp : d.permutationZComms[i]? = some p) :
    site (go s d x) = (p,r) := by
  have h := hx.ptr
  rw [he] at h
  exact Prod.ext (Option.some.inj (h.symm.trans hp))
    (hx.rot.trans (congrArg Prod.snd he))

end Pcs


#assert_axioms Pcs.link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Available.proper [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Available.single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.instance_slot [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
