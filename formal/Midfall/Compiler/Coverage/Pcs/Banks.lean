import Midfall.Compiler.Coverage.Pcs.Assert
import Midfall.Compiler.Coverage.Flow.Distinct

/-! Physical commitment pointers are an injection on native slots. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs

abbrev Slot := Option CommitSlot

deriving instance ReflBEq, LawfulBEq for CommitSlot

theorem slotLaw : LawfulBEq CommitSlot := inferInstance

def address (d : Data) : Slot → Option EcPoint
  | some (.fixed i) => d.fixedComms[i]?
  | some (.sigma i) => (d.permutationComms.map Prod.snd)[i]?
  | some (.advice 0 i) => d.adviceComms[i]?
  | some (.instance_ 0 i) => d.committedInstanceComms[i]?
  | some (.permProduct 0 i) => d.permutationZComms[i]?
  | some (.lookupM 0 i) => d.lookupMComms[i]?
  | some (.lookupHelper 0 i j) => d.lookupHelperComms[i]?.bind (·[j]?)
  | some (.lookupAcc 0 i) => d.lookupZComms[i]?
  | some (.trash 0 i) => d.trashcanComms[i]?
  | none => some d.computedQuotientComm
  | _ => none

def tag (g : Nat → CommitSlot) (xs : List EcPoint) : List (Slot × EcPoint) :=
  xs.zipIdx.map fun q => (some (g q.2),q.1)

def multi (ys : List (List EcPoint)) :=
  ys.zipIdx.flatMap fun u => tag (.lookupHelper 0 u.2) u.1

def banks (d : Data) : List (Slot × EcPoint) :=
  tag (.fixed) d.fixedComms ++
  tag (.sigma) (d.permutationComms.map Prod.snd) ++
  tag (.advice 0) d.adviceComms ++
  tag (.instance_ 0) d.committedInstanceComms ++
  tag (.permProduct 0) d.permutationZComms ++
  tag (.lookupM 0) d.lookupMComms ++
  multi d.lookupHelperComms ++
  tag (.lookupAcc 0) d.lookupZComms ++
  tag (.trash 0) d.trashcanComms ++
  [(none,d.computedQuotientComm)]

theorem untag (g : Nat → CommitSlot) (xs : List EcPoint) :
    (tag g xs).map Prod.snd = xs := by
  rw [tag,List.map_map]
  exact List.zipIdx_map_fst _ _

theorem multi_flat (ys : List (List EcPoint)) : (multi ys).map Prod.snd = ys.flatten := by
  rw [multi,List.map_flatMap]
  simp only [untag,List.flatMap_def,List.zipIdx_map_fst]

theorem all_tags (d : Data) : (banks d).map Prod.snd = Flow.commitments d := by
  simp only [banks,Flow.commitments,List.map_append,untag,multi_flat,List.map_singleton,
    List.append_assoc]

theorem numbered {α : Type} {xs : List α} {x : α} {i : Nat} (h : xs[i]? = some x) :
    (x,i) ∈ xs.zipIdx := by
  apply List.mem_iff_getElem?.mpr
  exact ⟨i,by rw [List.getElem?_zipIdx,h,Nat.zero_add]; rfl⟩

theorem tagged (g : Nat → CommitSlot) {xs : List EcPoint} {x : EcPoint} {i : Nat}
    (h : xs[i]? = some x) : (some (g i),x) ∈ tag g xs :=
  List.mem_map.mpr ⟨_,numbered h,rfl⟩

theorem multi_tagged {ys : List (List EcPoint)} {x : EcPoint} {i j : Nat}
    (h : ys[i]?.bind (·[j]?) = some x) : (some (.lookupHelper 0 i j),x) ∈ multi ys := by
  obtain ⟨xs,hx,hj⟩ := Option.bind_eq_some_iff.mp h
  exact List.mem_flatMap.mpr ⟨_,numbered hx,tagged _ hj⟩

theorem recorded {d : Data} {c : Slot} {x : EcPoint} (h : address d c = some x) : (c,x) ∈ banks d := by
  unfold address at h
  simp only [banks,List.append_assoc]
  simp only [List.mem_append,List.mem_singleton]
  split at h
  · exact .inl (tagged (.fixed) h)
  · exact .inr (.inl (tagged (.sigma) h))
  · exact .inr (.inr (.inl (tagged (.advice 0) h)))
  · exact .inr (.inr (.inr (.inl (tagged (.instance_ 0) h))))
  · exact .inr (.inr (.inr (.inr (.inl (tagged (.permProduct 0) h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (tagged (.lookupM 0) h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (multi_tagged h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (tagged (.lookupAcc 0) h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (tagged (.trash 0) h)))))))))
  · cases h
    simp
  · cases h

theorem injective {d : Data} (h : (Flow.commitments d).Nodup) {c b : Slot} {x : EcPoint}
    (hx : address d c = some x) (hy : address d b = some x) : c = b := by
  rw [← all_tags] at h
  exact congrArg Prod.fst (List.inj_on_of_nodup_map h (recorded hx) (recorded hy) rfl)

end Pcs


#assert_axioms Pcs.slotLaw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.untag [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.multi_flat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.all_tags [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.numbered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.tagged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.multi_tagged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.recorded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.injective [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
