import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Tick

/-! The computed maximum stack is the exact maximum for every binary subtree, including nonzero starting depths. Membership in the model is propagated through all constant placements and selector folds. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

namespace Check

open Midfall.Generator.QuotientValidator

variable {n j k i x t pc fuel line d s d' s' : Nat} {pre post bs : List Nat}
  {u : Arithmetic.Op} {ops ops' : List Arithmetic.Op} {model : QuotientOperandModel}
  {p : QuotientMem} {e : QuotientExpr}

variable {v : Key} {f : Vm.Frame} {rows : Gates}
  {parts : QuotientIdentityParts} {q : QuotientProgramPlan}
  {a : ConstraintSystemMeta} {y : Direct.Expr FrR}
  {items : List QuotientProgramItem} {item : QuotientProgramItem}
  {idn : QuotientIdentity} {sf : SelectorFoldPlan}

theorem high (s d a b : Nat) :
    max (max s (d+a)) (d+1+b) = max s (d + max a (1+b)) := by omega

theorem expression (hr : ∀ u ∈ Vm.slots y, Allowed model (Vm.alloc f u))
    (hc : n + (values (tree f y)).length ≤ model.numConsts) :
    Run model d s (Arithmetic.emit n (tree f y)) (d+1)
      (max s (d + stack (tree f y))) := by
  induction y generalizing n d s with
  | constant | simpleSelector =>
    change n + 1 ≤ model.numConsts at hc
    exact (konst hc).one
  | slot u => exact (load (hr u List.mem_cons_self)).one
  | negated e ih => exact (ih hr hc).append neg.one
  | sum a b ih jh | product a b ih jh =>
    rw [Vm.slots,List.forall_mem_append] at hr
    simp only [tree,Vm.toExpr,values,List.length_append] at hc
    have ha : n + (values (tree f a)).length ≤ model.numConsts :=
      (Nat.add_le_add_left (Nat.le_add_right ..) n).trans hc
    have hb : n + (values (tree f a)).length + (values (tree f b)).length ≤ model.numConsts :=
      (Nat.add_assoc ..).trans_le hc
    have h := (ih (d := d) (s := s) hr.1 ha).append (jh hr.2 hb)
    rw [high] at h
    first | exact h.append add.one | exact h.append mul.one

theorem fold_allowed (hs : Sizes parts) (hi : idn ∈ parts.allIdentities)
    (hc : model.numSelectorBuckets = parts.sortedSimple.length)
    (hp : model.selectorMaxPower = (foldPlan parts).maxPower) :
    Tick model (Arithmetic.fold (foldPlan parts) idn) 1 s 0 s := by
  rw [Arithmetic.fold]
  cases he : idn.target with
  | main => exact main
  | selector k =>
    have hslot : Selector.slot idn = some k := by rw [Selector.slot,he]
    apply selector
    · rw [hc]; exact hs.dense.valid idn hi k hslot
    · rw [hp,foldPlan,hs.dense.gap_for hi]
      exact Selector.gap_le (List.mem_map.mpr ⟨idn,hi,rfl⟩)

structure Model (v : Key) (f : Vm.Frame) (parts : QuotientIdentityParts)
    (model : QuotientOperandModel) : Prop where
  read : ∀ u ∈ querySlots v.cs, Allowed model (Vm.alloc f u)
  buckets : model.numSelectorBuckets = parts.sortedSimple.length
  gap : model.selectorMaxPower = (foldPlan parts).maxPower

theorem identity_packet (h : Evidence v f rows parts) (hm : Model v f parts model)
    (hi : idn ∈ parts.gates)
    (hc : n + (constants (.identity idn)).length ≤ model.numConsts) :
    Run model 0 s (packet (foldPlan parts) n (.identity idn)) 0
      (max s (peak (.identity idn))) := by
  obtain ⟨b,e,he,_,hw⟩ := h.linked.callback hi
  have hy := h.emitted.reads (b,e) (List.mem_iff_getElem?.mpr ⟨_,he⟩)
  have hg : idn ∈ parts.allIdentities := List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hi))
  rw [constants,hw] at hc
  have ht := expression (d := 0) (s := s) (y := e) (f := f)
    (fun u hu => hm.read u (hy u hu)) hc
  simp only [Nat.zero_add] at ht
  rw [packet,peak,hw]
  exact ht.append (fold_allowed h.linked.sizes hg hm.buckets hm.gap).one

theorem item_packet (h : Evidence v f rows parts) (hm : Model v f parts model)
    (hi : item ∈ (choice f.meta_ parts).items)
    (hc : n + (constants item).length ≤ model.numConsts) :
    Run model 0 s (packet (foldPlan parts) n item) 0 (max s (peak item)) := by
  rw [h.exact.items] at hi
  rcases List.mem_append.mp hi with hg | ht
  · obtain ⟨idn,hii,rfl⟩ := List.mem_map.mp hg
    exact identity_packet h hm hii hc
  · rcases marker_type _ ht with rfl | rfl
    · change Run model 0 s [.permutation] 0 (max s 0)
      rw [max_eq_left (Nat.zero_le _)]
      exact perm.one
    · change Run model 0 s [.lookup] 0 (max s 0)
      rw [max_eq_left (Nat.zero_le _)]
      exact lookup.one

theorem compiled (h : Evidence v f rows parts) (hm : Model v f parts model)
    (hi : items ⊆ (choice f.meta_ parts).items)
    (hc : n + (items.flatMap constants).length ≤ model.numConsts) :
    Run model 0 s (program (foldPlan parts) n items) 0
      (items.foldl (fun x p => max x (peak p)) s) := by
  induction items generalizing s n with
  | nil => exact .nil
  | cons p rest ih =>
    rw [List.flatMap_cons,List.length_append] at hc
    rw [program,List.foldl_cons]
    refine (item_packet h hm (hi List.mem_cons_self) ?_).append (ih ?_ ?_)
    · omega
    · exact fun _ hx => hi (List.mem_cons_of_mem _ hx)
    · omega

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.high [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.expression [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.fold_allowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.identity_packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.item_packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.compiled [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

