import Midfall.Compiler.Coverage.Vm.Identity
import Midfall.Compiler.Coverage.Vm.Reads

/-! Link the actual extracted expressions and targets to the independently checked gate rows, for an unmodified or diagnostically completed local input. The layout may relocate all logical operands, but the execution schedule is unchanged. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Trace

variable {q : QuotientProgramPlan} {items : List QuotientProgramItem}
  {p : QuotientProgramItem} {i : QuotientIdentity} {ids : List QuotientIdentity}
  {n k j : Nat}


variable {v : Key} {f : Vm.Frame} {s : ConstraintSystem FrR} {rows : Gates}
  {δ : FrR} {parts : QuotientIdentityParts} {sel : List Nat}
  {a : ConstraintSystemMeta} {l : Vm.Plan} {z : PlannedQuotient}

theorem labels (hd : Direct.compileGates s s.gates.toList = some rows) :
    rows.map Prod.fst = s.gates.toList.flatMap Diagnostics.labels := by
  generalize s.gates.toList = gs at *
  induction gs generalizing rows with
  | nil => cases hd; rfl
  | cons g xs ih =>
    rw [Direct.compileGates] at hd
    obtain ⟨es,he,hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨rs,hr,hd⟩ := Option.bind_eq_some_iff.mp hd
    cases hd
    have hl : es.length = g.polynomials.toList.length := by
      clear * - he
      generalize g.polynomials.toList = ps at *
      induction ps generalizing es with
      | nil => cases he; rfl
      | cons a ps ih =>
        rw [List.mapM_cons] at he
        obtain ⟨_,_,he⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨_,hs,he⟩ := Option.bind_eq_some_iff.mp he
        cases he
        simp [ih _ hs]
    simp [ih hr,Function.comp_def,hl,Diagnostics.labels,Gate.polynomials]

structure Linked (f : Vm.Frame) (rows : Gates) (parts : QuotientIdentityParts) : Prop where
  sizes : Sizes parts
  families : Families f.meta_ parts
  counts : Counts f.meta_ parts
  labels : Selector.names parts.sortedSimple parts.gates = rows.map Prod.fst
  expressions : parts.gates.map QuotientIdentity.expr = vmRows f (rows.map Prod.snd)
  rest : Selector.names parts.sortedSimple (parts.permutation ++ parts.lookup ++ parts.trash) =
    List.replicate (parts.permutation.length + parts.lookup.length + parts.trash.length) none

theorem linked_of {field : FieldCtx FrR}
    (hp : Descriptor.parts field s f.meta_ f.data = .ok parts)
    (hs : Limits f.meta_) (hf : Families f.meta_ parts)
    (hd : Direct.compileGates s s.gates.toList = some rows)
    (he : (polys s.gates.toList).mapM (quotientExprFromPlonkExpr field.repr f.meta_ f.data) =
      .ok (vmRows f (rows.map Prod.snd))) :
    Linked f rows parts := by
  have hx := source hp
  refine ⟨sizes hs hp,hf,counts hp,hx.names.trans (labels hd).symm,
    Except.ok.inj (hx.gates.symm.trans he),?_⟩
  have ht : ∀ u w, Selector.names parts.sortedSimple (u ++ w) =
      Selector.names parts.sortedSimple u ++ Selector.names parts.sortedSimple w :=
    fun _ _ => List.map_append
  rw [ht,ht,hx.permutation,hx.lookup,hx.trash,List.replicate_add,List.replicate_add]

theorem unmodified (hr : Stream v f rows)
    (hs : Limits f.meta_) (hf : Families f.meta_ parts)
    (hp : Descriptor.parts (frFieldCtx δ) v.cs f.meta_ f.data = .ok parts) :
    Linked f rows parts :=
  linked_of hp hs hf hr.direct (hr.exprs.vm δ)

theorem linked (hr : Stream v f rows)
    (hs : Limits f.meta_) (hf : Families f.meta_ parts)
    (hp : Diagnostics.parts (frFieldCtx δ) v.cs f.meta_ f.data = .ok parts) :
    Linked f rows parts := by
  unfold Diagnostics.parts at hp
  apply linked_of hp hs hf
  · rw [Diagnostics.compile]
    exact hr.direct
  · rw [polys]
    simp only [Gate.polynomials,Diagnostics.equations]
    exact hr.exprs.vm δ

theorem Linked.size (h : Linked f rows parts) :
    parts.gates.length = rows.length := by
  have hx := congrArg List.length h.expressions
  simpa [vmRows] using hx

theorem Linked.gates (h : Linked f rows parts) :
    f.meta_.protocol.quotient.gates = rows.length :=
  h.counts.gates.symm.trans h.size

theorem Linked.all_targets (h : Linked f rows parts)
    (hl : l.meta_.protocol.quotient = f.meta_.protocol.quotient) :
    Vm.targets l rows = Selector.names parts.sortedSimple parts.allIdentities := by
  rw [Vm.targets,hl,← h.counts.permutation,← h.counts.lookup,← h.counts.trash,
    ← h.labels,← h.rest,QuotientIdentityParts.allIdentities]
  simp [Selector.names]

theorem Linked.schedule (h : Linked f rows parts)
    (hq : z.plan = package f.meta_ parts k sel)
    (hl : l.meta_.protocol.quotient = f.meta_.protocol.quotient)
    (hc : l.sortedSimple = parts.sortedSimple)
    (hp : z.program.selectorMaxPower = (foldPlan parts).maxPower)
    (hu : z.program.selectorTailUpdates = selectorTailUpdates (foldPlan parts)) :
    Vm.schedule l rows z = true := by
  have hh : z.plan.sortedSimple = parts.sortedSimple := hq ▸ rfl
  apply Selector.scheduled (ids := parts.allIdentities)
  · rw [hh]; exact h.sizes.dense
  · rw [hh]; exact h.sizes.unique
  · rw [hh,hq]; rfl
  · rw [hq]; exact (preserved h.families _ _).2
  · rw [hh]; exact h.all_targets hl
  · rw [hl]; exact h.gates
  · exact hh.trans hc.symm
  · rw [hq]; exact hp
  · rw [hq]; exact hu

theorem Linked.callback (h : Linked f rows parts)
    (hgate : i ∈ parts.gates) :
    ∃ b e, rows[i.meta_.globalIndex]? = some (b,e) ∧
      Selector.name parts.sortedSimple (Selector.slot i) = b ∧
      i.expr = Vm.toExpr (Vm.alloc f) e := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hgate
  have hs : j < parts.gates.length := (List.getElem?_eq_some_iff.mp hj).choose
  have ha : parts.allIdentities[j]? = some i := by
    rw [QuotientIdentityParts.allIdentities,List.getElem?_append_left
      (by simp only [List.length_append]; omega),List.getElem?_append_left
      (by rw [List.length_append]; omega),List.getElem?_append_left hs,hj]
  have hr := congrArg (fun xs : List Nat => xs[j]?) h.sizes.dense.range
  have hb : j < parts.allIdentities.length := (List.getElem?_eq_some_iff.mp ha).choose
  change (parts.allIdentities.map Selector.idx)[j]? = (List.range _)[j]? at hr
  rw [List.getElem?_map,ha] at hr
  have ei : i.meta_.globalIndex = j := by simpa [hb,Selector.idx] using hr
  have ht : j < rows.length := h.size ▸ hs
  let z := rows[j]
  have hrow : rows[j]? = some z := List.getElem?_eq_getElem ht
  refine ⟨z.1,z.2,by rw [ei,hrow],?_,?_⟩
  · have hg := congrArg (fun xs : List (Option Nat) => xs[j]?) h.labels
    simp only [Selector.names,List.getElem?_map,hj,hrow,Option.map_some,Option.some.injEq,
      Function.comp_apply] at hg
    exact hg
  · have hg := congrArg (fun xs : List QuotientExpr => xs[j]?) h.expressions
    simp only [vmRows,List.getElem?_map,hj,hrow,Option.map_some,Option.some.injEq] at hg
    exact hg

end Trace

end Qvm

#assert_axioms Qvm.Trace.labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.linked_of [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.unmodified [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.linked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.Linked.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.Linked.gates [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.Linked.all_targets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.Linked.schedule [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.Linked.callback [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
