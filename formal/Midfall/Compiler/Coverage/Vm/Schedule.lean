import Midfall.Compiler.Coverage.Vm.Labels
import Midfall.Compiler.Coverage.ReceiptEntries

/-! Connect successful identity extraction, ordered receipt entries, and the exact VM template to the stream and schedule checks. Program, callbacks, inline prefix and structured tail share one index space. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Selector

open Midfall.CheckedGenerator.Vm.Execution (lookup_mem)
open Midfall.CheckedGenerator.Fold (Bucket validGaps gapFor)

variable {ids : List QuotientIdentity} {idn : QuotientIdentity} {c d i n k j : Nat}


variable {cols : List Nat} {Q : QuotientProgramPlan}
  {q : PlannedQuotient} {l : Vm.Plan} {rows : Gates}

private theorem entry {e : QuotientIdentityManifestEntry}
    (h : Direct.entryOf cols idn = .ok e) :
    idx idn = e.globalIndex ∧ ∀ c, slot idn = some c → c < cols.length := by
  rw [Direct.entryOf] at h
  cases ht : idn.target with
  | main =>
    rw [ht] at h; cases h
    exact ⟨rfl,by simp [slot,ht]⟩
  | selector k =>
    simp only [ht] at h
    cases he : cols[k]? with
    | none => rw [he] at h; contradiction
    | some x =>
      rw [he] at h; cases h
      refine ⟨rfl,?_⟩
      intro c h
      simp [slot,ht] at h
      subst c
      exact (List.getElem?_eq_some_iff.mp he).choose

private theorem listed {es : List QuotientIdentityManifestEntry}
    (h : ids.mapM (Direct.entryOf cols) = .ok es) :
    ids.map idx = es.map (·.globalIndex) ∧
    ∀ i ∈ ids, ∀ c, slot i = some c → c < cols.length := by
  induction ids generalizing es with
  | nil => cases h; exact ⟨rfl,by simp⟩
  | cons i xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨e,he,h⟩ := Runs.bind.mp h
    obtain ⟨ls,hl,h⟩ := Runs.bind.mp h
    cases h
    obtain ⟨a,b⟩ := entry he
    obtain ⟨c,d⟩ := ih hl
    exact ⟨by rw [List.map_cons,List.map_cons,a,c],List.forall_mem_cons.mpr ⟨b,d⟩⟩

theorem ordered (h : Manifest.Ordered cols 0 n ids) : Dense ids cols.length := by
  obtain ⟨hl,es,he,hr⟩ := h
  obtain ⟨hx,hy⟩ := listed he
  exact ⟨by rw [hx,hr,hl,List.range_eq_range'],hy⟩

theorem actual {field : FieldCtx FrR} {cs : ConstraintSystem FrR}
    {a : ConstraintSystemMeta} {d : Data} {parts : QuotientIdentityParts}
    (h : quotientIdentityParts field cs a d = .ok parts) :
    selectorFoldPlan parts.allIdentities parts.sortedSimple.length =
      .ok (plan parts.allIdentities parts.sortedSimple.length) ∧
    (plan parts.allIdentities parts.sortedSimple.length).maxPower ≤
      a.protocol.quotient.total := by
  have ho := (Manifest.from_parts h).2
  have hd := ordered ho
  exact ⟨hd.planned,hd.upper.trans ho.1.le⟩

theorem typed {field : FieldCtx FrR} {cs : ConstraintSystem FrR}
    {a : ConstraintSystemMeta} {d : Data} {parts : QuotientIdentityParts}
    (h : Descriptor.parts field cs a d = .ok parts) :
    selectorFoldPlan parts.allIdentities parts.sortedSimple.length =
      .ok (plan parts.allIdentities parts.sortedSimple.length) ∧
    (plan parts.allIdentities parts.sortedSimple.length).maxPower ≤
      a.protocol.quotient.total := by
  have ho := (Manifest.from_typed h).2
  have hd := ordered ho
  exact ⟨hd.planned,hd.upper.trans ho.1.le⟩

theorem Dense.target_ok (h : Dense ids Q.sortedSimple.length) (hi : idn ∈ ids)
    (hs : Q.selectorFold = plan ids Q.sortedSimple.length)
    (hcol : Q.sortedSimple.length ≤ 256) (hid : ids.length ≤ 65536) :
    Vm.targetOk Q idn (name Q.sortedSimple (slot idn)) = true := by
  cases he : idn.target with
  | main => simp [Vm.targetOk,name,slot,he]
  | selector k =>
    have ht : slot idn = some k := by simp [slot,he]
    have hk := h.valid _ hi _ ht
    have hh := h.gap_shape hi
    rw [ht] at hh
    rw [Vm.targetOk,he,hs,h.gap_for hi]
    apply decide_eq_true
    refine ⟨hk.trans_le hcol,?_,?_,hh,(h.gap_bound hi).trans_le hid⟩
    · simp [ht,name,hk]
    · rw [ht]; rfl

theorem template {a : QuotientProgramBuild} {vk : Halo2VerifyingKey} {p : Ptr}
    {mem : VerifierMemoryLayout} {sp : SelectorFoldPlan}
    {op : QuotientValidator.QuotientOperandModel} {prog : QuotientProgram}
    {ptr : Nat} {state : QuotientStateSlots}
    (h : quotientTemplateProgram a vk p mem sp op = .ok (prog,ptr,state)) :
    prog.selectorMaxPower = sp.maxPower ∧
    prog.selectorTailUpdates = selectorTailUpdates sp := by
  cases hk : vk.quotientConstOffsetWords <;> cases hp : vk.quotientProgramOffsetWords <;>
    simp only [quotientTemplateProgram,hk,hp,bind,Except.bind,pure,Except.pure,quotientVmGuards] at h <;>
    try contradiction
  split_ifs at h
  cases h
  exact ⟨rfl,rfl⟩

theorem scheduled (h : Dense ids q.plan.sortedSimple.length)
    (hn : q.plan.sortedSimple.Nodup)
    (hs : q.plan.selectorFold = plan ids q.plan.sortedSimple.length)
    (he : Vm.execution q.plan = ids)
    (ht : Vm.targets l rows = names q.plan.sortedSimple ids)
    (hg : l.meta_.protocol.quotient.gates = rows.length)
    (hc : q.plan.sortedSimple = l.sortedSimple)
    (hp : q.program.selectorMaxPower = q.plan.selectorFold.maxPower)
    (hu : q.program.selectorTailUpdates = selectorTailUpdates q.plan.selectorFold) :
    Vm.schedule l rows q = true := by
  rw [Vm.schedule_iff]
  refine ⟨⟨hg,hc,hn,?_,?_,?_,hp,?_,?_,?_⟩,?_⟩
  · rw [he,ht]
    exact h.marked
  · rw [hs,ht]
    exact h.pattern
  · rw [hs,tails_length]
  · rw [hu]; exact written _
  · rw [hs]; exact fun _ x => tail_le x
  · rw [hs]; exact fun _ x => gap_le x
  · rw [Vm.tails,ht,hs]
    exact h.valid_names hn

end Selector

end Qvm

#assert_axioms Qvm.Selector.ordered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.actual [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.target_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.template [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.scheduled [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
