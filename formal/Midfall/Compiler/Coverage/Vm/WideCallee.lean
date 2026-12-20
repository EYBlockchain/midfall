import Midfall.Compiler.Coverage.Vm.WideSide

/-! Bind each widened evaluator object to the parser and the fallback body of the generated file. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.Wide

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] wideG1 wideG2
open Midfall.LoweringW
open Midfall.Yul.Bridge (hashOfBytes)
open WidenedWitness (Sample Replay context placement keyAddress)
open Decider (Target Build)
variable {gi : Backend.Input} {t : Target} {job : Build} {fuel : Nat} {good bad : Sample}
  {cd : Bytes} {Q : EvalObject} {v : Source.Verifier}

/-- The non-external case has no evaluator file. The pinned case carries
the independently emitted third file, its checked parse, arithmetic,
source semantics and the exact output-window offset. -/
inductive Object (gi : Backend.Input) (t : Target) (job : Build) : EvalObject → Prop
  | embedded (hp : t.pin = none) (hn : job.files.evaluator = none)
      (hm : (job.render gi).model.quotientExternal = none) :
      Object gi t job ⟨[],(job.render gi).pv.memory.quotientReturnMptr⟩
  | external {src : Bytes} {ext : QuotientExternal} {q : PlannedQuotient}
      (hp : t.pin = some WidenedWitness.testPin) (he : job.files.evaluator = some src)
      (hm : Evaluator.render job.out = some src)
      (hc : Evaluator.Certificate 1024 gi.vk job.out job.bundle.reads job.bundle.pieces ext src q)
      (ha : Evaluator.PublicAPI job.out ext q src) :
      Object gi t job ⟨Evaluator.generated job.out ext q,(Evaluator.ports job.out.out.plan ext).output⟩

theorem assigned (h : Replay fuel gi t job good bad) {p : Evaluator.Pin}
    (hp : t.pin = some p) : p = WidenedWitness.testPin := by
  have he := h.pinned
  rw [placement,hp] at he
  exact Option.some.inj (he.trans WidenedWitness.image_pin)

theorem bound_object (h : Replay fuel gi t job good bad) : ∃ Q, Object gi t job Q := by
  obtain ⟨v,hb⟩ := Decider.built h.generated
  have hx : (job.render gi).model.quotientExternal.isSome = job.variant.pin.isSome :=
    hb.engine.linked.2.2.1
  rw [hb.engine.selected.pin] at hx
  have hc := h.source.callee
  cases hp : t.pin with
  | none =>
    rw [hp] at hx hc
    cases he : job.files.evaluator with
    | none =>
      refine ⟨_,.embedded hp he ?_⟩
      cases hm : (job.render gi).model.quotientExternal with
      | none => rfl
      | some _ => rw [hm] at hx; contradiction
    | some src => rw [he] at hc; exact hc.elim
  | some p =>
    rw [hp] at hc
    cases he : job.files.evaluator with
    | none => rw [he] at hc; exact hc.elim
    | some src =>
      rw [he] at hc
      obtain ⟨ext,q,_,hm,hc,ha⟩ := hc
      exact ⟨_,.external (hp.trans (congrArg some (assigned h hp))) he hm hc ha⟩

theorem bound (ho : Object gi t job Q) (hx : isExternal (job.render gi)) :
    ∃ src ext q, job.files.evaluator = some src ∧
      (job.render gi).model.quotientExternal = some ext ∧
      Q.outMptr = (job.render gi).pv.memory.quotientReturnMptr ∧
      Q.body = Evaluator.generated job.out ext q ∧
      Evaluator.Bound src Q.body ∧ Evaluator.PublicAPI job.out ext q src := by
  cases ho with
  | embedded _ _ hm => unfold isExternal at hx; rw [hm] at hx; contradiction
  | external _ he _ hc ha => exact ⟨_,_,_,he,hc.profile,rfl,rfl,ha.binding,ha⟩

#assert_axioms assigned [propext, Classical.choice, Quot.sound] native []
#assert_axioms bound_object [propext, Classical.choice, Quot.sound] native []
#assert_axioms bound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Wide
