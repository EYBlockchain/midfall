import Midfall.Compiler.Coverage.ReceiptReports

/-! Coverage of issuance and both consumers from successful generation.
An independently supplied request must denote the same input. The
widened theorem binds the profile, size limit and evaluator as well. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.LoweringV2
open Midfall.Generator.QuotientBlocks Midfall.Generator.QuotientFold
open Midfall.Generator.QuotientEvaluator Midfall.Generator.PlanNew

local instance receiptG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance receiptG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))


variable {fuel : Nat} {x : Release.Pinned.Request} {a : Release.Artifact}
  {c : Codegen.Target} {j : Codegen.Job}

private theorem details (hx : j.Denotes x) :
    ∃ f, j.inspect = some (Codegen.details x,f) := by
  unfold Codegen.Job.inspect
  unfold Codegen.Job.Denotes at hx
  cases e : j.profile <;> rw [e] at hx
  · rw [Request.decode_iff.mpr hx]
    exact ⟨none,rfl⟩
  · obtain ⟨p,s,hp,_,rfl⟩ := hx
    rw [hp]
    exact ⟨some p.frame,rfl⟩

theorem base_receipt (h : Codegen.generate fuel x.input c = some a)
    (hjob : j.Denotes x) (hp : j.Proviso) (ht : j.target = c) (hf : j.fuel = fuel) :
    ∃ b, j.issue = some b ∧ Codegen.Receipt.check j b = true ∧ Codegen.Evidence j b x a := by
  subst c fuel
  obtain ⟨f,he⟩ := details hjob
  obtain ⟨m,hm⟩ := Reports.base_manifest h j
  obtain ⟨i,hi⟩ := Reports.base_inspection h
  let b : Codegen.Receipt := ⟨j.input,a.files,a.out.out.plan.vk.runtimeBytes,m,i,f⟩
  have hb : Codegen.bundle j (Codegen.details x) a f = some b :=
    Codegen.bundled.mpr ⟨rfl,rfl,rfl,hm,hi,rfl⟩
  have ok : j.issue = some b := by
    unfold Codegen.Job.issue
    simp only [he,Codegen.Job.compile_eq hp hjob,h,Option.bind_eq_bind,Option.bind_some,hb]
  obtain ⟨y,u,hy⟩ := Codegen.issue_ok hp ok
  cases hjob.unique hy.meaning
  cases Option.some.inj (h.symm.trans hy.generated)
  exact ⟨b,ok,(Codegen.Receipt.exact_bytes ok).mpr rfl,hy⟩

variable {q : DeciderRequest.Input} {gi : DeciderRequest.Model} {t : Decider.Target}
  {job : Decider.Build} {order : Delivery.Job}

theorem widened_receipt (hs : Advertised t q) (hmodel : q.Denotes t gi)
    (h : Decider.generate fuel gi t = some job)
    (hjob : order.input = DeciderRequest.encode q)
    (he : order.evaluator = job.files.evaluator)
    (hp : order.profile.frame = q.setup.isSome)
    (ht : order.target = t) (hk : q.key.domain.k ≤ order.maxK) (hf : order.fuel = fuel) :
    ∃ b, order.issue = some b ∧ Delivery.Receipt.check order b = true ∧
      Delivery.Evidence order b gi job := by
  subst fuel t
  obtain ⟨m,hm⟩ := Reports.widened_manifest hmodel h order
  obtain ⟨i,hi⟩ := Reports.widened_inspection h
  let b : Delivery.Receipt := ⟨order.input,job.files,job.out.out.plan.vk.runtimeBytes,m,i,q.frame⟩
  have hd : DeciderRequest.Denotes order.input order.target gi := ⟨q,hjob.symm,hmodel⟩
  have ha : DeciderRequest.Attested order.input := hjob.symm ▸ hs.attested
  obtain ⟨v,hv⟩ := Decider.built h
  have hc : DeciderRequest.Certified order.fuel order.input order.target gi job :=
    ⟨hd,ha,h,hv.coherent,v,hv⟩
  have generated : q.generate order.fuel order.target = some (q.frame,job) := by
    rw [DeciderRequest.Input.generate_eq hmodel hs.positive,h]
    rfl
  have associated : Delivery.Issued order b q job :=
    ⟨hjob.symm,hk,hp.symm,generated,he.symm,q.frame_iff.trans hp.symm,rfl,rfl,rfl,hm,hi⟩
  have ok := Delivery.issue_iff.mpr ⟨q,job,associated⟩
  exact ⟨b,ok,(Delivery.Receipt.exact_bytes ok).mpr rfl,⟨q,associated⟩,hc,
    by rw [hmodel.fields.1]; exact hk,hv.correct⟩

#assert_axioms base_receipt [propext, Classical.choice, Quot.sound] native []
#assert_axioms widened_receipt [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
