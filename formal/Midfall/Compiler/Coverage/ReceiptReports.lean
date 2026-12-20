import Midfall.Compiler.Coverage.ReceiptPlan
import Midfall.Compiler.Codegen.Receipt

/-! Successful source compilation gives all JSON-producing passes the
parsed trees and ordered identity table they require. No equality of
JSON strings is assumed. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.LoweringV2
open Midfall.Generator.QuotientBlocks Midfall.Generator.QuotientFold
open Midfall.Generator.QuotientEvaluator Midfall.Generator.PlanNew

local instance reportG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance reportG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))


namespace Reports

variable {x : Release.Pinned.Request} {art : Release.Artifact}
  {c : Codegen.Target} {gi : DeciderRequest.Model} {fuel : Nat}
  {q : DeciderRequest.Input} {job : Decider.Build} {t : Decider.Target}

theorem base_manifest (h : Codegen.generate fuel x.input c = some art) (j : Codegen.Job) :
    ∃ bs, Codegen.Report.manifest j (Codegen.details x) art = some bs := by
  obtain ⟨es,he,hn⟩ := Manifest.base h
  unfold Codegen.Report.manifest
  dsimp only [Codegen.details]
  rw [he]
  simp only [guard,ite_eq_left hn,Option.bind_eq_bind]
  exact ⟨_,rfl⟩

theorem base_inspection (h : Codegen.generate fuel x.input c = some art) :
    ∃ bs, Codegen.Report.inspection art = some bs := by
  obtain ⟨hv,hk⟩ := Codegen.scope h
  obtain ⟨v,_,pv,_⟩ := hv
  obtain ⟨k,_,pk,_⟩ := hk
  unfold Codegen.Report.inspection
  rw [pv,pk]
  exact ⟨_,rfl⟩

theorem delta (hd : q.Denotes t gi) : gi.E.delta = Release.Pinned.delta := by
  unfold DeciderRequest.Input.Denotes at hd
  split at hd
  · subst gi; rfl
  · obtain ⟨_,_,rfl⟩ := hd
    rfl

theorem widened_manifest (hd : q.Denotes t gi)
    (h : Decider.generate fuel gi t = some job) (j : Delivery.Job) :
    ∃ bs, Delivery.Report.manifest j q job = some bs := by
  have ready := Manifest.widened h
  rw [delta hd,hd.fields.1] at ready
  obtain ⟨es,he,hn⟩ := ready
  unfold Delivery.Report.manifest
  dsimp only
  rw [he]
  simp only [guard,ite_eq_left hn,Option.bind_eq_bind]
  exact ⟨_,rfl⟩

theorem widened_inspection (h : Decider.generate fuel gi t = some job) :
    ∃ bs, Delivery.Report.inspection job = some bs := by
  obtain ⟨v,hv⟩ := Decider.built h
  obtain ⟨detected,pv⟩ := hv.parsed
  obtain ⟨k,_,pk,_⟩ := hv.source.keySource.syntaxOK
  unfold Delivery.Report.inspection
  simp only [detected,pv,pk]
  cases e : job.files.evaluator with
  | none => exact ⟨_,rfl⟩
  | some src =>
    have callee := hv.callee
    rw [e] at callee
    cases hp : t.pin with
    | none => rw [hp] at callee; contradiction
    | some pin =>
      rw [hp] at callee
      obtain ⟨ext,plan,_,_,cert,_⟩ := callee
      obtain ⟨parsed,_,eq,_⟩ := cert.toShell.source
      simp only [eq]
      exact ⟨_,rfl⟩

#assert_axioms base_manifest [propext, Classical.choice, Quot.sound] native []
#assert_axioms base_inspection [propext, Classical.choice, Quot.sound] native []
#assert_axioms delta [propext, Classical.choice, Quot.sound] native []
#assert_axioms widened_manifest [propext, Classical.choice, Quot.sound] native []
#assert_axioms widened_inspection [propext, Classical.choice, Quot.sound] native []

end Reports
end Midfall.CheckedGenerator.Coverage
