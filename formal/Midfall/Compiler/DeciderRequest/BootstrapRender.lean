import Midfall.Compiler.DeciderRequest.BootstrapCode
import Midfall.Compiler.DeciderRequest.Deploy

/-! Both evaluator renders and the complete caller and callee certificates refer to the same source bytes. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.DeciderRequest

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2
open Midfall.Yul
open Request (Codec Octets pack unpack)
local instance bootstrapRenderG₁ : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance bootstrapRenderG₂ : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Decider (Build Target Files)
variable {q : Input} {bs : Bytes} {t : Target} {fuel maxK : Nat}
  {job : Build} {f : Option Bytes} {files : Files}

variable {gi gj : Model} {u : Target}

namespace Bootstrap

variable {runtime evaluatorSource : Bytes} {first final : Build}
  {previewFrame : Option Bytes}

variable {pin : Evaluator.Pin}

private theorem triple {files : Files} (h : files.evaluator = some evaluatorSource) :
    files = .triple files.verifier files.key evaluatorSource := by
  cases files with
  | pair => cases h
  | triple => cases h; rfl

/-- The exact third file is stable when the expected pin is removed.
The source includes both caller-side code freshness guards and the
separately checked evaluator arithmetic. -/
structure Rendered (gi : Model) (job : Build) (pin : Evaluator.Pin) (src : Bytes) : Prop where
  files : job.files = .triple job.files.verifier job.files.key src
  detected : Decider.Shell.detect job.files.verifier = some pin
  expectedLength : job.out.out.model.expectedQuotientLen = some pin.1
  expectedHash : job.out.out.model.expectedQuotientCodehash = some pin.2
  early : Evaluator.render (Decider.unpinned job.out) = some src
  stable : Evaluator.render job.out = some src
  checked : ∃ ext plan,
    job.variant = .pinned ext pin src ∧
    Evaluator.Certificate 1024 gi.vk job.out job.bundle.reads job.bundle.pieces ext src plan ∧
    Evaluator.checkCaller (constTableOf job.out.out.model) job.out.out.plan ext (some pin) = true ∧
    Evaluator.Placed job.out ext

private theorem external {b : Solidity.Bundle} {z : Decider.Variant}
    (h : Decider.Selected b (.external pin) z) (checked : Decider.Evaluated fuel gi b z)
    (he : z.evaluator = some evaluatorSource) :
    Evaluator.render (Decider.unpinned b.base.output) = some evaluatorSource ∧
    Evaluator.render b.base.output = some evaluatorSource ∧
    ∃ ext plan,
      z = .pinned ext pin evaluatorSource ∧
      Evaluator.Certificate 1024 gi.vk b.base.output b.reads b.pieces ext evaluatorSource plan ∧
      Evaluator.checkCaller (constTableOf b.base.output.out.model)
        b.base.output.out.plan ext (some pin) = true ∧
      Evaluator.Placed b.base.output ext := by
  cases h with
  | external _ early stable =>
    cases he
    cases checked with
    | pinned proof caller placement =>
      exact ⟨early,stable,_,_,rfl,proof,caller,placement⟩

theorem rendered (h : Certified fuel bs (.external pin) gi job)
    (he : job.files.evaluator = some evaluatorSource) : Rendered gi job pin evaluatorSource := by
  obtain ⟨v,hb⟩ := h.built
  have hv : job.variant.evaluator = some evaluatorSource :=
    (Decider.file_roles gi job.bundle job.variant).1.symm.trans
      ((congrArg Files.evaluator hb.emitted.symm).trans he)
  obtain ⟨early,stable,checked⟩ := external hb.engine.selected hb.engine.verified hv
  have conn := hb.engine.linked
  unfold Decider.connection at conn
  rw [hb.engine.selected.pin] at conn
  exact ⟨triple he,hb.parsed.1,conn.1,conn.2.1,early,stable,checked⟩

end Bootstrap

#assert_axioms Bootstrap.rendered [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.DeciderRequest

