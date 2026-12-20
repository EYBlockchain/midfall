import Midfall.Compiler.DeciderRequest.Compile

/-! Two checked passes bind the evaluator source to the target runtime pin. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.DeciderRequest

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2
open Midfall.Yul
open Request (Codec Octets pack unpack)

open Decider (Build Target Files)
variable {q : Input} {bs : Bytes} {t : Target} {fuel maxK : Nat}
  {job : Build} {f : Option Bytes} {files : Files}

variable {gi gj : Model} {u : Target}

namespace Bootstrap

variable {runtime evaluatorSource : Bytes} {first final : Build}
  {previewFrame : Option Bytes}

/-- Used only to obtain the evaluator source. No verifier or key from
this pass is returned as the deployable build. -/
def provisional : Target := .external (1,1)

def target (runtime : Bytes) : Target := .external (runtime.size,keccak256 runtime)

/-- Keep only the pairing request and evaluator source. -/
def preview (maxK fuel : Nat) (bs : Bytes) : Option (Option Bytes × Bytes) := do
  let (f,job) ← bounded maxK fuel bs provisional
  let src ← job.files.evaluator
  return (f,src)

/-- Recompute a full candidate from the actual runtime length and hash.
The separately compiled runtime must be supplied by the deployment side.
Its compilation from source is outside this source-level theorem. -/
def finalize (maxK fuel : Nat) (bs evaluatorSource runtime : Bytes) :
    Option (Option Bytes × Build) := do
  let (f,job) ← bounded maxK fuel bs (target runtime)
  if job.files.evaluator = some evaluatorSource then some (f,job) else none

/-- Replay both passes when the runtime is already available. -/
def generate (maxK fuel : Nat) (bs runtime : Bytes) : Option (Option Bytes × Build) := do
  let (_,src) ← preview maxK fuel bs
  finalize maxK fuel bs src runtime

theorem preview_iff : preview maxK fuel bs = some (f,evaluatorSource) ↔
    ∃ first, bounded maxK fuel bs provisional = some (f,first) ∧
      first.files.evaluator = some evaluatorSource := by
  constructor
  · intro h
    obtain ⟨⟨y,j⟩,hj,he⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨src,hs,eq⟩ := Option.bind_eq_some_iff.mp he
    cases eq
    exact ⟨j,hj,hs⟩
  · rintro ⟨first,hb,he⟩
    simp [preview,hb,he]

theorem finalize_iff : finalize maxK fuel bs evaluatorSource runtime = some (f,job) ↔
    bounded maxK fuel bs (target runtime) = some (f,job) ∧
    job.files.evaluator = some evaluatorSource := by
  constructor
  · intro h
    obtain ⟨⟨y,j⟩,hj,he⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at he
    split at he
    · rename_i hs
      cases he
      exact ⟨hj,hs⟩
    contradiction
  · rintro ⟨hb,he⟩
    simp [finalize,hb,he]

theorem finalize_ok (h : finalize maxK fuel bs evaluatorSource runtime = some (f,job)) :
    DeciderRequest.generate fuel bs (target runtime) = some (f,job) ∧
    job.files.evaluator = some evaluatorSource :=
  let p := finalize_iff.mp h
  ⟨bounded_ok p.1,p.2⟩

theorem same_frame (hp : preview maxK fuel bs = some (previewFrame,evaluatorSource))
    (hf : finalize maxK fuel bs evaluatorSource runtime = some (f,job)) :
    previewFrame = f := by
  obtain ⟨j,hj,_⟩ := preview_iff.mp hp
  have x := generated_frame (bounded_ok hj)
  have y := generated_frame (finalize_ok hf).1
  exact Option.some.inj (x.symm.trans y)

theorem generate_iff : generate maxK fuel bs runtime = some (f,job) ↔
    ∃ src, preview maxK fuel bs = some (f,src) ∧ finalize maxK fuel bs src runtime = some (f,job) := by
  constructor
  · intro h
    obtain ⟨⟨f₀,src⟩,hp,hf⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨src,(same_frame hp hf) ▸ hp,hf⟩
  · rintro ⟨src,hp,hf⟩
    simp [generate,hp,hf]

theorem generated (h : generate maxK fuel bs runtime = some (f,job)) :
    DeciderRequest.generate fuel bs (target runtime) = some (f,job) := by
  obtain ⟨_,_,hf⟩ := generate_iff.mp h
  exact (finalize_ok hf).1

theorem checked_files (h : generate maxK fuel bs runtime = some (f,job)) :
    check fuel bs (target runtime) files = true ↔ files = job.files :=
  exact_files (generated h)

theorem refusal (h : bounded maxK fuel bs (target runtime) = some (f,job))
    (hne : job.files.evaluator ≠ some evaluatorSource) :
    finalize maxK fuel bs evaluatorSource runtime = none := by
  simp [finalize,h,hne]

theorem pin_valid (h : finalize maxK fuel bs evaluatorSource runtime = some (f,job)) :
    0 < runtime.size ∧ runtime.size < 2^64 ∧ keccak256 runtime ≠ 0 := by
  obtain ⟨q,_,hq⟩ := DeciderRequest.generate_iff.mp (finalize_ok h).1
  unfold Input.generate at hq
  split at hq
  · rename_i hpre
    have placed := (Bool.and_eq_true_iff.mp hpre).2
    exact of_decide_eq_true placed
  contradiction

end Bootstrap

#assert_axioms Bootstrap.preview_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bootstrap.finalize_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bootstrap.finalize_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bootstrap.same_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bootstrap.generate_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bootstrap.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bootstrap.checked_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bootstrap.refusal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bootstrap.pin_valid [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.DeciderRequest

