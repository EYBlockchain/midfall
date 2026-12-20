import Midfall.Compiler.DeciderRequest.BootstrapRender
import Midfall.Compiler.DeciderRequest.Oracle

/-! Two-pass external evaluator generation, runtime pinning, installation and complete source execution. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.DeciderRequest

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2
open Midfall.Yul
open Request (Codec Octets pack unpack)
local instance bootstrapG₁ : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance bootstrapG₂ : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Decider (Build Target Files)
variable {q : Input} {bs : Bytes} {t : Target} {fuel maxK : Nat}
  {job : Build} {f : Option Bytes} {files : Files}

variable {gi gj : Model} {u : Target}

namespace Bootstrap

variable {runtime evaluatorSource : Bytes} {first final : Build}
  {previewFrame : Option Bytes}

open YulSemantics.EVM

/-- Both jobs are checked, and the second source has the same bytes as
the first. No hash injectivity or Solidity-to-bytecode assumption enters
this statement. Runtime bytes determine only the deployment pin. -/
structure TwoPass (maxK fuel : Nat) (bs evaluatorSource runtime : Bytes) (f : Option Bytes)
    (first final : Build) (gi gj : Model) : Prop where
  initial : bounded maxK fuel bs provisional = some (f,first)
  completed : bounded maxK fuel bs (target runtime) = some (f,final)
  recorded : DeciderRequest.generate fuel bs (target runtime) = some (f,final)
  pin : 0 < runtime.size ∧ runtime.size < 2^64 ∧ keccak256 runtime ≠ 0
  firstBuild : Certified fuel bs provisional gi first
  finalBuild : Certified fuel bs (target runtime) gj final
  firstSource : Rendered gi first (1,1) evaluatorSource
  finalSource : Rendered gj final (runtime.size,keccak256 runtime) evaluatorSource
  sameInput : Decider.SameInput gi gj
  boundedFirst : gi.vk.domain.k ≤ maxK
  boundedFinal : gj.vk.domain.k ≤ maxK

theorem two_pass (hp : preview maxK fuel bs = some (previewFrame,evaluatorSource))
    (hf : finalize maxK fuel bs evaluatorSource runtime = some (f,job)) (ha : Positive f) :
    previewFrame = f ∧
      ∃ first gi gj, TwoPass maxK fuel bs evaluatorSource runtime f first job gi gj := by
  have eq := same_frame hp hf
  subst previewFrame
  obtain ⟨first,hb,hs⟩ := preview_iff.mp hp
  obtain ⟨hc,ht⟩ := finalize_iff.mp hf
  obtain ⟨gi,⟨hi,hik⟩,_⟩ := bounded_correct hb ha
  obtain ⟨gj,⟨hj,hjk⟩,_⟩ := bounded_correct hc ha
  exact ⟨rfl,first,gi,gj,hb,hc,bounded_ok hc,pin_valid hf,hi,hj,rendered hi hs,
    rendered hj ht,hi.denotes.same hj.denotes,hik,hjk⟩

theorem correct (h : generate maxK fuel bs runtime = some (f,job)) (ha : Positive f) :
    ∃ evaluatorSource first gi gj,
      TwoPass maxK fuel bs evaluatorSource runtime f first job gi gj := by
  obtain ⟨src,hp,hf⟩ := generate_iff.mp h
  exact ⟨src,(two_pass hp hf ha).2⟩

variable {W : ExecEnv} {addr q : U256}

theorem TwoPass.calls (h : TwoPass maxK fuel bs evaluatorSource runtime f first final gi gj) :
    (∀ π x, first.encode gi π x = final.encode gj π x) ∧
    (∀ cd, Decider.Raw gi first.out cd ↔ Decider.Raw gj final.out cd) :=
  (h.firstBuild.same h.finalBuild).2

theorem TwoPass.start (h : TwoPass maxK fuel bs evaluatorSource runtime f first final gi gj)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (hq : q.toNat < 2^160) (hd : accountKey addr ≠ accountKey q) (hs : Evaluator.Separate q) :
    ∃ C, Decider.Initialized Backend.product Backend.gas final.files
      (Decider.Site.put (some (q,runtime)) W) addr (Decider.Deploy.encode addr (some q)) C ∧
      Decider.Execution gj final Backend.product Backend.gas C := by
  have ready : Decider.Site.Ready (some (q,runtime)) addr := by
    intro x code he
    cases he
    exact ⟨hq,hd,hs,Nat.ne_of_gt h.pin.1⟩
  exact h.finalBuild.start hw ha ready rfl

theorem TwoPass.verify (h : TwoPass maxK fuel bs evaluatorSource runtime f first final gi gj)
    (files : Files) :
    check fuel bs (target runtime) files = true ↔ files = final.files :=
  h.finalBuild.exact_files files

end Bootstrap

#assert_axioms Bootstrap.two_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bootstrap.correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bootstrap.TwoPass.calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bootstrap.TwoPass.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bootstrap.TwoPass.verify [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.DeciderRequest

