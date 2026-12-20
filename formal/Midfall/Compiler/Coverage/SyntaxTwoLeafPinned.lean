import Midfall.Compiler.Coverage.SyntaxTwoLeafWitness
import Midfall.Compiler.Coverage.SyntaxStageReachConsumed
import Midfall.Compiler.DeciderRequest.Bootstrap

/-! Third-file generation and actual evaluator invocation for the accepted two-leaf proof. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open WidenedWitness (testPin context evaluatorAddress pinned Replay)
open DeciderRequest.Bootstrap (Rendered preview provisional)
open DeciderRequest (encode)

structure PinnedRun (a : Decider.Build) (r : Delivery.Receipt) (src : Bytes) : Prop where
  delivered : Delivered (deliveryBudget input pinned) input pinned (model pinned) a r
  replay : Replay (deliveryBudget input pinned) (model pinned) pinned a (sample true) (sample false)
  first : preview input.key.domain.k (deliveryBudget input pinned) (encode input) =
    some (input.frame,src)
  evaluator : a.files.evaluator = some src
  rendered : Rendered (model pinned) a testPin src
  consumed : Invocation.Outsourced (model pinned) a testPin (context pinned a) evaluatorAddress
    (calldata true) src

theorem pinnedClosed : ∃ a r src, PinnedRun a r src := by
  let n := deliveryBudget input pinned
  obtain ⟨a,r,hd,hr⟩ := wide pinnedLegal WidenedWitness.keep_pinned
  have ha := advertised pinnedLegal
  obtain ⟨first,hfirst⟩ := pinnedGenerated ha.provisional (denotes provisional)
    rotation (preview_enough input testPin)
  obtain ⟨src,he,hp⟩ := Preview.source ha (denotes provisional)
    (denotes pinned) hfirst hd.generated (le_refl input.key.domain.k)
  have hc : DeciderRequest.Certified n (encode input) pinned (model pinned) a := hd.evidence.certified
  have rendered := DeciderRequest.Bootstrap.rendered hc he
  have raw : Decider.Raw (model pinned) a.out (calldata true) :=
    (hr.execution.decoded _).mp ⟨hr.positive.method,hr.observations.positive.exists,
      hr.observations.returned⟩
  obtain ⟨ver,hb⟩ := hc.built
  exact ⟨a,r,src,hd,hr,hp,he,rendered,
    Invocation.outsourced hb hr.backend hr.installed rfl rfl rendered raw⟩

theorem bootstrapTarget : DeciderRequest.Bootstrap.target WidenedWitness.image = pinned :=
  congrArg Decider.Target.external (Option.some.inj WidenedWitness.image_pin)

theorem bootstrap {a : Decider.Build} {r : Delivery.Receipt} {src : Bytes}
    (h : PinnedRun a r src) :
    DeciderRequest.Bootstrap.generate input.key.domain.k
      (deliveryBudget input pinned) (encode input) WidenedWitness.image = some (input.frame,a) := by
  refine DeciderRequest.Bootstrap.generate_iff.mpr ⟨src,h.first,?_⟩
  apply DeciderRequest.Bootstrap.finalize_iff.mpr
  rw [bootstrapTarget]
  exact ⟨h.delivered.bounded,h.evaluator⟩

#assert_axioms pinnedClosed [propext, Classical.choice, Quot.sound] native []
#assert_axioms bootstrapTarget [propext, Classical.choice, Quot.sound] native []
#assert_axioms bootstrap [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
