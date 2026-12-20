import Midfall.Compiler.Coverage.SyntaxTwoLeafVerdict

/-! Closed four-target F2 issuance, installation, and unique opposite source observations. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open WidenedWitness (Replay pinned chosen)
variable {t : Decider.Target} {fuel : Nat}

theorem replay {a : Decider.Build}
    (hg : Decider.generate fuel (model t) t = some a) (hc : chosen t) :
    Replay fuel (model t) t a (sample true) (sample false) :=
  WidenedWitness.replay_of_packets hg rfl hc (opposite t)
    (counts t) (packet true) (packet false)

def Wide (t : Decider.Target) : Prop :=
  ∃ a r, Delivered (deliveryBudget input t) input t (model t) a r ∧
    Replay (deliveryBudget input t) (model t) t a (sample true) (sample false)

theorem wide (hl : Legal t) (hc : chosen t) : Wide t := by
  obtain ⟨a,r,h⟩ := issued hl
  exact ⟨a,r,h,replay h.generated hc⟩

theorem wideClosed : Wide .qvm ∧ Wide pinned ∧ Wide .direct ∧ Wide (.optimized {}) :=
  ⟨wide trivial (Or.inl rfl),wide pinnedLegal WidenedWitness.keep_pinned,
   wide trivial (Or.inl rfl),wide (by decide) (Or.inl rfl)⟩

theorem wideOptimized {opts : Optimized.Options} (ho : options opts) : Wide (.optimized opts) :=
  wide ho (Or.inl rfl)

#assert_axioms replay [propext, Classical.choice, Quot.sound] native []
#assert_axioms wide [propext, Classical.choice, Quot.sound] native []
#assert_axioms wideClosed [propext, Classical.choice, Quot.sound] native []
#assert_axioms wideOptimized [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
