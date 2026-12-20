import Midfall.Compiler.Spill
import Midfall.Compiler.Decider.Inspect

/-!
The pin-independent probe may retain a legacy QVM only in its original
scratch layout. Outside this envelope the arithmetic path handles the
relocated PCS arrays. Neither path can skip any final validation.
-/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall.Generator Midfall.Generator.QuotientFold

def Reusable (l : Vm.Plan) : Prop :=
  l.vk.constructorPayloadMptr = vkConstructorPayloadStart ∧
  l.vk.len < 2^96 ∧ l.memory.quotientStackHi < 2^96 ∧
  Spill.needed l.memory.pcs = false ∧
  l.sortedSimple = sortedNats l.meta_.simpleSelectorCols

instance (l : Vm.Plan) : Decidable (Reusable l) := by unfold Reusable; infer_instance

end Midfall.CheckedGenerator.Decider
