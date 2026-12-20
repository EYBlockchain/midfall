import Midfall.Compiler.Coverage.Arena.Regions
import Midfall.Compiler.Coverage.Arena.Weave

/-! Every compatible allocation passes both validators for all stack sizes, all accepted keys and both spill branches. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.PlanNew
namespace Arena

open Layout (allocated atOffset)
open WirePlan (top words)

variable {s : Streams} {n k : Nat} {key : Halo2VerifyingKey} {cfg : VerifierMemoryLayoutConfig}

theorem valid (h : Pcs.Limited cfg.pcs) :
    let m := Spill.adjust (allocated s n k key (top s n k) cfg)
    m.validate = .ok () ∧ m.map.wellFormedBool = true := by
  obtain ⟨hi,hv⟩ := Spec.valid (model (s := s) (n := n) (k := k) (key := key) h)
  apply check (hi := hi) fixed rfl _ h.com
  rw [regions]
  exact hv

theorem vm (h : Pcs.Limited cfg.pcs) :
    (Spill.adjust (allocated s n k key (top s n k) cfg)).validate = .ok () :=
  (valid h).1

theorem layout (h : Pcs.Limited cfg.pcs) :
    (Spill.adjust (allocated s n k key (top s n k) cfg)).map.WellFormed :=
  (valid h).2

end Arena


#assert_axioms Arena.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.vm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.layout [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
