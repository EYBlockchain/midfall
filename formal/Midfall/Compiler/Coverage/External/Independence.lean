import Midfall.Compiler.Coverage.External.Arrange

/-! Evaluator arithmetic and untrusted-input checks are independent of the verifier's callee pin. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

namespace External

open Midfall.Generator.PlanNew (pn)
open Flow (Origin pn_offset offset_add Hits get_shared Upper Planned)
open Solidity (Parameters Artifact Bundle)
variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
  {o : CertOut} {ar : Solidity.Artifact} {pv : PlanView} {m : Model}
  {B : Bundle} {k b : Nat} {cs : Array Nat}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Midfall.Generator.QuotientFold
open Decider (Variant)
variable {ext : QuotientExternal} {pin : Evaluator.Pin} {a : PlannedQuotient} {v : Variant}

open Evaluator (compactModel generated core renderWith checkMath checkShell)
open Decider (unpinned)

variable {D : Direct.Structured.Bindings} {O : Direct.Structured.Output}

theorem same_model (o : CertOut) (a : PlannedQuotient) :
    compactModel (unpinned o) a = compactModel o a := by
  kernel_rfl

theorem same_core (o : CertOut) (a : PlannedQuotient) :
    core (unpinned o) a = core o a := by
  unfold core
  rw [same_model]

theorem same_math (fuel : Nat) (vk : Key) (o : CertOut)
    (D : Direct.Structured.Bindings) (O : Direct.Structured.Output) (a : PlannedQuotient) :
    checkMath fuel vk (unpinned o) D O a = checkMath fuel vk o D O a := by
  simp only [checkMath,same_model]
  rfl

theorem same_check (fuel : Nat) (vk : Key) (o : CertOut)
    (D : Direct.Structured.Bindings) (O : Direct.Structured.Output)
    (ext : QuotientExternal) (src : Bytes) :
    Evaluator.check fuel vk (unpinned o) D O ext src = Evaluator.check fuel vk o D O ext src := by
  have hs (v : PlannedQuotient) :
      checkShell fuel (unpinned o) ext v src = checkShell fuel o ext v src := by
    unfold checkShell
    simp only [same_model,same_core]
    rfl
  simp only [Evaluator.check,same_math,hs]
  rfl

end External


#assert_axioms External.same_model [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.same_core [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.same_math [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.same_check [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
