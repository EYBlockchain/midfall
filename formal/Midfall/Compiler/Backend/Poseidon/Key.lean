import Midfall.Compiler.Backend.Poseidon.KeyPoints
import Midfall.Compiler.Request.Format
import Midfall.Instances.PoseidonFixture

/-!
Public Poseidon key data. Reify the typed circuit from the checked-in
fixture. The test setup has distinct commitments and transcript representative.
The domain uses the compiler's pinned scalar field.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1csModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1csModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

open Lean

def ofScalar (n : Nat) : Fr r := (n : Fr r)

local instance : ToExpr (Fr r) where
  toTypeExpr := mkApp (mkConst ``ZMod) (mkConst ``Midfall.Assumptions.r)
  toExpr x := mkApp (mkConst ``ofScalar) (toExpr x.val)

deriving instance ToExpr for Rotation
deriving instance ToExpr for Phase
deriving instance ToExpr for Advice
deriving instance ToExpr for Halo2.Any
deriving instance ToExpr for Column
deriving instance ToExpr for Selector
deriving instance ToExpr for FixedQuery
deriving instance ToExpr for AdviceQuery
deriving instance ToExpr for InstanceQuery
deriving instance ToExpr for Challenge
deriving instance ToExpr for Expression
deriving instance ToExpr for VirtualCell
deriving instance ToExpr for Gate
deriving instance ToExpr for SelectorFlag
deriving instance ToExpr for PermutationArgument
deriving instance ToExpr for LogupBatchedArgument
deriving instance ToExpr for TrashArgument
deriving instance ToExpr for ConstraintSystem
deriving instance ToExpr for EvaluationDomain

local syntax "f1System%" : term
local syntax "f1Domain%" : term
local elab_rules : term
  | `(f1System%) => do
    unless (include_str "../../../../fixtures/conformance/poseidon-testsrs/cs.json") ==
      PoseidonFixture.csText do throwError "F1 circuit data differs from the fixture"
    return @toExpr (ConstraintSystem (Fr r)) _ PoseidonFixture.poseidonCs
  | `(f1Domain%) => do
    let .ok d := EvaluationDomain.new Release.Pinned.field 5 6 | throwError "F1 domain refused"
    return toExpr d

def system : ConstraintSystem (Fr r) := f1System%
def domain : EvaluationDomain (Fr r) := f1Domain%

def trapdoor : Fr r := 0x1bf3a1cfdf9c46596942fab645fc0b03e5697e0604f803b899d065db10dbe23b

def key : VerifyingKey (Fr r) G₁z :=
  { domain, fixedCommitments := (vkPoints.take 19).toArray
    permutation := ⟨(vkPoints.drop 19).toArray⟩
    cs := system
    csDegree := 5
    transcriptRepr := 0x3e5bdd926c70c3ff442e60d11c7078accdb9a37dc6ba50b3cb0b37d344d1b780 }

theorem domain_size :
    domain.n = 64 ∧ domain.k = 6 ∧
    domain.omega = 0x45af6345ec055e4d14a1e27164d8fdbd2d967f4be2f951558140d032f0a9ee53 ∧
    trapdoor ^ domain.n ≠ 1 := by decide +kernel

theorem shape_key :
    key.fixedCommitments.size = 19 ∧ key.permutation.commitments.size = 8 ∧
    key.cs.numAdviceColumns = 8 ∧ key.cs.numInstanceColumns = 2 := by decide +kernel

#assert_axioms key [propext, Classical.choice, Quot.sound] native []

end F1
end Midfall.CheckedGenerator.Backend
