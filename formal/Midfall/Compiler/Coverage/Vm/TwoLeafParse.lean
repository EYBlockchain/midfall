import Midfall.Compiler.Coverage.Vm.TwoLeafExport
import Midfall.Compiler.Backend.Poseidon.Key
import Midfall.Compiler.DeciderRequest.Model

/-! Read the exported two-leaf circuit and the public test setup, checking the planner and accumulator metadata. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM

namespace Export

open Midfall.Conformance Midfall.Instances.PoseidonFixture

structure Description where
  system : ConstraintSystem (Fr r)
  domain : EvaluationDomain (Fr r)
  transcript : Nat
  witness : Nat

def parseSystem : Except String Description := do
  let v ← jParse keyText
  let c ← jParse systemText
  let p ← jParse paramsText
  let info ← parseVk v
  let .ok dom := EvaluationDomain.new Release.Pinned.field info.csDegree info.k
    | throw "invalid evaluation domain"
  unless dom.n == info.n && info.csDegree == (← jNat c "cs_degree") &&
      info.truncatedChallenges && info.scalarNumBits == 255 && info.transcriptRepr.size == 32 &&
      bytesToNatBE info.transcriptRepr < r &&
      dom.omega.val == bytesToNatBE (← jHexFixed v "omega_be_hex" 32) &&
      dom.omegaInv.val == bytesToNatBE (← jHexFixed v "omega_inv_be_hex" 32) do
    throw "invalid verifier profile"
  let fixed ← jHexArr v "fixed_commitments_compressed_hex"
  let perm ← jHexArr v "permutation_commitments_compressed_hex"
  let phases ← jNatArr v "advice_column_phase"
  let aq ← jQueryArr v "advice_queries"
  let flags ← jSelectorFlags v "selector_flags"
  unless phases.size == info.numAdviceColumns && aq.all (fun q => q.1 < phases.size) do
    throw "invalid advice columns"
  let bare : ConstraintSystem (Fr r) :=
    { ConstraintSystem.default with
      numFixedColumns := info.numFixedColumns
      numAdviceColumns := info.numAdviceColumns
      numInstanceColumns := info.numInstanceColumns
      numSelectors := flags.size
      selectorFlags := flags
      numChallenges := info.numChallenges
      adviceColumnPhase := phases.map fun ph => { val := ph }
      adviceQueries := aq.map fun (i,d) =>
        (⟨i,.advice {phase := ⟨phases[i]?.getD 0⟩}⟩,.value d)
      numAdviceQueries := (Array.range info.numAdviceColumns).map fun i =>
        (aq.filter fun q => q.1 == i).size
      instanceQueries := (← jQueryArr v "instance_queries").map fun (i,d) =>
        (⟨i,.instance⟩,.value d)
      fixedQueries := (← jQueryArr v "fixed_queries").map fun (i,d) =>
        (⟨i,.fixed⟩,.value d) }
  let cs : ConstraintSystem (Fr r) :=
    { bare with
      challengePhase := (← jNatArr c "challenge_phase").map fun ph => ({val := ph} : Phase)
      gates := ← (← jArray c "gates").mapM jGate
      permutation := {columns := ← (← jArray c "permutation_columns").mapM jColumnOf}
      lookups := ← jLookups (← jArray c "lookups")
      trashcans := ← (← jArray c "trashcans").mapM jTrash }
  unless fixed.size == cs.numFixedColumns && perm.size == cs.permutation.columns.size &&
      cs.lookups.size == (← jNat v "num_lookups") && cs.trashcans.size == (← jNat v "num_trashcans") do
    throw "circuit and key disagree"
  let a ← jObject p "accumulator"
  let witness := bytesToNatBE (← jHexFixed p "trapdoor_s_be_hex" 32)
  unless (← jString p "srs_kind") == "public-test-only" &&
      1 < witness && witness < r &&
      (← jNat p "num_instances") == 16 && info.nbPublicInputs == 16 &&
      info.numInstanceColumns == 2 && info.numCommittedInstances == 1 &&
      (← jNat p "final_acc_offset") == 4 && (← jNat a "offset") == 4 &&
      (← jString a "kind") == "pointAndScalar" &&
      (← jNat a "limb_bits") == 56 && (← jNat a "num_limbs") == 7 &&
      (← jNat a "payload_words") == 12 && (← jArray a "fixed_scalar_tail").isEmpty &&
      dom.k == 20 && (← jNat p "k") == 20 && (← jNat p "ivc_k") == 19 &&
      (← jString p "g2_compressed_hex") == (← jString p "ivc_g2_compressed_hex") &&
      (← jString p "s_g2_compressed_hex") == (← jString p "ivc_s_g2_compressed_hex") do
    throw "incompatible public test profile"
  return ⟨cs,dom,bytesToNatBE info.transcriptRepr,witness⟩

end Export



end Midfall.CheckedGenerator.Coverage.TwoLeaf
