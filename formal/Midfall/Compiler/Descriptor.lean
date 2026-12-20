import Midfall.Generator.PlanNew

/-!
Identity schedule for backends which emit every permutation, lookup and
trash row through structured callbacks. Gates have their normal executable
PLONK expressions. For the other families the compiler needs the row number,
origin and destination. A lookup with k chunks contributes k + 2 rows.

The shared upstream ABI has a mandatory expression field even for native
descriptors. Embed the row as a reference to a reserved, non-loadable token.
These references have no execution semantics. The arithmetic packet proof
excludes them from the instruction stream. The Direct emitter consumes only
the metadata and checks the fold sites against the resulting manifest.
-/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Descriptor

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientEvaluator Midfall.Generator.QuotientFold
open Midfall.Generator.QuotientFoldCompute Midfall.Generator.PlanNew

def lookupOrigins (chunks : List Nat) : List Nat :=
  chunks.zipIdx.flatMap fun (k,i) => List.replicate (k+2) i

def callback (index : Nat) (origin : QuotientIdentitySource) : QuotientIdentity :=
  ⟨⟨index,origin⟩, [], "", .main, .mem (.tokenOffset 255 index)⟩

def parts {F : Type} [BEq F] (field : FieldCtx F) (cs : ConstraintSystem F)
    (meta_ : ConstraintSystemMeta) (data : Data) : Except Fault QuotientIdentityParts := do
  let ev0 := Evaluator.new field cs meta_ data
  let (gateItems, _ev) ← evRunOn gateComputationsTagged ev0
  let gateExprs ← (cs.gates.toList.flatMap fun gate => gate.polynomials.toList).mapM
    (fun poly => quotientExprFromPlonkExpr field.repr meta_ data poly)
  unless gateItems.length == gateExprs.length do
    panicF (siteQ 830 "gate Yul expressions and typed expressions must stay aligned")
  let permItems := List.range meta_.protocol.quotient.permutation
  let lookupItems := lookupOrigins meta_.protocol.lookupChunks
  let trashItems := List.range meta_.protocol.quotient.trash
  let sortedSimple := sortedNats meta_.simpleSelectorCols
  let permutationBase := gateItems.length
  let lookupBase := permutationBase + permItems.length
  let trashBase := lookupBase + lookupItems.length
  let selectorTarget (col : Nat) : Except Fault QuotientTarget := do
    .ok (QuotientTarget.selector (← expectQ (positionOf sortedSimple col) 848
      "selector column present"))
  let gates ← (gateItems.zip gateExprs).zipIdx.mapM fun ((item, expr), globalIndex) => do
    let target ← match item.simpleSelectorIndex with
      | some col => selectorTarget col
      | none => .ok QuotientTarget.main
    let m : QuotientIdentityMetadata :=
      { globalIndex := globalIndex,
        source := QuotientIdentitySource.gate item.gateIndex item.gateName
          item.constraintIndex item.constraintName item.polynomialIndex }
    pure ({ meta_ := m, lines := item.lines, var := item.var, target := target,
            expr := expr } : QuotientIdentity)
  let permutation ← permItems.zipIdx.mapM fun (_, i) =>
    pure (callback (permutationBase+i) (.permutation i))
  let lookup ← lookupItems.zipIdx.mapM fun (j, i) =>
    pure (callback (lookupBase+i) (.lookup i j ("lookup_" ++ toString j)))
  let trash ← trashItems.zipIdx.mapM fun (_, i) =>
    pure (callback (trashBase+i) (.trash i (trashManifestName cs i)))
  unless gates.length == meta_.protocol.quotient.gates do
    panicF (siteQ 944 "gate identity count must match protocol plan")
  unless permutation.length == meta_.protocol.quotient.permutation do
    panicF (siteQ 949 "permutation identity count must match protocol plan")
  unless lookup.length == meta_.protocol.quotient.lookup do
    panicF (siteQ 954 "lookup identity count must match protocol plan")
  unless trash.length == meta_.protocol.quotient.trash do
    panicF (siteQ 959 "trash identity count must match protocol plan")
  pure ({ gates := gates, permutation := permutation, lookup := lookup, trash := trash,
          sortedSimple := sortedSimple } : QuotientIdentityParts)

end Midfall.CheckedGenerator.Descriptor
