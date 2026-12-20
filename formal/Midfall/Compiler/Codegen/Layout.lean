import Midfall.Compiler.Codegen.Build
import Lean.Data.Json

/-! Reproducible JSON views of compiler evidence. Proofs use the underlying typed data. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Codegen

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Generator.QuotientBlocks
open Release (Artifact Files)
open Lean (Json toJson)


namespace Report

private def sectionInfo (p : ProofSection) : Json :=
  Json.mkObj [("start",toJson p.start),("count",toJson p.itemCount),
    ("stride",toJson p.itemBytes),("bytes",toJson p.byteLen)]

private def groupInfo (q : ProofLookupCommitmentsLayout) : Json :=
  Json.mkObj [("index",toJson q.lookup),("helpers",sectionInfo q.helpers),
    ("accumulator",sectionInfo q.accumulator)]

def wire (l : ProofCalldataLayout) : Json :=
  let p := RepackedProofLayoutPlan.fromProofLayout l
  Json.mkObj [
    ("proofStart",toJson l.proofCptr),("proofEnd",toJson l.proofEnd),
    ("proofBytes",toJson l.proofLen),("compressedBytes",toJson (widthSum p.slots)),
    ("slots",toJson (p.slots.map fun | .g1 => "G1" | .fr => "Fr")),
    ("advicePhases",toJson (l.advicePhases.map sectionInfo)),
    ("lookupMultiplicities",sectionInfo l.lookupMultiplicities),
    ("permutationProducts",sectionInfo l.permutationProducts),
    ("lookups",toJson (l.lookups.map groupInfo)),("trash",sectionInfo l.trash),
    ("quotientLimbs",sectionInfo l.quotientLimbs),("evals",sectionInfo l.evals),
    ("fCom",sectionInfo l.fCom),("qEvals",sectionInfo l.qEvals),("pi",sectionInfo l.pi),
    ("quotientCommitment",toJson l.quotientCommCptr),("eval",toJson l.evalCptr),
    ("w",toJson l.wCptr),("qEval",toJson l.qEvalCptr)]

def lifetime : MemoryLifetime → String
  | .permanent => "permanent"
  | .phase .vkConstructorPayload => "vkConstructorPayload"
  | .phase .constructorSmoke => "constructorSmoke"
  | .phase .transcript => "transcript"
  | .phase .scalarInv => "scalarInv"
  | .phase .lagrangeBatchInvert => "lagrangeBatchInvert"
  | .phase .quotientVm => "quotientVm"
  | .phase .pcsFixed => "pcsFixed"
  | .phase .pcsQEvalSourceTable => "pcsQEvalSourceTable"
  | .phase .pcsQComTrace => "pcsQComTrace"
  | .phase .pcsFinalMsm => "pcsFinalMsm"
  | .phase .pcsPairing => "pcsPairing"
  | .phase .accumulatorMsm => "accumulatorMsm"
  | .phase .accumulatorPairingBatch => "accumulatorPairingBatch"
  | .phase .finalPairing => "finalPairing"
  | .phase .verifierReturn => "verifierReturn"
  | .phase .quotientReturn => "quotientReturn"

def region (r : MemoryRegion) : Json :=
  Json.mkObj [("name",toJson r.name),("start",toJson r.start),("bytes",toJson r.len),
    ("phase",toJson (lifetime r.lifetime))]

def origin : QuotientIdentitySource → Json
  | .gate gate label constraint name poly =>
    Json.mkObj [("kind","gate"),("gate",toJson gate),("gateName",toJson label),
      ("constraint",toJson constraint),("name",toJson name),("polynomial",toJson poly)]
  | .permutation i => Json.mkObj [("kind","permutation"),("identity",toJson i)]
  | .lookup i n name =>
    Json.mkObj [("kind","lookup"),("identity",toJson i),("lookup",toJson n),("name",toJson name)]
  | .trash i name => Json.mkObj [("kind","trash"),("index",toJson i),("name",toJson name)]

def destination : QuotientIdentityManifestTarget → Json
  | .main => Json.mkObj [("kind","main")]
  | .selector k i => Json.mkObj [("kind","selector"),("index",toJson k),("column",toJson i)]

def entry (t : QuotientIdentityManifestEntry) : Json :=
  Json.mkObj [("index",toJson t.globalIndex),("source",origin t.source),
    ("destination",destination t.target)]

/-- Reconstruct the generator's identity order independently of both
the rendered Solidity and the presence of a QVM payload. -/
def entries (delta : Fr r) (cs : ConstraintSystem (Fr r)) (l : Vm.Plan) :
    Except Fault (List QuotientIdentityManifestEntry) := do
  let p ← match Descriptor.parts (PlanNew.frFieldCtx delta) (Arithmetic.labels cs) l.meta_ l.data with
    | .ok p => .ok p
    | .error _ => quotientIdentityParts (PlanNew.frFieldCtx delta) (Arithmetic.labels cs) l.meta_ l.data
  p.allIdentities.mapM (Direct.entryOf l.sortedSimple)

def strategy : Target → Json
  | .qvm => Json.mkObj [("mode","qvm")]
  | .direct => Json.mkObj [("mode","direct"),("optimized",toJson false)]
  | .optimized opts => Json.mkObj [("mode","direct"),("optimized",toJson true),
      ("powers",toJson opts.powers),("linear",toJson opts.linear),("products",toJson opts.products),
      ("minTerms",toJson opts.minTerms),("maxTerms",toJson opts.maxTerms),
      ("maxWidth",toJson opts.maxWidth),("compact",toJson opts.compact)]

def lowering (l : Vm.Plan) : Json :=
  match l.quotient,l.direct with
  | some vm,none =>
    Json.mkObj [("bytes",toJson (bytesToNats vm.build.bytes)),
      ("constants",toJson (vm.build.consts.map fun w => hashHex w.toNat)),
      ("maxStack",toJson vm.build.maxStack),("stack",toJson vm.stackMptr),
      ("gaps",toJson vm.plan.selectorFold.gapsByIdentity),
      ("tailExponents",toJson vm.plan.selectorFold.tailExponents)]
  | none,some d => Json.mkObj [("table",toJson (d.table.map fun w => hashHex w.toNat)),
      ("selectorBase",toJson d.selectorAccMptr),("foldSites",toJson d.folds.sites.length)]
  | _,_ => .null

end Report




end Midfall.CheckedGenerator.Codegen
