import Midfall.Compiler.Opening.Live
import Midfall.Compiler.Transcript.Dimensions
import Midfall.Compiler.Stamp

/-! The remaining live inputs supplied by the transcript stage. The full
key image is sufficient for both quotient backends and all later openings.
The commitment order is that of the trace, before algebra evaluation. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Middle

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Lowering.Stage
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Direct (word heap)
open Opening (g1Stored g1Advice tailOf)
open Solidity (Bundle Stamped Protected viewOf)
open Midfall.LoweringV3 (payloadWord PayloadAgrees)


structure ParserLive {G : Type} (codec : G1Codec G) (l : Vm.Plan) (x : SnapXcript r G)
    (s : EvmState) : Prop where
  key : bytesAt s (pn l.memory.vkMptr) l.vk.len = l.vk.bytes
  advice : g1Advice codec s l x.trace
  multiplicities : g1Stored codec s (pn l.memory.lookupMCommsMptrBase)
    ((Parser.lookups x.trace).map (·.multiplicities))
  products : g1Stored codec s (pn l.memory.permZCommsMptrBase) (Parser.products x.trace)
  helpers : g1Stored codec s (pn l.memory.lookupHelperCommsMptrBase)
    ((Parser.lookups x.trace).flatMap (·.helperPolys.toList))
  accumulators : g1Stored codec s (pn l.memory.lookupZCommsMptrBase)
    ((Parser.lookups x.trace).map (·.accumulator))
  trash : g1Stored codec s (pn l.memory.trashcanCommsMptrBase) (Parser.trash x.trace)
  limbs : g1Stored codec s (pn l.memory.quotientLimbCommsMptrBase) x.alg.quotientLimbComs.toList
  x1 : heap s (pn l.memory.x1Mptr) = frWord x.r.x1
  x2 : heap s (pn l.memory.x2Mptr) = frWord x.r.x2
  x3 : heap s (pn l.memory.x3Mptr) = frWord x.r.x3
  x4 : heap s (pn l.memory.x4Mptr) = frWord x.r.x4
  fCom : bytesAt s (pn l.memory.fComMptr) 128 = codec.toEip x.r.fCom
  pi : bytesAt s (pn l.memory.piMptr) 128 = codec.toEip x.r.pi
  offset : heap s (pn l.memory.qEvalCptrMptr) = word l.proofLayout.qEvalCptr
  qEvals : ∀ i z, x.r.qEvalsOnX3[i]? = some z →
    wordFrom s.env.calldata (l.proofLayout.qEvalCptr + 32*i) = frWord z

end Midfall.CheckedGenerator.Middle
