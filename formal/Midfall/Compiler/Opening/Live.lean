import Midfall.Compiler.Values
import Midfall.Compiler.Opening.Memory
import Midfall.Compiler.Opening.Layout
import Midfall.Compiler.Weights.Memory

/-!
The interface between quotient execution and the multipoint opening
block. Scalars in the algebra spill use transcript read order. G1
commitments are indexed in the actual memory regions, with the advice
phase permutation made explicit.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Direct (word heap)
open Weights (Algebra Trace)

/-- The four challenges as consumed by the PCS block. `x3` is already
truncated. The native transcript bridge relates it to the raw squeeze. -/
structure Tail (G : Type) where
  x1 : FrR
  x2 : FrR
  x3 : FrR
  x4 : FrR
  fCom : G
  qEvals : List FrR
  pi : G

def tailOf {G : Type} (k : Stage.PcsReads FrR G) : Tail G where
  x1 := k.x1
  x2 := k.x2
  x3 := k.x3
  x4 := k.x4
  fCom := k.fCom
  qEvals := k.qEvalsOnX3
  pi := k.pi

variable {G : Type}

def g1Stored (codec : G1Codec G) (s : EvmState) (base : Nat) (xs : List G) : Prop :=
  ∀ i Q, xs[i]? = some Q → bytesAt s (base + 128*i) 128 = codec.toEip Q

def g1Advice (codec : G1Codec G) (s : EvmState) (l : Vm.Plan) (tr : Trace G) : Prop :=
  ∀ (i j : Nat) Q, l.meta_.adviceIndices[i]? = some j →
    (tr.adviceCommitments.getD 0 #[])[i]? = some Q →
    bytesAt s (pn l.memory.adviceCommsMptrBase + 128*j) 128 = codec.toEip Q

def permutations (a : Algebra G) : List G :=
  (((a.permutationsEvaluated.map (·.coms.permutationProductCommitments)).getD 0 #[]).toList)

def lookupComms (a : Algebra G) : List (Logup.Committed G) :=
  (a.lookupsEvaluated.getD 0 #[]).toList.map (·.committed)

def trashComms (a : Algebra G) : List G :=
  (a.trashcansEvaluated.getD 0 #[]).toList.map (·.committed.trashCommitment)

structure Live (codec : G1Codec G) (generator : G) (vk : VerifyingKey FrR G) (o : CertOut)
    (tr : Trace G) (a : Algebra G) (es : Direct.Terms r) (k : Tail G)
    (before s : EvmState) : Prop where
  quotient : Solidity.QuotientValues o s a tr.y es
  frame : Frame before s
  x : heap s (pn o.out.plan.memory.xMptr) = frWord a.x
  evaluations : Weights.stored s (pn o.out.plan.memory.reversedEvalsMptr) (Weights.evaluations vk a)
  omega : heap s (header o.out.plan .omega) = frWord vk.domain.omega
  omegaInv : heap s (header o.out.plan .omegaInv) = frWord vk.domain.omegaInv
  base : bytesAt s (header o.out.plan .g1Base) 128 = codec.toEip generator
  fixed : g1Stored codec s (fixedBase o.out.plan) vk.fixedCommitments.toList
  sigma : g1Stored codec s (sigmaBase o.out.plan vk.fixedCommitments.size)
    vk.permutation.commitments.toList
  advice : g1Advice codec s o.out.plan tr
  multiplicities : g1Stored codec s (pn o.out.plan.memory.lookupMCommsMptrBase)
    ((lookupComms a).map (·.multiplicities))
  products : g1Stored codec s (pn o.out.plan.memory.permZCommsMptrBase) (permutations a)
  helpers : g1Stored codec s (pn o.out.plan.memory.lookupHelperCommsMptrBase)
    ((lookupComms a).flatMap (·.helperPolys.toList))
  accumulators : g1Stored codec s (pn o.out.plan.memory.lookupZCommsMptrBase)
    ((lookupComms a).map (·.accumulator))
  trash : g1Stored codec s (pn o.out.plan.memory.trashcanCommsMptrBase) (trashComms a)
  limbs : g1Stored codec s (pn o.out.plan.memory.quotientLimbCommsMptrBase) a.quotientLimbComs.toList
  x1 : heap s (pn o.out.plan.memory.x1Mptr) = frWord k.x1
  x2 : heap s (pn o.out.plan.memory.x2Mptr) = frWord k.x2
  x3 : heap s (pn o.out.plan.memory.x3Mptr) = frWord k.x3
  x4 : heap s (pn o.out.plan.memory.x4Mptr) = frWord k.x4
  fCom : bytesAt s (pn o.out.plan.memory.fComMptr) 128 = codec.toEip k.fCom
  pi : bytesAt s (pn o.out.plan.memory.piMptr) 128 = codec.toEip k.pi
  offset : heap s (pn o.out.plan.memory.qEvalCptrMptr) = word o.out.plan.proofLayout.qEvalCptr
  qEvals : ∀ i x, k.qEvals[i]? = some x →
    wordFrom s.env.calldata (o.out.plan.proofLayout.qEvalCptr + 32*i) = frWord x
  count : k.qEvals.length = o.out.plan.proofLayout.qEvals.itemCount


structure Paired (codec : G1Codec G) (l : Vm.Plan) (left right : G) (s t : EvmState) : Prop
    extends Frame s t where
  lhs : bytesAt t (pn l.memory.pairingLhsMptr) 128 = codec.toEip left
  rhs : bytesAt t (pn l.memory.pairingRhsMptr) 128 = codec.toEip right
  g2 : bytesAt t (header l .g2Base) 256 = bytesAt s (header l .g2Base) 256
  negSG2 : bytesAt t (header l .negSG2Base) 256 = bytesAt s (header l .negSG2Base) 256

end Midfall.CheckedGenerator.Opening
