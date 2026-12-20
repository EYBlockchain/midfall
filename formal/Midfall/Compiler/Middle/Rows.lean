import Midfall.Compiler.Middle.Interface
import Midfall.Compiler.Transcript.Row

/-! Decorate the parser's ordered slots with their native transcript
values. Each lookup contributes all its helpers, then its accumulator,
even though the target stores them in distinct contiguous arrays. -/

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
open Solidity (Bundle Stamped Protected viewOf Mode)
open Midfall.LoweringV3 (payloadWord PayloadAgrees)

open Midfall.CheckedGenerator.Parser (Row Slot Event Dimensions Saved advice products lookups trash helperGroup)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open NativeSchedule (permCount evalCount)

variable {G : Type} {codec : G1Codec G} {vk : VerifyingKey FrR G} {l : Vm.Plan}
  {x : SnapXcript r G} {s : EvmState} {cd : Bytes} {p q n : Nat}


def pointRows : Nat → List G → List (Row G)
  | _,[] => []
  | dst,Q::qs => .point dst Q :: pointRows (dst+128) qs

def fieldRows (make : Nat → FrR → Row G) : Nat → List FrR → List (Row G)
  | _,[] => []
  | dst,z::zs => make dst z :: fieldRows make (dst+32) zs

def groupRows : Nat → Nat → List (Logup.Committed G) → List (Row G)
  | _,_,[] => []
  | a,b,v::vs => pointRows a v.helperPolys.toList ++
      (.point b v.accumulator :: groupRows (a+128*v.helperPolys.size) (b+128) vs)

def traceRows (l : Vm.Plan) (tr : Weights.Trace G) : List (Row G) :=
  let m := l.memory
  pointRows (pn m.adviceCommsMptrBase) (advice tr) ++
    (.challenge (pn m.thetaMptr) tr.theta ::
    (pointRows (pn m.lookupMCommsMptrBase) ((lookups tr).map (·.multiplicities)) ++
    (.challenge (pn m.betaMptr) tr.beta :: .challenge (pn m.gammaMptr) tr.gamma ::
    (pointRows (pn m.permZCommsMptrBase) (products tr) ++
    (groupRows (pn m.lookupHelperCommsMptrBase) (pn m.lookupZCommsMptrBase) (lookups tr) ++
    (.challenge (pn m.trashChallengeMptr) tr.trashChallenge ::
    (pointRows (pn m.trashcanCommsMptrBase) (trash tr) ++
      [.challenge (pn m.yMptr) tr.y])))))))

def algebraRows (vk : VerifyingKey FrR G) (l : Vm.Plan) (a : Weights.Algebra G) : List (Row G) :=
  let m := l.memory
  pointRows (pn m.quotientLimbCommsMptrBase) a.quotientLimbComs.toList ++
    (.challenge (pn m.xMptr) a.x :: fieldRows .eval (pn m.reversedEvalsMptr) (Weights.evaluations vk a))

def tailRows (l : Vm.Plan) (k : PcsReads FrR G) : List (Row G) :=
  let m := l.memory
  let p := l.proofLayout.qEvalCptr
  [ .challenge (pn m.x1Mptr) k.x1, .challenge (pn m.x2Mptr) k.x2, .point (pn m.fComMptr) k.fCom
  , .cut (pn m.x3Mptr) (pn m.qEvalCptrMptr) p k.x3raw ] ++
    (fieldRows .qeval p k.qEvalsOnX3 ++ [.challenge (pn m.x4Mptr) k.x4,.point (pn m.piMptr) k.pi])

def rows (vk : VerifyingKey FrR G) (l : Vm.Plan) (x : SnapXcript r G) :=
  traceRows l x.trace ++ (algebraRows vk l x.alg ++ tailRows l x.r)

end Midfall.CheckedGenerator.Middle
