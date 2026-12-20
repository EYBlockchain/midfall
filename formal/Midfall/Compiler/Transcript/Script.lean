import Midfall.Compiler.Transcript.Run

/-! The target schedule is computed independently from native VK counts
and physical memory destinations. It is compared to every translated effect. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV3.VkWindow (wordFrom_cdWord)
open Direct (num word number_eval)
open Vm.Execution (Opcode Expr Stmt Block Code)

open Midfall.Generator.PlanNew (pn)
open NativeSchedule (permCount evalCount)

variable {G : Type} {codec : G1Codec G} {vk : VerifyingKey FrR G} {l : Vm.Plan}
  {x : SnapXcript r G} {s : EvmState} {cd : Bytes} {t u v : Transcript}
  {p q tm n dst : Nat} {mem : Ram}

/-- A slot is one native transcript event and the material the Solidity
implementation must retain from it. The Q evaluation spill is in calldata. -/
inductive Slot where
  | point (dst : Nat)
  | eval (dst : Nat)
  | qeval (pos : Nat)
  | challenge (dst : Nat)
  | cut (dst slot pos : Nat)
  deriving Repr, DecidableEq

def Slot.advance (p : Nat) : Slot → Nat
  | .point _ => p+128
  | .eval _ | .qeval _ => p+32
  | _ => p

def Slot.nextSize (n : Nat) : Slot → Nat
  | .point _ => n+128
  | .eval _ | .qeval _ => n+32
  | _ => 32

def Slot.effects (tm p n : Nat) : Slot → List Effect
  | .point dst => [.point (tm+n) p,.copy dst p]
  | .eval dst => [.check [p],.store dst (.atom (.input p)),.store (tm+n) (.atom (.input p))]
  | .qeval _ => [.check [p],.store (tm+n) (.atom (.input p))]
  | .challenge dst => [.squeeze tm n dst]
  | .cut dst slot _ =>
    [.squeeze tm n dst,.store dst (.masked dst),.store slot (.atom (.lit (word p)))]

def script (tm : Nat) : Nat → Nat → List Slot → List Effect
  | _,_,[] => []
  | p,n,a :: as => a.effects tm p n ++ script tm (a.advance p) (a.nextSize n) as

def startWords (tm vk n : Nat) : List Effect :=
  [ .store tm (.read vk)
  , .store (tm+32) (.atom (.lit 0))
  , .store (tm+64) (.atom (.lit 0))
  , .store (tm+96) (.atom (.lit 0))
  , .store (tm+128) (.atom (.lit 0))
  , .store (tm+160) (.atom (.lit (word n))) ]

def publicWords : Nat → List Nat → List Effect
  | _, [] => []
  | a, p :: ps => .store a (.atom (.input p)) :: publicWords (a+32) ps

def preamble (tm vk n : Nat) (ps : List Nat) :=
  startWords tm vk n ++ publicWords (tm+192) ps ++ [.check ps]

def pointSlots : Nat → Nat → List Slot
  | _,0 => []
  | dst,n+1 => .point dst :: pointSlots (dst+128) n

def fieldSlots (make : Nat → Slot) : Nat → Nat → List Slot
  | _,0 => []
  | dst,n+1 => make dst :: fieldSlots make (dst+32) n

def groupSlots : Nat → Nat → List Nat → List Slot
  | _,_,[] => []
  | a,b,n::ns => pointSlots a n ++ (.point b :: groupSlots (a+128*n) (b+128) ns)

def traceSlots (vk : VerifyingKey FrR G) (l : Vm.Plan) : List Slot :=
  let m := l.memory
  pointSlots (pn m.adviceCommsMptrBase) vk.cs.numAdviceColumns ++
    (.challenge (pn m.thetaMptr) ::
    (pointSlots (pn m.lookupMCommsMptrBase) vk.cs.lookups.size ++
    (.challenge (pn m.betaMptr) :: .challenge (pn m.gammaMptr) ::
    (pointSlots (pn m.permZCommsMptrBase) (permCount vk) ++
    (groupSlots (pn m.lookupHelperCommsMptrBase) (pn m.lookupZCommsMptrBase) (lookupSizes vk) ++
    (.challenge (pn m.trashChallengeMptr) ::
    (pointSlots (pn m.trashcanCommsMptrBase) vk.cs.trashcans.size ++
      [.challenge (pn m.yMptr)])))))))

def algebraSlots (vk : VerifyingKey FrR G) (l : Vm.Plan) : List Slot :=
  let m := l.memory
  pointSlots (pn m.quotientLimbCommsMptrBase) (readAlgebraQuotientCount Features.solidity vk) ++
    (.challenge (pn m.xMptr) :: fieldSlots .eval (pn m.reversedEvalsMptr) (evalCount vk))

def tailSlots (l : Vm.Plan) : List Slot :=
  let m := l.memory
  let p := l.proofLayout.qEvalCptr
  [ .challenge (pn m.x1Mptr), .challenge (pn m.x2Mptr), .point (pn m.fComMptr)
  , .cut (pn m.x3Mptr) (pn m.qEvalCptrMptr) p ] ++
    (fieldSlots .qeval p l.proofLayout.qEvals.itemCount ++
      [.challenge (pn m.x4Mptr),.point (pn m.piMptr)])

def slots (vk : VerifyingKey FrR G) (l : Vm.Plan) :=
  traceSlots vk l ++ (algebraSlots vk l ++ tailSlots l)

def expected (vk : VerifyingKey FrR G) (l : Vm.Plan) (pv : PlanView) :=
  let tm := pv.memory.transcriptMptr
  let n := pv.numInstances
  let ps := publicPositions pv
  preamble tm (pn l.memory.vkMptr) n ps ++
    script tm l.proofLayout.proofCptr (192 + 32*n) (slots vk l) ++ [.check ps]



end Midfall.CheckedGenerator.Parser
