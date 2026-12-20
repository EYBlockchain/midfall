import Midfall.Compiler.Coverage.Flow.Groups
import Midfall.Compiler.Coverage.Flow.Fields
import Midfall.Compiler.Coverage.Flow.Ends
import Midfall.Compiler.Coverage.TranscriptSize

/-! Numerical schedule for the concrete transcript parser. All dimensions come from the same protocol stream. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

/-- Provenance of the parser's input and storage dimensions. -/
structure Site where
  s : Streams
  pc : Nat
  k : Nat
  n : Nat
  bytes : Nat

abbrev buf : Nat := 4096

namespace Site
variable (z : Site)

def v := WirePlan.top z.s z.n z.k
def t := alignUp (alignUp (z.v+z.bytes) 32 + 0) 32
def evals := z.t + 7040
def a := alignUp (z.evals + z.s.evals.length*32) 32
def mult := z.a + 128*z.s.adv
def perm := z.mult + 128*z.s.chunks.length
def helper := z.perm + 128*z.s.sets
def prod := z.helper + 128*z.s.chunks.sum
def trash := z.prod + 128*z.s.chunks.length
def quotient := z.trash + 128*z.s.trash
def edge := z.a + 128*z.s.commitments.length
def beginN := 192+32*z.n
def afterAdvice := z.pc + 128*z.s.adv
def afterMult := z.afterAdvice + 128*z.s.chunks.length
def afterPerm := z.afterMult + 128*z.s.sets
def afterGroups := z.afterPerm + 128*helpers z.s.chunks
def afterTrash := z.afterGroups + 128*z.s.trash
def afterCom := z.pc + 128*z.s.commitments.length
def afterEval := z.afterCom + 32*z.s.evals.length
def q := z.afterEval + 128
def stop := z.q + 32*z.k + 128

def offsets := WirePlan.offsets z.s z.pc z.s.evals.length z.k

structure Fits : Prop where
  abi : z.stop+32+32*z.n < cap
  memory : z.edge < cap

theorem start_bound : buf + z.beginN + 128*z.s.adv ≤ z.v := by
  unfold v beginN buf WirePlan.top WirePlan.words WirePlan.preliminary divCeil
  omega

theorem whole_bound :
    buf + 32 + 128*(z.s.commitments.length+2) + 32*(z.s.evals.length+z.k) ≤ z.v := by
  unfold v buf WirePlan.top WirePlan.words WirePlan.complete divCeil
  omega

theorem v_le : z.v+z.bytes ≤ z.t := by unfold t alignUp; omega

theorem evals_le : z.t + 7040 + 32*z.s.evals.length ≤ z.a := by
  unfold a evals alignUp; omega

theorem count :
    z.s.commitments.length = z.s.adv + z.s.chunks.length + z.s.sets +
      helpers z.s.chunks + z.s.trash + z.s.quotient := z.s.length_commitments

theorem afterCom_eq : z.afterTrash + 128*z.s.quotient = z.afterCom := by
  unfold afterCom afterTrash afterGroups afterPerm afterMult afterAdvice
  rw [z.count]
  omega

theorem edge_eq : z.quotient + 128*z.s.quotient = z.edge := by
  unfold edge quotient trash prod helper perm mult
  rw [z.count,helpers]
  omega

theorem stop_eq : z.offsets.proofEnd = z.stop := by
  rw [offsets,WirePlan.proof_end]
  unfold stop q afterEval afterCom
  omega

theorem q_eq : z.offsets.qEvalCptr = z.q := by
  simp only [offsets,WirePlan.offsets,ProofSection.new,ProofSection.end,
    ProofCalldataLayout.wordSection,show Generator.g1Bytes = 128 by rfl,show Generator.wordBytes = 32 by rfl,
    WirePlan.look,Streams.lookupCommitments,q,afterEval,afterCom,z.s.length_commitments]
  omega

def first : Block :=
  visit "advice_walk" z.a z.s.adv ++
    [squeezeTo z.t] ++
    optional "lookup_m_walk" z.mult z.s.chunks.length ++
    [squeezeTo (z.t+32),squeezeTo (z.t+64)] ++
    optional "perm_z_walk" z.perm z.s.sets ++
    lookups z.helper z.prod z.s.chunks ++
    [squeezeTo (z.t+96)] ++
    optional "trashcan_walk" z.trash z.s.trash ++
    [squeezeTo (z.t+128)]

def second : Block :=
  visit "quotient_walk" z.quotient z.s.quotient ++
    [squeezeTo (z.t+160),readFields z.evals z.s.evals.length]

def last : Block :=
  [squeezeTo (z.t+192),squeezeTo (z.t+224)] ++
    absorbCopy (z.t+320) ++ cutAt (z.t+256) (z.t+6432) ++
    [repeatAt (32*z.k) (fieldBody true),squeezeTo (z.t+288)] ++ absorbCopy (z.t+448)

def trace : List Slot :=
  pointSlots z.a z.s.adv ++
    (.challenge z.t ::
    (pointSlots z.mult z.s.chunks.length ++
    (.challenge (z.t+32) :: .challenge (z.t+64) ::
    (pointSlots z.perm z.s.sets ++
    (groupSlots z.helper z.prod z.s.chunks ++
    (.challenge (z.t+96) ::
    (pointSlots z.trash z.s.trash ++ [.challenge (z.t+128)])))))))

def algebra : List Slot :=
  pointSlots z.quotient z.s.quotient ++
    (.challenge (z.t+160) :: fieldSlots .eval z.evals z.s.evals.length)

def pcs : List Slot :=
  [ .challenge (z.t+192),.challenge (z.t+224),.point (z.t+320),.cut (z.t+256) (z.t+6432) z.q ] ++
    (fieldSlots .qeval z.q z.k ++ [.challenge (z.t+288),.point (z.t+448)])

def all := z.trace ++ (z.algebra ++ z.pcs)
def proofCode := z.first ++ (z.second ++ z.last)

def code (err : Block) := introCode z.v z.pc z.stop z.n ++ (z.proofCode ++ closeCode z.stop err)
def positions := instanceOffsets (z.stop+32) z.n
def scriptAll := script buf z.pc z.beginN z.all
def events := preamble buf z.v z.n z.positions ++ z.scriptAll ++ [.check z.positions]

end Site

#assert_axioms Site.whole_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Site.q_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
