import Midfall.Compiler.Coverage.Arena.Validate
import Midfall.Compiler.Coverage.MemoryFor
import Midfall.Compiler.Coverage.Pcs.Requirements

/-! Project exact addresses from the allocator for an arbitrary circuit, key and PCS shape. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.PlanNew
namespace Arena

open Layout (allocated atOffset)
open WirePlan (top words)

variable {s : Streams} {n k : Nat} {key : Halo2VerifyingKey} {cfg : VerifierMemoryLayoutConfig}

/-- Parameters of the common memory layout. No quotient planner or emitter is invoked. -/
structure Spec where
  offset : Nat
  keyBytes : Nat
  transcript : Nat
  selectors : Nat
  evals : Nat
  commitments : Nat
  batch : Nat
  quotients : Nat
  state : Nat
  stack : Nat
  acc : Nat
  pcs : PcsMemoryRequirements

def spec (s : Streams) (n k : Nat) (key : Halo2VerifyingKey)
    (cfg : VerifierMemoryLayoutConfig) : Spec :=
  let desc := s.metadata.setNumPointSets k
  ⟨pn (atOffset (top s n k)),key.len,words s n k,s.simple,s.evals.length,
    commitmentG1Count desc,batchInvertInputWords desc n,s.quotient,cfg.quotientStateWords,
    cfg.quotientStackWords,cfg.accMsmTerms,cfg.pcs⟩

namespace Spec

variable (z : Spec)

def value (n : Nat) := pn (atOffset n)
def challenge := alignUp (z.offset+z.keyBytes) 32
def theta := alignUp (z.challenge+0) 32
def advice := alignUp (value (z.theta+7040) + z.evals*32) 32
def edge := value z.advice + z.commitments*128
def sel := alignUp z.edge 32
def invBytes := 192 + (z.batch-2)*32
def den := alignUp (z.sel+z.invBytes) 32
def tmp := alignUp (z.sel+z.selectors*32) 32
def stackStart := alignUp (z.tmp+z.state*32) 32
def stackBytes := Nat.max (z.stack*32) 192
def accBase := alignUp (Nat.max z.edge 28672) 32
def qBytes := z.pcs.qComTraceMsm.inputBytes
def fBytes := z.pcs.finalMsm.inputBytes
def smoke := natMaximumNonempty 160
  [z.qBytes,z.fBytes,z.acc*160,(z.quotients+z.selectors)*160]

def limits : List Nat :=
  [4096 + z.transcript*32,4096+1024,4096+32,4096+(2+z.selectors)*32,
   4672+800,z.offset-256+192,z.offset+z.keyBytes,z.challenge+0,
   z.theta+1664,value (z.theta+6688)+128,value (z.theta+7040)+z.evals*32,
   z.edge,z.sel+z.selectors*32,z.sel+z.invBytes,z.den+z.batch*32,
   z.stackStart+z.stackBytes,z.tmp+z.pcs.qEvalSourceTableWords*32,
   z.tmp+z.qBytes,z.tmp+z.fBytes,z.sel+z.smoke,z.accBase+z.acc*160,4096+576]

def trace := alignUp (natMaximumNonempty (4096+768) z.limits) 32

structure OK : Prop where
  aligned : z.offset % 32 = 0
  key : z.keyBytes % 32 = 0
  low : 5472 ≤ z.offset
  transcript : 4096 + z.transcript*32 ≤ z.offset
  output : 4096 + (2+z.selectors)*32 ≤ z.offset
  pcs : Pcs.Limited z.pcs

theorem decoded (n : Nat) : value n = n := by
  simp [value,pn,atOffset,ptrMemory,valueFromNat,Value.asUsizeNat]

end Spec

theorem model (h : Pcs.Limited cfg.pcs) : (spec s n k key cfg).OK := by
  simp only [spec,show ∀ i, pn (atOffset i) = i from Spec.decoded]
  refine ⟨?_,?_,?_,?_,?_,h⟩
  all_goals dsimp only
  · unfold top; omega
  · unfold Halo2VerifyingKey.len; omega
  all_goals unfold top; omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem trace_eq :
    (allocated s n k key (top s n k) cfg).traceU256Mptr = (spec s n k key cfg).trace :=
  rfl

theorem fixed : Fixed (allocated s n k key (top s n k) cfg) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Arena


#assert_axioms Arena.Spec.decoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.model [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.trace_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.fixed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
