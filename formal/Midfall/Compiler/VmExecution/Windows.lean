import Midfall.Compiler.DirectFamilies.Guard
import Midfall.LoweringV3.VkWindow

/-!
Gather just the initial words available to the quotient interpreter.
A constant occupies an aligned word. An opcode or its immediate is read
through a potentially unaligned MLOAD whose entire 32-byte window must
be present in the deployed VK payload following its INVALID byte.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.CheckedGenerator.Direct.Structured (Inputs Bindings Output)
open Midfall.CheckedGenerator.Fold (Bucket Row bucket weighted linearizationFold)
open Midfall.Generator.PlanNew (pn)

open Midfall.LoweringV3.VkWindow (runtimeBytes_toList)

def vkBase (l : Plan) := pn l.memory.vkMptr
def ySlot (l : Plan) := pn l.memory.yMptr
def witnessY (l : Plan) : Term := .load (0, ySlot l)

def inputFields (l : Plan) (B : Bindings) : Cells :=
  (ySlot l, witnessY l) :: B.fields

def offsets (vk : Halo2VerifyingKey) (q : PlannedQuotient) : List Nat :=
  let c := vk.quotientConstOffsetWords.getD 0
  let p := vk.quotientProgramOffsetWords.getD 0
  let table := (List.range q.build.consts.length).map fun i => 32 * (c+i)
  let code := (List.range q.program.len).map fun i => 32 * p+i
  (table ++ code).filter fun i => i+32 ≤ vk.len

/-- Constant-time byte indexing avoids repeatedly traversing the prefix
    of a large VK list. `window_runtime` relates this to the deployed code. -/
def window (vk : Halo2VerifyingKey) (i : Nat) : U256 :=
  loadWord (fun j => vk.bytes.data[j]?.getD 0) i

def windows (l : Plan) (q : PlannedQuotient) : Constants :=
  let cells := l.vk.bytes.data
  let payload := fun j : Nat => cells[j]?.getD 0
  (offsets l.vk q).map fun i => (vkBase l + i, loadWord payload i)

structure Live (l : Plan) (B : Bindings) (m : Memory) (s : EvmState) : Prop where
  reads : Direct.Structured.Reads B m s
  y : loadWord s.memory (ySlot l) = frWord (m 0 (ySlot l))
  key : bytesAt s (vkBase l) l.vk.len = l.vk.bytes

theorem window_runtime (vk : Halo2VerifyingKey) (i : Nat) :
    window vk i = wordFrom vk.runtimeBytes.data.toList (1 + i) := by
  rw [runtimeBytes_toList]
  unfold window loadWord wordFrom byteFrom
  apply Midfall.Yul.Word.foldl_congr
  intro j _ acc
  rw [Nat.add_assoc, Nat.add_comm 1]
  simp [List.getD]

theorem window_loaded {l : Plan} {s : EvmState}
    (hk : bytesAt s (vkBase l) l.vk.len = l.vk.bytes) (i : Nat) (hi : i + 32 ≤ l.vk.len) :
    loadWord s.memory (vkBase l + i) = window l.vk i := by
  have atByte (j : Nat) (hj : j < l.vk.len) :
      s.memory (vkBase l + j) = l.vk.bytes.data[j]?.getD 0 := by
    rw [← hk]
    simp [bytesAt, readBytes, hj]
  unfold window loadWord
  apply Midfall.Yul.Word.foldl_congr
  intro j hj acc
  have := List.mem_range.mp hj
  rw [Nat.add_assoc, atByte (i+j) (by omega)]

theorem Live.ready {l : Plan} {B : Bindings} {m : Memory} {s : EvmState}
    (h : Live l B m s) (q : PlannedQuotient) :
    Ready m s (inputFields l B) (windows l q) := by
  constructor
  · intro p u hu
    rcases List.mem_cons.mp hu with he | ht
    · cases he
      exact h.y
    · exact h.reads.ready.1 p u ht
  · intro p w hw
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hw
    have bound := of_decide_eq_true (List.mem_filter.mp hi).2
    cases he
    exact window_loaded h.key i bound

theorem Live.restrict {l : Plan} {B : Bindings} {m : Memory} {s t : EvmState}
    (h : Live l B m s) (he : t.memory = s.memory) : Live l B m t := by
  constructor
  · intro p hp
    rw [Direct.heap, he]
    exact h.reads p hp
  · rw [he, h.y]
  · unfold bytesAt
    rw [he]
    exact h.key

#assert_axioms window_runtime [propext, Quot.sound] native []
#assert_axioms window_loaded [propext, Quot.sound] native []
#assert_axioms Live.ready [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
