import Midfall.Compiler.Coverage.VkFrozen
import Midfall.Compiler.Coverage.Metadata

/-! Address-independent evaluation operands. The relative address is taken from the layout itself. Both the existing VM token semantics and the concrete absolute query resolver see the same cell. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkRelativeG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkRelativeG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


namespace Relative

open Midfall.Generator.PlanNew (pn)
open Midfall.Generator.QuotientBlocks
open Midfall.CheckedGenerator.Vm.Execution (physical)

def start : Nat := ThetaWindowLayout.compatibility.reversedEvalsWord * Generator.wordBytes

def offset (j : Nat) : Nat := start + j*32

def symbolic (l : VerifierMemoryLayout) : VerifierMemoryLayout :=
  { l with reversedEvalsMptr := ptrMemory (.identifier "THETA_MPTR" start) }

def cell (l : VerifierMemoryLayout) (j : Nat) : Generator.Word :=
  Generator.Word.range (Generator.Word.fromPtr l.reversedEvalsMptr) j

def operand (j : Nat) : QuotientMem := .tokenOffset qMemTheta (offset j)

theorem start_value : start = 7040 := rfl

theorem addr (m : ConstraintSystemMeta) (v : Halo2VerifyingKey) (p : Ptr)
    (c : VerifierMemoryLayoutConfig) :
    let l := VerifierMemoryLayout.new m v p c
    l.reversedEvalsMptr = ptrMemory (valueFromNat (pn l.thetaMptr + start)) := by
  let base := alignUp (alignUp (pn p + v.len) Generator.wordBytes +
    m.challengeIndices.length * Generator.wordBytes) Generator.wordBytes
  have ht : pn (ptrMemory (valueFromNat base)) = base := by
    simp [pn,ptrMemory,valueFromNat,Value.asUsizeNat]
  change ptrMemory (valueFromNat (base + start)) =
    ptrMemory (valueFromNat (pn (ptrMemory (valueFromNat base)) + start))
  rw [ht]

def Located (l : VerifierMemoryLayout) : Prop :=
  l.reversedEvalsMptr = ptrMemory (valueFromNat (pn l.thetaMptr + start))

theorem layout (m : ConstraintSystemMeta) (v : Halo2VerifyingKey) (p : Ptr)
    (c : VerifierMemoryLayoutConfig) : Located (VerifierMemoryLayout.new m v p c) := addr m v p c

variable {j : Nat} {l : VerifierMemoryLayout}

theorem symbolic_cell (l : VerifierMemoryLayout) (j : Nat) :
    cell (symbolic l) j =
      Generator.Word.fromPtr (ptrMemory (.identifier "THETA_MPTR" (offset j))) := by
  simp [cell,symbolic,Generator.Word.range,Generator.Word.fromPtr,Ptr.add,Value.add,ptrMemory,
    offset,show Generator.wordBytes = 32 from rfl]

theorem symbolic_operand (l : VerifierMemoryLayout) (j : Nat) :
    wordToQuotientExpr (cell (symbolic l) j) = .ok (.mem (operand j)) := by
  rw [symbolic_cell]
  have hn : (offset j : Int) ≠ 0 := by unfold offset; rw [start_value]; omega
  have ht : QuotientBuilder.quotientMemTokenFromName "THETA_MPTR" = some qMemTheta := rfl
  simp only [wordToQuotientExpr,Generator.Word.loc,Generator.Word.fromPtr,ptrMemory,
    ptrToQuotientMem,Int.toNat_natCast,ht,beq_iff_eq]
  rw [ite_eq_right (show ¬(offset j : Int) < 0 from by omega),ite_eq_right hn]
  rfl

theorem concrete_cell (h : Located l) (j : Nat) :
    Direct.wordAddress (cell l j) = some (pn l.thetaMptr + offset j) := by
  unfold Located at h
  rw [cell,h]
  simp [Generator.Word.range,Generator.Word.fromPtr,Ptr.add,Value.add,ptrMemory,valueFromNat,
    offset,Direct.wordAddress,Generator.Word.loc,show Generator.wordBytes = 32 from rfl,
    start_value]
  omega

theorem width (hj : j < 2000) : offset j < 2^32 ∧ offset j % 32 = 0 := by
  unfold offset
  rw [start_value]
  omega

theorem fits (hj : j < 2000) : Vm.fits (operand j) = true :=
  decide_eq_true ⟨by decide,width hj⟩

theorem physical_address (l : Vm.Plan) (hj : j < 2000) :
    physical l (memKey (operand j)) = some (pn l.memory.thetaMptr + offset j) := by
  rw [operand,memKey,Nat.mod_eq_of_lt (width hj).1]
  rfl

theorem same_cell (l : Vm.Plan) (hl : Located l.memory) (hj : j < 2000) :
    physical l (memKey (operand j)) = Direct.wordAddress (cell l.memory j) :=
  (physical_address l hj).trans (concrete_cell hl j).symm

theorem eval_bound {v : Key} {n b : Nat} {cs : Array Nat} (h : Initial v n b cs) :
    (schedule v b cs).metadata.numEvals < 2000 := by
  have ht := h.fits.traces
  rw [Streams.length_pcs] at ht
  exact ht

end Relative


end Vk

#assert_axioms Vk.Relative.start_value [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.addr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.symbolic_cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.symbolic_operand [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.concrete_cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.fits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.physical_address [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.same_cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.eval_bound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

