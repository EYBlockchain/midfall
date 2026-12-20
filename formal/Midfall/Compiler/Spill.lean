import Midfall.Generator.PlanNew
import Midfall.Compiler.Runs

/-!
The fixed theta offsets encode three private PCS arrays of 28, 65 and
56 words. When a request exceeds any one of these capacities, lay out
all three arrays consecutively after the trace word. Keep the receipt's
memory map, the relative window descriptor and all physical Yul pointers
in sync. The permanent part of theta and every query address stay fixed.
-/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Spill

open Midfall Midfall.Generator Midfall.Generator.PlanNew

def needed (p : PcsMemoryRequirements) : Bool :=
  decide (thetaRotPointsCapWords < p.rotPointsWords ∨
    thetaX1PowersCapWords < p.x1PowersWords ∨ thetaQEvalSetCapWords < p.qEvalSetWords)

def start (m : VerifierMemoryLayout) := m.traceU256Mptr + 32
def powers (m : VerifierMemoryLayout) := start m + m.pcs.rotPointsWords * 32
def evals (m : VerifierMemoryLayout) := powers m + m.pcs.x1PowersWords * 32
def limit (m : VerifierMemoryLayout) := evals m + m.pcs.qEvalSetWords * 32

def relocate (m : VerifierMemoryLayout) (r : MemoryRegion) : MemoryRegion :=
  if r.name == "rot_points" then { r with start := start m }
  else if r.name == "x1_powers" then { r with start := powers m }
  else if r.name == "q_eval_set" then { r with start := evals m }
  else r

def windows (m : VerifierMemoryLayout) : ThetaWindowLayout :=
  let t := pn m.thetaMptr
  {m.thetaWindows with
   rotPointsWord := (start m - t) / 32
   x1PowersWord := (powers m - t) / 32
   qEvalSetWord := (evals m - t) / 32
   rotPointsCapWords := m.pcs.rotPointsWords
   x1PowersCapWords := m.pcs.x1PowersWords
   qEvalSetCapWords := m.pcs.qEvalSetWords }

def adjust (m : VerifierMemoryLayout) : VerifierMemoryLayout :=
  let move := needed m.pcs
  { m with
    map := if move then ⟨m.map.regions.map (relocate m)⟩ else m.map
    thetaWindows := if move then windows m else m.thetaWindows
    rotPointsMptr := if move then ptrMemory (valueFromNat (start m)) else m.rotPointsMptr
    x1PowersMptr := if move then ptrMemory (valueFromNat (powers m)) else m.x1PowersMptr
    qEvalSetMptr := if move then ptrMemory (valueFromNat (evals m)) else m.qEvalSetMptr }

variable {m : VerifierMemoryLayout}

theorem retained (h : needed m.pcs = false) : adjust m = m := by
  unfold adjust
  rw [h]
  rfl

theorem reserved (h : needed m.pcs = true) :
    (adjust m).rotPointsMptr = ptrMemory (valueFromNat (start m)) ∧
    (adjust m).x1PowersMptr = ptrMemory (valueFromNat (powers m)) ∧
    (adjust m).qEvalSetMptr = ptrMemory (valueFromNat (evals m)) ∧
    (adjust m).map.regions = m.map.regions.map (relocate m) ∧
    (adjust m).thetaWindows = windows m := by
  simp only [adjust,h,ite_true,and_self]

theorem ordered (m : VerifierMemoryLayout) :
    m.traceU256Mptr + 32 ≤ start m ∧
    start m + 32 * m.pcs.rotPointsWords ≤ powers m ∧
    powers m + 32 * m.pcs.x1PowersWords ≤ evals m ∧
    evals m + 32 * m.pcs.qEvalSetWords ≤ limit m := by
  unfold limit evals powers start
  omega

theorem capacities (h : m.thetaWindows = ThetaWindowLayout.compatibility) :
    m.pcs.rotPointsWords ≤ (adjust m).thetaWindows.rotPointsCapWords ∧
    m.pcs.x1PowersWords ≤ (adjust m).thetaWindows.x1PowersCapWords ∧
    m.pcs.qEvalSetWords ≤ (adjust m).thetaWindows.qEvalSetCapWords := by
  cases hm : needed m.pcs with
  | true =>
    rw [(reserved hm).2.2.2.2]
    exact ⟨le_rfl,le_rfl,le_rfl⟩
  | false =>
    rw [retained hm,h]
    simp only [needed,decide_eq_false_iff_not,not_or,not_lt] at hm
    exact hm

#assert_axioms retained [propext, Classical.choice, Quot.sound] native []
#assert_axioms reserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms ordered [propext, Classical.choice, Quot.sound] native []
#assert_axioms capacities [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Spill
