import Midfall.Compiler.Coverage.Pcs.Msm
import Midfall.Compiler.Coverage.Pcs.RowCode
import Midfall.Compiler.Coverage.Pcs.Stage

/-! A definitional decomposition of the actual KZG emitter and its exact successful production result. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
namespace Render

variable {s : IntermediateSets} {m : ConstraintSystemMeta} {d : Data}
  {w : VerifierMemoryLayout} {bs : Grouping} {cs : List CommitmentEntry}
  {i j : Nat} {r : Int} {ps : List Int} {p : Pass} {a : Cursor} {tr : Bool}

def whole (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (tr : Bool) : Except Fault (List Lines) := do
  let sets ← intermediateSets m d
  let n := sets.pointSets.length
  if n == 0 then return []
  let groups ← commitmentsBySet sets n
  let _ ← traceWalk sets
  let ev ← (enumIdx groups).mapM (evaluateAt? sets w.pcsQEvalSourceTableMptr)
  let _ ← traceBlock? m d w groups
  let rows ← interpolate? sets
  let endMsm ← final? m d w groups tr n
  pure ([walk (rotations sets) ++ []]
    ++ (if powerCount groups > 0 then [powers (powerCount groups) tr] else [])
    ++ ev ++ [] ++ [rows,endMsm,pair w])

private theorem afterIte {α β : Type} (c : Prop) [Decidable c] (a b : Except Fault α)
    (f : α → Except Fault β) :
    ((if c then a else b) >>= f) = (if c then (a >>= f) else (b >>= f)) := by
  split <;> rfl

private theorem afterFault {α β : Type} (e : Fault) (f : α → Except Fault β) :
    ((throw e : Except Fault α) >>= f) = throw e := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem whole_eq (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (tr : Bool) : computations m d w tr false = whole m d w tr := by
  rw [whole,computations]
  simp only [traceBlock?,interpolate?,final?,bind_assoc,pure_bind,afterIte,afterFault]
  rfl

theorem total (h : Planned m d s bs) (hf : Columns m d)
    (w : VerifierMemoryLayout) (tr : Bool) :
    computations m d w tr false = .ok (blocks m d w s bs tr) := by
  rw [whole_eq,whole]
  refine consume h.generated ?_
  dsimp only
  rw [ite_eq_right (mt beq_iff_eq.mp (Nat.ne_of_gt h.positive))]
  refine consume h.grouped ?_
  obtain ⟨_,hx⟩ := traceWalk_ok s
  refine consume hx ?_
  refine consume (mapped (f := evaluationAt s w.pcsQEvalSourceTableMptr) ?_) ?_
  · rintro ⟨i,cs⟩ hc
    exact evaluateAt_ok h hc _
  obtain ⟨_,ht⟩ := traceBlock_ok hf w bs
  refine consume ht ?_
  refine consume (interpolate_ok s) ?_
  refine consume (final_ok hf h.groups.size.symm) ?_
  simp only [List.append_nil]
  rfl

end Render

end Pcs


#assert_axioms Pcs.Render.whole_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.total [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
