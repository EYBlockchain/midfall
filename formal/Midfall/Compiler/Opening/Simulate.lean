import Midfall.Compiler.Opening.Barycentric
import Midfall.Compiler.Opening.Atomic

/-!
The reverse Horner traversal, including the first zero inversion.
The same guard list drives the success or revert branch of the target
execution proof and the success or panic branch of native `fEval`.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

open Midfall.Lowering (FrR)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times)


def Row.Valid (row : Row) (m : Memory) (x3 : Term) : Prop :=
  row.points.size = row.evals.size ∧
  (fieldArray m row.points).toList.Nodup ∧
  row.inverse.eval m = ((row.guard x3).eval m)⁻¹

def termStep (x2 x3 acc : Term) (row : Row) : Term :=
  plus (times acc x2) (row.value x3)

def guards (rows : List Row) (x3 : Term) := rows.reverse.map (fun r => r.guard x3)

def fValue (rows : List Row) (x2 x3 : Term) : Term :=
  rows.reverse.foldl (termStep x2 x3) (.lit 0)

def inverseFault : Fault := .panic "proofs/src/poly/kzg/mod.rs:479"

def Reflects (m : Memory) (gs : List Term) (v : Term) (e : Except Fault FrR) : Prop :=
  (Clean m gs ∧ e = .ok (v.eval m)) ∨ (¬Clean m gs ∧ e = .error inverseFault)

theorem Row.step (row : Row) (m : Memory) (x2 x3 a : Term)
    (h : row.Valid m x3) (hg : (row.guard x3).eval m ≠ 0) :
    nativeStep (x2.eval m) (x3.eval m) (a.eval m) (row.native m) =
      .ok ((termStep x2 x3 a row).eval m) := by
  have hs : (fieldArray m row.points).size = (fieldArray m row.evals).size := by
    simpa only [fieldArray,Array.size_map] using h.1
  have hz := (row.guard_iff m x3 h.2.1).mp hg
  rw [native,nativeStep_eq _ _ _ _ _ _ hs h.2.1,ite_eq_right hz,termStep,
    Vm.Execution.plus_eval,Vm.Execution.times_eval,row.value_eq m x3 h.1 h.2.1 h.2.2 hg]

theorem Row.fault (row : Row) (m : Memory) (x2 x3 a : Term)
    (h : row.Valid m x3) (hg : (row.guard x3).eval m = 0) :
    nativeStep (x2.eval m) (x3.eval m) (a.eval m) (row.native m) =
      .error inverseFault := by
  have hs : (fieldArray m row.points).size = (fieldArray m row.evals).size := by
    simpa only [fieldArray,Array.size_map] using h.1
  have hz := not_ne_iff.mp (mt (row.guard_iff m x3 h.2.1).mpr (not_ne_iff.mpr hg))
  rw [native,nativeStep_eq _ _ _ _ _ _ hs h.2.1,ite_eq_left hz]
  rfl

theorem fold_rows (rows : List Row) (m : Memory) (x2 x3 a : Term)
    (h : ∀ row ∈ rows, row.Valid m x3) :
    Reflects m (rows.map (fun r => r.guard x3)) (rows.foldl (termStep x2 x3) a)
      ((rows.map (fun r => r.native m)).foldlM
        (nativeStep (x2.eval m) (x3.eval m)) (a.eval m)) := by
  induction rows generalizing a with
  | nil => exact .inl ⟨by simp [Clean],rfl⟩
  | cons row rs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons,List.map_cons,List.foldl_cons,List.foldlM_cons]
    have hc : Clean m (row.guard x3 :: rs.map fun r => r.guard x3) ↔
        (row.guard x3).eval m ≠ 0 ∧ Clean m (rs.map fun r => r.guard x3) := by
      simp only [Clean,List.forall_mem_cons]
    by_cases hg : (row.guard x3).eval m = 0
    · rw [row.fault m x2 x3 a h.1 hg]
      exact .inr ⟨fun c => (hc.mp c).1 hg,rfl⟩
    · rw [row.step m x2 x3 a h.1 hg]
      rcases ih (termStep x2 x3 a row) h.2 with h | h
      · exact .inl ⟨hc.mpr ⟨hg,h.1⟩,h.2⟩
      · exact .inr ⟨fun c => h.1 (hc.mp c).2,h.2⟩

theorem simulate_rows (rows : List Row) (m : Memory) (x2 x3 : Term)
    (ps ys : Array (Array FrR)) (qs : List FrR)
    (hr : rows.map (fun r => r.native m) = (ps.toList.zip ys.toList).zip qs)
    (h : ∀ row ∈ rows, row.Valid m x3) :
    Reflects m (guards rows x3) (fValue rows x2 x3)
      (MultiPrepare.fEval ps ys qs (x2.eval m) (x3.eval m)) := by
  rw [fEval_eq,← hr,← List.map_reverse]
  apply fold_rows rows.reverse m x2 x3 (.lit 0)
  simpa using h

#assert_axioms simulate_rows [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
