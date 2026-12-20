import Midfall.Compiler.Coverage.Queries

/-! Resource dimensions in the native language. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

variable {F : Type}

/-- The native blinding rule is evaluated on the input, before either
quotient compiler or any layout planning. -/
def blindCount (cs : ConstraintSystem F) : Option Nat :=
  cs.blindingFactors.toOption

theorem blindCount_iff (cs : ConstraintSystem F) (b : Nat) :
    blindCount cs = some b ↔ cs.blindingFactors = .ok b := by
  unfold blindCount
  cases cs.blindingFactors <;> simp [Except.toOption]

/-- Source profile version 1. All sizes apply to native data, before
planning, compression, or rendering. Zero gates and an empty argument
family are distinct cases. Individual gates may have no polynomials. -/
structure Dimensions (cs : ConstraintSystem F) (degree n blind : Nat) : Prop where
  degree : 3 ≤ degree ∧ degree ≤ 9
  advice : cs.numAdviceColumns ≤ 64
  fixed : cs.numFixedColumns ≤ 128
  totalWeight : ((expressions cs).map weight).sum ≤ 32768
  depth : ∀ e ∈ expressions cs, height e ≤ 128
  gates : cs.gates.size ≤ 128
  equations : 0 < (cs.gates.toList.flatMap fun g => g.polys.toList).length ∧
      (cs.gates.toList.flatMap fun g => g.polys.toList).length ≤ 128
  opened : cs.adviceQueries.size ≤ 256
  permutation : cs.permutation.columns.size ≤ 64
  lookups : cs.lookups.size ≤ 16
  lookupShapes : ∀ l ∈ cs.lookups.toList, 0 < l.inputExpressions.size ∧ l.inputExpressions.size ≤ 32 ∧
      0 < l.tableExpressions.size ∧ l.tableExpressions.size ≤ 32 ∧
      ∀ row ∈ l.inputExpressions.toList, row.size = l.tableExpressions.size
  trash : cs.trashcans.size ≤ 16
  trashShapes : ∀ t ∈ cs.trashcans.toList,
      0 < t.constraintExpressions.size ∧ t.constraintExpressions.size ≤ 64
  blind : blindCount cs = some blind ∧ blind < 2^31
  publicSize : n < 2^31
  rotations : ∀ q ∈ cs.adviceQueries.toList, q.2.int.natAbs ≤ 32767

def dimensionsOK (cs : ConstraintSystem F) (degree n blind : Nat) : Bool :=
  decide (
    (3 ≤ degree ∧ degree ≤ 9) ∧
    (cs.numAdviceColumns ≤ 64) ∧
    (cs.numFixedColumns ≤ 128) ∧
    (((expressions cs).map weight).sum ≤ 32768) ∧
    (∀ e ∈ expressions cs, height e ≤ 128) ∧
    (cs.gates.size ≤ 128) ∧
    (0 < (cs.gates.toList.flatMap fun g => g.polys.toList).length ∧
      (cs.gates.toList.flatMap fun g => g.polys.toList).length ≤ 128) ∧
    (cs.adviceQueries.size ≤ 256) ∧
    (cs.permutation.columns.size ≤ 64) ∧
    (cs.lookups.size ≤ 16) ∧
    (∀ l ∈ cs.lookups.toList, 0 < l.inputExpressions.size ∧ l.inputExpressions.size ≤ 32 ∧
      0 < l.tableExpressions.size ∧ l.tableExpressions.size ≤ 32 ∧
      ∀ row ∈ l.inputExpressions.toList, row.size = l.tableExpressions.size) ∧
    (cs.trashcans.size ≤ 16) ∧
    (∀ t ∈ cs.trashcans.toList,
      0 < t.constraintExpressions.size ∧ t.constraintExpressions.size ≤ 64) ∧
    (blindCount cs = some blind ∧ blind < 2^31) ∧
    (n < 2^31) ∧
    (∀ q ∈ cs.adviceQueries.toList, q.2.int.natAbs ≤ 32767))

theorem dimensionsOK_iff (cs : ConstraintSystem F) (degree n blind : Nat) : dimensionsOK cs degree n blind = true ↔ Dimensions cs degree n blind := by
  rw [dimensionsOK,decide_eq_true_eq]
  constructor
  · rintro ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15⟩
    exact ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15⟩
  · intro h
    exact ⟨h.degree,h.advice,h.fixed,h.totalWeight,h.depth,h.gates,h.equations,h.opened,h.permutation,h.lookups,h.lookupShapes,h.trash,h.trashShapes,h.blind,h.publicSize,h.rotations⟩

instance (cs : ConstraintSystem F) (degree n blind : Nat) : Decidable (Dimensions cs degree n blind) :=
  decidable_of_iff _ (dimensionsOK_iff cs degree n blind)


#assert_axioms blindCount_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms dimensionsOK_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
