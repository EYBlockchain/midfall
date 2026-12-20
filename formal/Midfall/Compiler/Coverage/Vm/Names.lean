import Midfall.Compiler.Descriptor
import Midfall.Compiler.Coverage.Vm.Rows

/-! Diagnostic repair for generated identities. A manually supplied gate may have fewer labels than polynomials. Fill only missing positions with their decimal index. The raw key, the native verifier, transcript parameters and the source-facing accessors are untouched. The equivalent Rust adapter would extend a local copy of constraint_names before indexing, using the same deterministic spelling. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Diagnostics


variable {F : Type} {g : Gate F} {s : ConstraintSystem F} {i j : Nat}

/-- A deterministic diagnostic label. Polynomial identity is still its
numeric gate and polynomial indices, even if user labels coincide. -/
def missing (i : Nat) : String := "constraint_" ++ toString i

def extra (g : Gate F) :=
  ((List.range' g.constraintNames.size (g.polys.size - g.constraintNames.size)).map missing).toArray

def gate (g : Gate F) : Gate F :=
  { g with constraintNames := g.constraintNames ++ extra g }

/-- Local planner copy only. Do not replace the native verifier's key. -/
def cs (s : ConstraintSystem F) := {s with gates := s.gates.map gate}

def legacy [BEq F] (f : FieldCtx F) (s : ConstraintSystem F)
    (a : ConstraintSystemMeta) (d : Data) :=
  quotientIdentityParts f (cs s) a d

def parts [BEq F] (f : FieldCtx F) (s : ConstraintSystem F)
    (a : ConstraintSystemMeta) (d : Data) : Except Fault QuotientIdentityParts :=
  Descriptor.parts f (cs s) a d

def planner [BEq F] (f : FieldCtx F) (s : ConstraintSystem F)
    (a : ConstraintSystemMeta) (d : Data) :=
  quotientProgramPlan f (cs s) a d

theorem size (g : Gate F) :
    (gate g).constraintNames.size = max g.constraintNames.size g.polys.size := by
  simp only [gate,Array.size_append,extra,List.size_toArray,List.length_map,List.length_range']
  omega

theorem unchanged (h : g.polys.size ≤ g.constraintNames.size) : gate g = g := by
  simp [gate,extra,Nat.sub_eq_zero_of_le h]

theorem complete (h : ∀ g ∈ s.gates.toList, g.polys.size ≤ g.constraintNames.size) :
    cs s = s := by
  have he : s.gates.map gate = s.gates := by
    apply Array.toList_inj.mp
    rw [Array.toList_map]
    exact (List.map_congr_left (g := id) (fun g hg => unchanged (h g hg))).trans (List.map_id _)
  rw [cs,he]

theorem prior (h : i < g.constraintNames.size) :
    (gate g).constraintName i = g.constraintName i := by
  simp only [Gate.constraintName,gate,Array.getElem?_append_left h]

theorem appended (h : g.constraintNames.size ≤ i) (hi : i < g.polys.size) :
    (gate g).constraintName i = .ok (missing i) := by
  have hk : i - g.constraintNames.size < g.polys.size - g.constraintNames.size := by omega
  simp [Gate.constraintName,gate,Array.getElem?_append_right h,extra,hk,
    Nat.add_sub_of_le h]

theorem total (h : i < g.polys.size) :
    ∃ x, (gate g).constraintName i = .ok x := by
  have hh : i < (gate g).constraintNames.size := by rw [size]; omega
  exact ⟨(gate g).constraintNames[i],by rw [Gate.constraintName,Array.getElem?_eq_getElem hh]⟩

theorem applied (s : ConstraintSystem F) :
    ∀ g ∈ (cs s).gates.toList, g.polys.size ≤ g.constraintNames.size := by
  intro g hg
  rw [cs,Array.toList_map] at hg
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
  rw [size]
  exact Nat.le_max_right ..

theorem idempotent (s : ConstraintSystem F) : cs (cs s) = cs s :=
  complete (applied s)

theorem target (g : Gate F) : Direct.target (gate g) = Direct.target g := rfl

theorem lower (s : ConstraintSystem F) : Direct.lower (cs s) = Direct.lower s := by
  funext e
  induction e <;> rw [Direct.lower,Direct.lower] <;> first | rfl | simp_all only

theorem compiled (s : ConstraintSystem F) (gs : List (Gate F)) :
    Direct.compileGates (cs s) (gs.map gate) = Direct.compileGates s gs := by
  induction gs with
  | nil => rfl
  | cons a gs ih =>
    rw [List.map_cons,Direct.compileGates,Direct.compileGates,ih,lower]
    rfl

theorem compile (s : ConstraintSystem F) :
    Direct.compileGates (cs s) (cs s).gates.toList =
      Direct.compileGates s s.gates.toList := by
  rw [show (cs s).gates = s.gates.map gate from rfl,Array.toList_map,compiled]

theorem equations (s : ConstraintSystem F) :
    ((cs s).gates.toList.flatMap fun g => g.polys.toList) =
      (s.gates.toList.flatMap fun g => g.polys.toList) := by
  rw [cs,Array.toList_map,List.flatMap_map]
  rfl

theorem same_expressions (s : ConstraintSystem F) :
    expressions (cs s) = expressions s := by
  rw [expressions,equations]
  rfl

theorem degree (s : ConstraintSystem F) : (cs s).degree = s.degree := by
  simp only [ConstraintSystem.degree,cs,← Array.foldl_toList,Array.toList_map,List.foldl_map]
  rfl

end Diagnostics

#assert_axioms Diagnostics.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.unchanged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.prior [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.appended [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.applied [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.idempotent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.target [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.lower [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.compiled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.compile [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.equations [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.same_expressions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.degree [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
