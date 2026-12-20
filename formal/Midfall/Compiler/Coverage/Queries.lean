import Midfall.Compiler.Coverage.Expression

/-! Native query classes and commitment coverage. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2


/-- Keep phase numbers and signed rotations visible when comparing sites. -/
inductive Kind
  | advice (phase : Nat)
  | fixed
  | instance
  deriving DecidableEq

def classOf (c : Column) : Kind :=
  match c.columnType with
  | .advice a => .advice a.phase.val
  | .fixed => .fixed
  | .instance => .instance

def columnSite (q : Column × Rotation) : Nat × Int := (q.1.index,q.2.int)

variable {F : Type}

/-- Permuted columns must have the corresponding current-row query.
A simple selector does not have a transmitted fixed evaluation. -/
def InPermutation (cs : ConstraintSystem F) (c : Column) : Prop :=
  match classOf c with
  | .advice ph => ph = 0 ∧ (c.index,0) ∈ cs.adviceQueries.toList.map columnSite
  | .fixed => cs.hasSimpleSelectorCol c.index = false ∧
    (c.index,0) ∈ cs.fixedQueries.toList.map columnSite
  | .instance => (c.index,0) ∈ cs.instanceQueries.toList.map columnSite

instance (cs : ConstraintSystem F) (c : Column) : Decidable (InPermutation cs c) := by
  unfold InPermutation
  split <;> infer_instance

structure Queries (cs : ConstraintSystem F) : Prop where
  advice : cs.numAdviceColumns ≠ 0
  two : cs.numInstanceColumns = 2
  single : cs.adviceColumnPhaseNats.toList = List.replicate cs.numAdviceColumns 0
  noChallenges : cs.challengePhaseNats.toList = []
  inputs : cs.instanceQueries.toList.map columnSite = [(0,0),(1,0)]
  inst : ∀ q ∈ cs.instanceQueries.toList, classOf q.1 = .instance
  bounds : ∀ q ∈ cs.adviceQueries.toList, classOf q.1 = .advice 0 ∧
      q.1.index < cs.numAdviceColumns ∧ q.2.int.natAbs < 2^31
  covers : ∀ i ∈ List.range cs.numAdviceColumns,
      i ∈ cs.adviceQueries.toList.map (fun q => q.1.index)
  unique : (cs.adviceQueries.toList.map columnSite).Nodup
  fixed : ∀ q ∈ cs.fixedQueries.toList, classOf q.1 = .fixed ∧
      q.1.index < cs.numFixedColumns ∧ q.2.int = 0
  complete : cs.fixedQueries.size = cs.numFixedColumns
  separate : (cs.fixedQueries.toList.map columnSite).Nodup
  selectors : cs.numSimpleSelectors = ((List.range cs.numFixedColumns).filter cs.hasSimpleSelectorCol).length
  ordinary : (cs.fixedQueries.toList.filter fun q => !cs.hasSimpleSelectorCol q.1.index).length =
      cs.numFixedColumns - cs.numSimpleSelectors
  targets : ∀ g ∈ cs.gates.toList, ∀ a ∈ g.queriedSelectors.toList,
      a.isSimple = true → a.index < cs.numFixedColumns ∧ cs.hasSimpleSelectorCol a.index = true
  permutation : ∀ c ∈ cs.permutation.columns.toList, InPermutation cs c
  distinct : (cs.permutation.columns.toList.map fun c => (classOf c,c.index)).Nodup

def queriesOK (cs : ConstraintSystem F) : Bool :=
  decide (
    (cs.numAdviceColumns ≠ 0) ∧
    (cs.numInstanceColumns = 2) ∧
    (cs.adviceColumnPhaseNats.toList = List.replicate cs.numAdviceColumns 0) ∧
    (cs.challengePhaseNats.toList = []) ∧
    (cs.instanceQueries.toList.map columnSite = [(0,0),(1,0)]) ∧
    (∀ q ∈ cs.instanceQueries.toList, classOf q.1 = .instance) ∧
    (∀ q ∈ cs.adviceQueries.toList, classOf q.1 = .advice 0 ∧
      q.1.index < cs.numAdviceColumns ∧ q.2.int.natAbs < 2^31) ∧
    (∀ i ∈ List.range cs.numAdviceColumns,
      i ∈ cs.adviceQueries.toList.map (fun q => q.1.index)) ∧
    ((cs.adviceQueries.toList.map columnSite).Nodup) ∧
    (∀ q ∈ cs.fixedQueries.toList, classOf q.1 = .fixed ∧
      q.1.index < cs.numFixedColumns ∧ q.2.int = 0) ∧
    (cs.fixedQueries.size = cs.numFixedColumns) ∧
    ((cs.fixedQueries.toList.map columnSite).Nodup) ∧
    (cs.numSimpleSelectors = ((List.range cs.numFixedColumns).filter cs.hasSimpleSelectorCol).length) ∧
    ((cs.fixedQueries.toList.filter fun q => !cs.hasSimpleSelectorCol q.1.index).length =
      cs.numFixedColumns - cs.numSimpleSelectors) ∧
    (∀ g ∈ cs.gates.toList, ∀ a ∈ g.queriedSelectors.toList,
      a.isSimple = true → a.index < cs.numFixedColumns ∧ cs.hasSimpleSelectorCol a.index = true) ∧
    (∀ c ∈ cs.permutation.columns.toList, InPermutation cs c) ∧
    ((cs.permutation.columns.toList.map fun c => (classOf c,c.index)).Nodup))

theorem queriesOK_iff (cs : ConstraintSystem F) : queriesOK cs = true ↔ Queries cs := by
  rw [queriesOK,decide_eq_true_eq]
  constructor
  · rintro ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16⟩
    exact ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16⟩
  · intro h
    exact ⟨h.advice,h.two,h.single,h.noChallenges,h.inputs,h.inst,h.bounds,h.covers,h.unique,h.fixed,h.complete,h.separate,h.selectors,h.ordinary,h.targets,h.permutation,h.distinct⟩

instance (cs : ConstraintSystem F) : Decidable (Queries cs) :=
  decidable_of_iff _ (queriesOK_iff cs)


#assert_axioms queriesOK_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
