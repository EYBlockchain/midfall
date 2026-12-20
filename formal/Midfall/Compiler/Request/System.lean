import Midfall.Compiler.Request.Expression

/-! The complete constraint system. All arrays keep their order and
multiplicity, including query counts, annotations and selector flags.
This format neither derives fields from other fields nor omits metadata. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Request

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

namespace Codec

local infixr:60 " ×ᶜ " => pair

def gate : Codec (Gate (Fr r)) :=
  (utf8 ×ᶜ utf8.array ×ᶜ expression.array ×ᶜ selector.array ×ᶜ
    cell.array).map
    (fun x => (x.name, x.constraintNames, x.polys, x.queriedSelectors,
      x.queriedCells))
    (fun (a1,a2,a3,a4,a5) => ⟨a1,a2,a3,a4,a5⟩)
    (fun _ => rfl)

def logup : Codec (LogupBatchedArgument (Fr r)) :=
  (utf8 ×ᶜ expression ×ᶜ expression.array.array ×ᶜ expression.array).map
    (fun x => (x.name, x.selector, x.inputExpressions, x.tableExpressions))
    (fun (a1,a2,a3,a4) => ⟨a1,a2,a3,a4⟩)
    (fun _ => rfl)

def trash : Codec (TrashArgument (Fr r)) :=
  (utf8 ×ᶜ expression ×ᶜ expression.array).map
    (fun x => (x.name, x.selector, x.constraintExpressions))
    (fun (a1,a2,a3) => ⟨a1,a2,a3⟩)
    (fun _ => rfl)

def query : Codec (Column × Rotation) := column ×ᶜ rotation

def annotation : Codec (Column × String) := column ×ᶜ utf8

def system : Codec (ConstraintSystem (Fr r)) :=
  (natural ×ᶜ natural ×ᶜ natural ×ᶜ natural ×ᶜ
    selectorFlag.array ×ᶜ natural ×ᶜ natural.array ×ᶜ phase.array ×ᶜ
    phase.array ×ᶜ gate.array ×ᶜ query.array ×ᶜ natural.array ×ᶜ
    query.array ×ᶜ query.array ×ᶜ permutation ×ᶜ logup.array ×ᶜ
    trash.array ×ᶜ annotation.array ×ᶜ column.array ×ᶜ natural.option).map
    (fun x => (x.numFixedColumns, x.numAdviceColumns, x.numInstanceColumns, x.numSelectors,
      x.selectorFlags, x.numChallenges, x.unblindedAdviceColumns, x.adviceColumnPhase,
      x.challengePhase, x.gates, x.adviceQueries, x.numAdviceQueries,
      x.instanceQueries, x.fixedQueries, x.permutation, x.lookups,
      x.trashcans, x.generalColumnAnnotations, x.constants, x.minimumDegree))
    (fun (a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20) => ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20⟩)
    (fun _ => rfl)

end Codec

#assert_axioms Codec.system [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Request

