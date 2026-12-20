import Midfall.Compiler.NativeGates
import Midfall.Compiler.Symbol

/-! Memory-indexed field assignments shared by both quotient modes.
The symbolic input includes the transcript openings and the Lagrange
triple. No commitment or transcript operation is abstracted by these
definitions. Instantiation of the input binds each cell to its address. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

structure Inputs where
  read : Slot → Term
  delta : FrR
  pe : Array (Permutation.SetEvaluated Term)
  le : Array (Logup.Evals Term)
  te : Array (Trash.Eval Term)
  common : Permutation.CommonEvaluated Term
  x : Term
  xn : Term
  beta : Term
  gamma : Term
  theta : Term
  trash : Term
  tri : LagrangeTriple Term

def evalSet (m : Memory) (s : Permutation.SetEvaluated Term) : Permutation.SetEvaluated FrR :=
  ⟨s.permutationProductEval.eval m, s.permutationProductNextEval.eval m,
    s.permutationProductLastEval.map (Term.eval m)⟩

def evalLookup (m : Memory) (s : Logup.Evals Term) : Logup.Evals FrR :=
  ⟨s.multiplicitiesEval.eval m, s.helperEvals.map (Term.eval m),
    s.accumulatorEval.eval m, s.accumulatorNextEval.eval m⟩

def evalTrash (m : Memory) (s : Trash.Eval Term) : Trash.Eval FrR := ⟨s.trashEval.eval m⟩

def Inputs.args (I : Inputs) (m : Memory) : Arguments r where
  delta := I.delta
  pe := I.pe.map (evalSet m)
  le := I.le.map (evalLookup m)
  te := I.te.map (evalTrash m)
  common := ⟨I.common.permutationEvals.map (Term.eval m)⟩
  x := I.x.eval m
  xn := I.xn.eval m
  beta := I.beta.eval m
  gamma := I.gamma.eval m
  theta := I.theta.eval m
  trash := I.trash.eval m

def Inputs.lagrange (I : Inputs) (m : Memory) : LagrangeTriple FrR :=
  ⟨I.tri.lLast.eval m, I.tri.lBlind.eval m, I.tri.l0.eval m⟩

def Inputs.readAt (I : Inputs) (m : Memory) (s : Slot) : FrR := (I.read s).eval m

def Inputs.values (I : Inputs) (cs : ConstraintSystem FrR) (m : Memory) :=
  Direct.values cs (I.readAt m)

def Inputs.queries (I : Inputs) (cs : ConstraintSystem FrR) : Values Term where
  advice := inputs cs.adviceQueries fun c t => I.read (.advice c t)
  fixed := inputs cs.fixedQueries fun c t =>
    if cs.hasSimpleSelectorCol c then .lit 1 else I.read (.fixed c t)
  inst := inputs cs.instanceQueries fun c t => I.read (.instanceCol c t)
  challenges := Array.ofFn fun i : Fin cs.numChallenges => I.read (.challenge i.val)

def evalValues (m : Memory) (v : Values Term) : Values FrR :=
  ⟨v.advice.map (Term.eval m), v.fixed.map (Term.eval m), v.inst.map (Term.eval m),
    v.challenges.map (Term.eval m)⟩

theorem queries_correct (I : Inputs) (cs : ConstraintSystem FrR) (m : Memory) :
    I.values cs m = evalValues m (I.queries cs) := by
  simp only [Inputs.values, Direct.values, Inputs.queries, inputs, evalValues, Array.map_map,
    Array.map_ofFn, Function.comp_def, Inputs.readAt, apply_ite (Term.eval m), Term.eval]

/-- A certificate records every denominator on which LogUp performs
    a partial inversion. Empty chunks have no denominators. -/
structure Output where
  guards : List Term
  permutation : Array Term
  lookup : Array Term
  trash : Array Term

def nonzero (m : Memory) (xs : List Term) : Prop := ∀ x ∈ xs, x.eval m ≠ 0

instance (m : Memory) (xs : List Term) : Decidable (nonzero m xs) := by
  unfold nonzero
  infer_instance

def Output.good (O : Output) (m : Memory) : Prop := nonzero m O.guards

instance (O : Output) (m : Memory) : Decidable (O.good m) :=
  inferInstanceAs (Decidable (nonzero m O.guards))

def Output.terms (O : Output) : Array Term := O.permutation ++ O.lookup ++ O.trash

def toRows (m : Memory) (xs : Array Term) : Terms r := xs.map fun x => (none, x.eval m)

def Output.extra (O : Output) (m : Memory) : Terms r := toRows m O.terms

def inverseFault : Fault := .panic "proofs/src/plonk/logup.rs:460"

def minus (a b : Term) : Term := a.add b.neg

@[simp] theorem minus_eval (m : Memory) (a b : Term) :
    (minus a b).eval m = a.eval m - b.eval m := by
  simp [minus, Term.eval, sub_eq_add_neg]

#assert_axioms queries_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms minus_eval [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

