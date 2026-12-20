import Midfall.Compiler.DirectFamilies.Simulation

/-! The four permutation families in source order. The left product
uses the zipped (possibly truncated) columns and openings. The right
product covers every column with a running delta power. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Permutation (SetEvaluated atIndex chunkOf numChunksOf)

def columnTerm (cs : ConstraintSystem FrR) (v : Values Term) (col : Column) :
    Except Fault Term := do
  let i ← cs.getAnyQueryIndex col Rotation.cur
  match col.columnType with
  | .advice _ => atIndex v.advice i "advice"
  | .fixed => atIndex v.fixed i "fixed"
  | .instance => atIndex v.inst i "instance"

theorem column_correct (m : Memory) (cs : ConstraintSystem FrR) (v : Values Term)
    (col : Column) :
    let q := evalValues m v
    Sim (Term.eval m) (columnTerm cs v col) (Permutation.columnEval cs col q.advice q.fixed q.inst) := by
  dsimp only [columnTerm, Permutation.columnEval]
  cases h : cs.getAnyQueryIndex col Rotation.cur with
  | error => exact Checks.reject _ _ _
  | ok i =>
    simp only [Bind.bind, Except.bind]
    cases col.columnType
    all_goals
      first
      | exact atIndex_correct (Term.eval m) v.advice i _ _
      | exact atIndex_correct (Term.eval m) v.fixed i _ _
      | exact atIndex_correct (Term.eval m) v.inst i _ _

private theorem chunk_map {A B : Type} (f : A → B) (xs : Array A) (i d : Nat) :
    chunkOf (xs.map f) i d = (chunkOf xs i d).map f := by
  simp [chunkOf]

def productTerm (cs : ConstraintSystem FrR) (v : Values Term) (I : Inputs)
    (d i : Nat) : Except Fault Term := do
  let s ← atIndex I.pe i "permutation set"
  let cols := chunkOf cs.permutation.columns i d
  let perms := chunkOf I.common.permutationEvals i d
  let mut left := s.permutationProductNextEval
  for (col, perm) in List.zip cols perms do
    let x ← columnTerm cs v col
    left := .mul left (.add (.add x (.mul I.beta perm)) I.gamma)
  let mut right := s.permutationProductEval
  let mut delta := Term.mul (.mul I.beta I.x) (.lit (powVartime I.delta (i * d)))
  for col in cols do
    let x ← columnTerm cs v col
    right := .mul right (.add (.add x delta) I.gamma)
    delta := .mul delta (.lit I.delta)
  return .mul (minus left right) (minus (.lit 1) (.add I.tri.lLast I.tri.lBlind))

def permutationTerms (cs : ConstraintSystem FrR) (degree : Nat) (v : Values Term)
    (I : Inputs) : Except Fault (Array Term) := do
  let d := degree - 2
  unless d > 0 do throw (.panic "permutation requires degree at least 3")
  let first := match I.pe[0]? with
    | some s => [Term.mul I.tri.l0 (minus (.lit 1) s.permutationProductEval)]
    | none => []
  let last := match I.pe.toList.reverse.head? with
    | some s =>
      let z := s.permutationProductEval
      [Term.mul (minus (.mul z z) z) I.tri.lLast]
    | none => []
  let middle ← (List.zip (I.pe.toList.drop 1) I.pe.toList).mapM fun (s, prev) =>
    match prev.permutationProductLastEval with
    | none => .error (.panic "missing previous-set last evaluation")
    | some x => .ok (Term.mul (minus s.permutationProductEval x) I.tri.l0)
  let n := min I.pe.size (min (numChunksOf cs.permutation.columns.size d)
    (numChunksOf I.common.permutationEvals.size d))
  let products ← (List.range n).mapM (productTerm cs v I d)
  return (first ++ last ++ middle ++ products).toArray

theorem permutation_correct (m : Memory) (cs : ConstraintSystem FrR) (degree : Nat)
    (v : Values Term) (I : Inputs) :
    let q := evalValues m v
    let a := I.args m
    let t := I.lagrange m
    Sim (Array.map (Term.eval m)) (permutationTerms cs degree v I)
      (Permutation.expressions cs degree a.pe a.common q.advice q.fixed q.inst
        t.l0 t.lLast t.lBlind a.beta a.gamma a.x a.delta) := by
  dsimp only [permutationTerms, Permutation.expressions, Inputs.args, Inputs.lagrange]
  by_cases hd : degree - 2 > 0
  · simp only [hd, ite_true, Array.size_map, Array.toList_map, ← List.map_drop,
      List.zip_map, List.mapM_map, Function.comp_def]
    refine Sim.bind (f := List.map (Term.eval m)) (Sim.mapM ?_ _) fun middle => ?_
    · rintro ⟨s, prev⟩
      simp only [Prod.map, evalSet]
      cases prev.permutationProductLastEval with
      | none => exact Checks.reject _ _ _
      | some => exact Sim.pure (by simp [Term.eval])
    refine Sim.bind (f := List.map (Term.eval m)) (Sim.mapM ?_ _) fun products => ?_
    · intro i
      unfold productTerm
      refine Sim.bind (atIndex_correct (evalSet m) I.pe i _ _) fun s => ?_
      rw [chunk_map, List.zip_map_right, List.forIn_map]
      refine Sim.bind (f := Term.eval m) ?_ fun left => ?_
      · refine Sim.loop ?_ _ _
        rintro ⟨col, perm⟩ acc
        exact Sim.bind (column_correct m cs v col) fun _ => Sim.pure rfl
      refine Sim.bind (f := Prod.map (Term.eval m) (Term.eval m)) ?_ fun right => ?_
      · refine Sim.loop ?_ _ _
        intro col acc
        exact Sim.bind (column_correct m cs v col) fun _ => Sim.pure rfl
      exact Sim.pure (by simp [Term.eval, Prod.map])
    · refine Sim.pure ?_
      simp only [Array.getElem?_map, ← List.map_reverse, List.head?_map, List.map_toArray,
        List.map_append]
      cases I.pe[0]? <;> cases I.pe.toList.reverse.head? <;> simp [Term.eval, evalSet]
  · simp only [hd, ite_false]
    exact Checks.reject _ _ _

#assert_axioms column_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms permutation_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

