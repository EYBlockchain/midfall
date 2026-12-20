import Midfall.Compiler.DirectFamilies.Guarded
import Midfall.Compiler.DirectFamilies.Expression

/-! LogUp helper and accumulator constraints. The Horner compression
uses the actual query callback. Only elements passed to the inversion
loop generate guards. This excludes the table denominator, which the
native function only multiplies. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

abbrev Chunk := Array (Array (Expression FrR))

def compress (v : Values Term) (θ : Term) (es : Array (Expression FrR)) :
    Except Fault Term := do
  let xs ← mapExceptArray (Expression.evaluate (symbolicCallbacks v)) es
  return xs.foldl (fun a x => Term.add (.mul a θ) x) (.lit 0)

def nativeCompress (v : Values FrR) (θ : FrR) (es : Array (Expression FrR)) :
    Except Fault FrR := do
  let xs ← mapExceptArray (Expression.evaluate (Family.lookup.callbacks v)) es
  return xs.foldl (fun a x => a * θ + x) 0

theorem compress_correct (m : Memory) (v : Values Term) (θ : Term)
    (es : Array (Expression FrR)) :
    Sim (Term.eval m) (compress v θ es)
      (nativeCompress (evalValues m v) (θ.eval m) es) := by
  unfold compress nativeCompress
  refine Sim.bind (Sim.mapArray (expression_correct m v .lookup) _) fun xs => Sim.pure ?_
  exact array_fold (f := Term.eval m) (g := Term.eval m)
    (v := fun a x => a * θ.eval m + x) (u := fun a x => Term.add (.mul a θ) x)
    (fun _ _ => rfl) xs (.lit 0)

def denominators (v : Values Term) (θ β : Term) (chunk : Chunk) :
    Except Fault (Array Term) :=
  mapExceptArray (fun es => do return Term.add (← compress v θ es) β) chunk

def nativeDenominators (v : Values FrR) (θ β : FrR) (chunk : Chunk) :
    Except Fault (Array FrR) :=
  mapExceptArray (fun es => do return (← nativeCompress v θ es) + β) chunk

theorem denominators_correct (m : Memory) (v : Values Term) (θ β : Term) (chunk : Chunk) :
    Sim (Array.map (Term.eval m)) (denominators v θ β chunk)
      (nativeDenominators (evalValues m v) (θ.eval m) (β.eval m) chunk) := by
  refine Sim.mapArray ?_ chunk
  intro es
  exact Sim.bind (compress_correct m v θ es) fun _ => Sim.pure rfl

abbrev Helpers (A : Type) := A × Array A

def evalHelpers (m : Memory) (h : Helpers Term) : Helpers FrR :=
  (h.1.eval m, h.2.map (Term.eval m))

def helper (v : Values Term) (θ β : Term) (p : Chunk × Term) (h : Helpers Term) :
    Except Fault (Guarded (Helpers Term)) := do
  let ds ← denominators v θ β p.1
  let term := minus (.mul p.2 (product ds.toList)) (derivative ds.toList)
  return ⟨ds.toList, (.add h.1 p.2, h.2.push term)⟩

def nativeHelper (v : Values FrR) (θ β : FrR) (p : Chunk × FrR) (h : Helpers FrR) :
    Except Fault (ForInStep (Helpers FrR)) := do
  let ds ← nativeDenominators v θ β p.1
  let prod := ds.foldl (· * ·) 1
  let ps ← mapExceptArray (partialAt prod) ds
  let sum := ps.foldl (· + ·) 0
  return .yield (h.1 + p.2, h.2.push (p.2 * prod - sum))

theorem helper_correct (m : Memory) (v : Values Term) (θ β : Term)
    (p : Chunk × Term) (h : Helpers Term) :
    Checks (Guarded.run m fun h => ForInStep.yield (evalHelpers m h))
      (helper v θ β p h)
      (nativeHelper (evalValues m v) (θ.eval m) (β.eval m) (p.1, p.2.eval m)
        (evalHelpers m h)) := by
  unfold helper nativeHelper
  refine Checks.bind (denominators_correct m v θ β p.1) fun ds => ?_
  intro x hx
  cases hx
  let k := fun sum => Except.ok (ε := Fault) (ForInStep.yield
    ((evalHelpers m h).1 + p.2.eval m, (evalHelpers m h).2.push
      (p.2.eval m * (ds.map (Term.eval m)).foldl (· * ·) 1 - sum)))
  exact (partials_bind m ds k).trans (by
    simp only [Guarded.run, k, evalHelpers, Term.eval, minus_eval, product_fold, Array.map_push])

def helpers (v : Values Term) (θ β : Term) :
    List (Chunk × Term) → Helpers Term → Except Fault (Guarded (Helpers Term))
  | [], h => .ok ⟨[], h⟩
  | p :: ps, h => chain (helper v θ β p h) (helpers v θ β ps)

theorem helpers_correct (m : Memory) (v : Values Term) (θ β : Term)
    (ps : List (Chunk × Term)) (h : Helpers Term) :
    Checks (Guarded.run m (evalHelpers m)) (helpers v θ β ps h)
      (forIn (ps.map (Prod.map id (Term.eval m))) (evalHelpers m h)
        (nativeHelper (evalValues m v) (θ.eval m) (β.eval m))) := by
  induction ps generalizing h with
  | nil => exact Checks.unit rfl
  | cons p ps ih =>
    rw [helpers, List.map_cons, List.forIn_cons]
    exact Checks.chain (helper_correct m v θ β p h) ih

def lookupTerms (v : Values Term) (I : Inputs) (ev : Logup.Evals Term)
    (arg : LogupChunkedArgument FrR) : Except Fault (Guarded (Array Term)) := do
  let table ← compress v I.theta arg.tableExpressions
  let selectors ← mapExceptArray (Expression.evaluate (symbolicCallbacks v)) #[arg.selector]
  let sel ← Logup.swapRemove0 selectors
  let boundary := Term.mul (.add I.tri.l0 I.tri.lLast) ev.accumulatorEval
  let ps := List.zip arg.inputExpressionChunks.toList ev.helperEvals.toList
  chain (helpers v I.theta I.beta ps (.lit 0, #[])) fun h =>
    let diff := minus (minus ev.accumulatorNextEval ev.accumulatorEval) (.mul sel h.1)
    let shifted := Term.add (.mul diff (.add table I.beta)) ev.multiplicitiesEval
    let active := minus (.lit 1) (.add I.tri.lLast I.tri.lBlind)
    .ok ⟨[], #[boundary] ++ h.2 ++ #[Term.mul shifted active]⟩

theorem lookup_correct (m : Memory) (v : Values Term) (I : Inputs)
    (ev : Logup.Evals Term) (arg : LogupChunkedArgument FrR) :
    let q := evalValues m v
    let t := I.lagrange m
    Checks (Guarded.run m (Array.map (Term.eval m))) (lookupTerms v I ev arg)
      (Logup.expressions (evalLookup m ev) t.l0 t.lLast t.lBlind (I.theta.eval m)
        (I.beta.eval m) arg q.advice q.fixed q.inst q.challenges) := by
  dsimp only [lookupTerms, Logup.expressions]
  refine Checks.bind (compress_correct m v I.theta _) fun table => ?_
  refine Checks.bind (Sim.mapArray (expression_correct m v .lookup) _) fun selectors => ?_
  refine Checks.bind (atIndex_correct (Term.eval m) selectors 0 _ _) fun sel => ?_
  simp only [evalLookup, Array.toList_map, List.zip_map_right]
  have hh := helpers_correct m v I.theta I.beta
    (List.zip arg.inputExpressionChunks.toList ev.helperEvals.toList) (.lit 0, #[])
  rw [show evalHelpers m (.lit 0, #[]) = (0, #[]) by simp [evalHelpers, Term.eval]] at hh
  refine Checks.chain (f := evalHelpers m) ?_ fun h => ?_
  · convert hh using 2
    clear hh
    funext p h
    unfold nativeHelper partialAt
    congr 1
    funext ds
    congr 2
    funext x
    cases invert x <;> rfl
  refine Checks.unit ?_
  simp [evalHelpers, Term.eval, Inputs.lagrange]

#assert_axioms compress_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms denominators_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms helper_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms helpers_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms lookup_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

