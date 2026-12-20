import Midfall.Compiler.VmExecution.Run
import Midfall.Compiler.DirectFamilies.Bindings

/-!
Reference arithmetic for the whole numerator. Derive a symbolic expression
for each source gate and each of the three native families in their native
order. Horner evaluation spans every row, including rows belonging to a
different selector. The target is the actual reverse grouped verifier fold.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.CheckedGenerator.Direct.Structured (Inputs Bindings Output)
open Midfall.CheckedGenerator.Fold (Bucket Row bucket weighted linearizationFold)
open Midfall.Generator.PlanNew (pn)

/-- Read source slots at absolute addresses selected by the checked layout,
    independently of the QVM's packet encodings. -/
def gate (I : Inputs) : Direct.Expr FrR → Term
  | .constant x => .lit x
  | .simpleSelector _ => .lit 1
  | .slot s => I.read s
  | .negated x => .neg (gate I x)
  | .sum x y => plus (gate I x) (gate I y)
  | .product x y => times (gate I x) (gate I y)

@[simp] theorem gate_eval (I : Inputs) (m : Memory) (e : Direct.Expr FrR) :
    (gate I e).eval m = e.eval (I.readAt m) := by
  induction e <;> simp [gate, Term.eval, Direct.Expr.eval, Inputs.readAt, *]

abbrev Stream := List (Row Term)

def nativeRows (I : Inputs) (gs : Rows) (O : Output) : Stream :=
  (gs.map fun g => (g.1, gate I g.2)) ++ O.terms.toList.map (fun t => (none,t))

def specialize (m : Memory) (xs : Stream) : List (Row FrR) :=
  xs.map fun e => (e.1, e.2.eval m)

@[simp] theorem specialize_rows (I : Inputs) (gs : Rows) (O : Output) (m : Memory) :
    specialize m (nativeRows I gs O) =
      ((Direct.evalRows (I.readAt m) gs).toArray ++ O.extra m).toList := by
  simp [specialize, nativeRows, Direct.evalRows, Output.extra, Direct.Structured.toRows,
    Function.comp_def]

variable {G : Type} {vk : VerifyingKey FrR G} {gs : Rows} {I : Inputs} {O : Output}

theorem native_result (hg : Direct.compileGates vk.cs vk.cs.gates.toList = some gs)
    (hc : Direct.Structured.compile vk I = .ok O) (m : Memory)
    (ht : lagrangeTriple vk (I.x.eval m) (I.xn.eval m) = .ok (I.lagrange m)) :
    Direct.native vk (I.args m) (I.values vk.cs m) =
      if O.good m then .ok (specialize m (nativeRows I gs O)).toArray
      else .error Direct.Structured.inverseFault := by
  rw [Direct.Structured.native_correct hc hg m ht, specialize_rows, Array.toArray_toList]

def advance (b : Bucket) (y a : Term) (e : Row Term) : Term :=
  plus (times a y) (if e.1 = b then e.2 else .lit 0)

def horner (b : Bucket) (y : Term) (xs : Stream) : Term :=
  xs.foldl (advance b y) (.lit 0)

theorem advance_eval (m : Memory) (b : Bucket) (y a : Term) (e : Row Term) :
    (advance b y a e).eval m =
      a.eval m * y.eval m + Fold.term b (e.1, e.2.eval m) := by
  by_cases hb : e.1 = b <;> simp [advance, Fold.term, hb, Term.eval]

theorem horner_aux (m : Memory) (b : Bucket) (y : Term) (xs : Stream) (a : Term) :
    (xs.foldl (advance b y) a).eval m =
      a.eval m * (y.eval m)^xs.length + weighted b (y.eval m) (specialize m xs) := by
  induction xs generalizing a with
  | nil => simp [specialize, weighted]
  | cons e xs ih =>
    rw [List.foldl_cons, ih, advance_eval]
    simp only [specialize, List.map_cons, weighted, List.length_map, List.length_cons, pow_succ]
    ring

theorem horner_eval (m : Memory) (b : Bucket) (y : Term) (xs : Stream) :
    (horner b y xs).eval m =
      bucket b (linearizationFold (y.eval m) (specialize m xs)).1 := by
  rw [horner, horner_aux, (Fold.reference _ _ _).1]
  simp [Term.eval]

theorem missing_bucket (m : Memory) {k : Nat} {xs : Stream}
    (absent : ∀ e ∈ xs, e.1 ≠ some k) (y : FrR) :
    bucket (some k) (linearizationFold y (specialize m xs)).1 = 0 := by
  rw [(Fold.reference _ _ _).1]
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨he,hs⟩ := List.forall_mem_cons.mp absent
    simp only [specialize, List.map_cons, weighted, Fold.term, ite_eq_right he,
      mul_zero, zero_add]
    exact ih hs

#assert_axioms gate_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_result [propext, Classical.choice, Quot.sound] native []
#assert_axioms horner_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms missing_bucket [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
