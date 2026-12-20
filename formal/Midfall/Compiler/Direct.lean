import Midfall.Halo2.Exec.Verifier
import Midfall.Tools.Done

/-!
Port of the non-recognizing branch of Direct's `Recognizer.lower`. The
generator resolves columns and signed rotations, whereas the Lean verifier
reads an array using the query's embedded optional index. Compilation checks
their agreement. The proof below invokes the actual verifier callbacks.
-/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2

inductive Slot where
  | advice (column : Nat) (rotation : Int)
  | fixed (column : Nat) (rotation : Int)
  | instanceCol (column : Nat) (rotation : Int)
  | challenge (index : Nat)
  deriving DecidableEq, Repr

def rotationSuffix (r : Int) : String :=
  if r = 0 then ""
  else (if r > 0 then "_NEXT" else "_PREV") ++
    (if r.natAbs = 1 then "" else toString r.natAbs)

def Slot.name : Slot → String
  | .advice c r => "EV_A" ++ toString c ++ rotationSuffix r
  | .fixed c r => "EV_F" ++ toString c ++ rotationSuffix r
  | .instanceCol c r => "EV_I" ++ toString c ++ rotationSuffix r
  | .challenge n => "EV_CHALLENGE_" ++ toString n

inductive Expr (F : Type) where
  | constant (x : F)
  | simpleSelector (col : Nat)
  | slot (s : Slot)
  | negated (arg : Expr F)
  | sum (left right : Expr F)
  | product (left right : Expr F)
  deriving DecidableEq, Repr

variable {F : Type}

def Expr.eval [Field F] (read : Slot → F) : Expr F → F
  | .constant x => x
  | .simpleSelector _ => 1
  | .slot s => read s
  | .negated e => -e.eval read
  | .sum a b => a.eval read + b.eval read
  | .product a b => a.eval read * b.eval read

def resolve (arr : Array (Column × Rotation)) (idx : Option Nat)
    (column : Nat) (rotation : Int) : Bool :=
  decide ((idx.bind fun i => arr[i]?.map fun q => (q.1.index, q.2.int)) =
    some (column, rotation))

private def binary {A : Type} (op : A → A → A) (a b : Option A) : Option A :=
  a.bind fun x => b.map (op x)

def lower (cs : ConstraintSystem F) : Expression F → Option (Expr F)
  | .constant x => some (.constant x)
  | .selector _ => none
  | .fixed q =>
      if resolve cs.fixedQueries q.index q.columnIndex q.rotation.int then
        if cs.hasSimpleSelectorCol q.columnIndex then some (.simpleSelector q.columnIndex)
        else some (.slot (.fixed q.columnIndex q.rotation.int))
      else none
  | .advice q =>
      if resolve cs.adviceQueries q.index q.columnIndex q.rotation.int then
        some (.slot (.advice q.columnIndex q.rotation.int))
      else none
  | .instance q =>
      if resolve cs.instanceQueries q.index q.columnIndex q.rotation.int then
        some (.slot (.instanceCol q.columnIndex q.rotation.int))
      else none
  | .challenge c =>
      if c.index < cs.numChallenges then some (.slot (.challenge c.index)) else none
  | .negated e => (lower cs e).map .negated
  | .sum a b => binary .sum (lower cs a) (lower cs b)
  | .product a b => binary .product (lower cs a) (lower cs b)
  | .scaled e x => (lower cs e).map fun z => .product z (.constant x)

def inputs (arr : Array (Column × Rotation)) (read : Nat → Int → F) : Array F :=
  arr.map fun q => read q.1.index q.2.int

/-- Canonical query arrays for *any* assignment of field values to slots.
    Repeated occurrences are consistent by construction. `readFixedEvals`
    inserts a one at each simple selector. -/
def callbacks [Field F] (cs : ConstraintSystem F) (read : Slot → F) :
    Expression.Callbacks F (Except Fault F) :=
  Expression.verifierCallbacks
    (inputs cs.adviceQueries fun c r => read (.advice c r))
    (inputs cs.fixedQueries fun c r =>
       if cs.hasSimpleSelectorCol c then 1 else read (.fixed c r))
    (inputs cs.instanceQueries fun c r => read (.instanceCol c r))
    (Array.ofFn fun i : Fin cs.numChallenges => read (.challenge i.val))

private theorem resolve_read (arr : Array (Column × Rotation)) (i : Option Nat)
    (c : Nat) (r : Int) (f : Nat → Int → F) (site : String)
    (ok : resolve arr i c r = true) :
    queryEvalsAt (inputs arr f) i site = .ok (f c r) := by
  simp only [resolve, decide_eq_true_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ok
  obtain ⟨j, rfl, q, hq, heq⟩ := ok
  cases heq
  simp [queryEvalsAt, inputs, hq]

private theorem binary_some {A : Type} {op : A → A → A} {a b : Option A} {z : A}
    (h : binary op a b = some z) : ∃ x y, a = some x ∧ b = some y ∧ op x y = z := by
  obtain ⟨x, hx, hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨x, y, hx, hy, rfl⟩

theorem lower_correct [Field F] (cs : ConstraintSystem F) (read : Slot → F)
    {source : Expression F} {target : Expr F} (ok : lower cs source = some target) :
    Expression.evaluate (callbacks cs read) source = .ok (target.eval read) := by
  induction source generalizing target with
  | constant x => cases ok; rfl
  | selector s => cases ok
  | fixed q =>
    rw [lower] at ok
    split at ok
    · next h =>
      change queryEvalsAt _ q.index _ = _
      rw [resolve_read _ _ _ _ _ _ h]
      split at ok
      · next hs => cases ok; simp [hs, Expr.eval]
      · next hs => cases ok; simp [hs, Expr.eval]
    · cases ok
  | advice q =>
    rw [lower] at ok
    split at ok
    · next h =>
      cases ok
      exact resolve_read _ _ _ _ (fun c r => read (.advice c r)) _ h
    · cases ok
  | «instance» q =>
    rw [lower] at ok
    split at ok
    · next h =>
      cases ok
      exact resolve_read _ _ _ _ (fun c r => read (.instanceCol c r)) _ h
    · cases ok
  | challenge c =>
    rw [lower] at ok
    split at ok
    · next h =>
      cases ok
      simp [Expression.evaluate, callbacks, Expression.verifierCallbacks, h, Expr.eval]
    · cases ok
  | negated e ih =>
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp (show (lower cs e).map Expr.negated = _ from ok)
    rw [Expression.evaluate, ih ht]
    rfl
  | sum a b iha ihb =>
    rw [lower] at ok
    obtain ⟨x, y, hx, hy, rfl⟩ := binary_some ok
    rw [Expression.evaluate, iha hx, ihb hy]
    rfl
  | product a b iha ihb =>
    rw [lower] at ok
    obtain ⟨x, y, hx, hy, rfl⟩ := binary_some ok
    rw [Expression.evaluate, iha hx, ihb hy]
    rfl
  | scaled e k ih =>
    rw [lower] at ok
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [Expression.evaluate, ih ht]
    rfl

#assert_axioms lower_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
