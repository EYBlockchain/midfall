import Midfall.Compiler.DirectFamilies.Terms

/-! Compositional transport through the reference evaluator's actual
`Except Fault` loops. A static failure discards the artifact. A successful
check fixes its runtime result, which can itself be a specified panic. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

variable {A B C D X : Type}

def Checks (decode : A → Except Fault B) (sym : Except Fault A) (run : Except Fault B) : Prop :=
  ∀ a, sym = .ok a → run = decode a

abbrev Sim (decode : A → B) := Checks fun a => .ok (decode a)

theorem Checks.reject (decode : A → Except Fault B) (e : Fault) (run : Except Fault B) :
    Checks decode (.error e) run := by
  intro a h
  cases h

theorem Sim.pure {f : A → B} {x : A} {y : B} (h : y = f x) : Sim f (.ok x) (.ok y) := by
  rintro a h'
  cases h'
  rw [h]

theorem Checks.bind {f : A → B} {g : C → Except Fault D}
    {sym : Except Fault A} {run : Except Fault B}
    {u : A → Except Fault C} {v : B → Except Fault D}
    (h : Sim f sym run) (k : ∀ a, Checks g (u a) (v (f a))) :
    Checks g (sym >>= u) (run >>= v) := by
  intro c hc
  cases hs : sym with
  | error => rw [hs] at hc; cases hc
  | ok a =>
    rw [hs] at hc
    rw [h a hs]
    exact k a c hc

theorem Sim.bind {f : A → B} {g : C → D}
    {sym : Except Fault A} {run : Except Fault B}
    {u : A → Except Fault C} {v : B → Except Fault D}
    (h : Sim f sym run) (k : ∀ a, Sim g (u a) (v (f a))) :
    Sim g (sym >>= u) (run >>= v) := Checks.bind h k

theorem Sim.mapM {f : A → B} {u : X → Except Fault A} {v : X → Except Fault B}
    (h : ∀ x, Sim f (u x) (v x)) (xs : List X) :
    Sim (List.map f) (xs.mapM u) (xs.mapM v) := by
  induction xs with
  | nil => exact Sim.pure rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact Sim.bind (h x) fun _ => Sim.bind ih fun _ => Sim.pure rfl

theorem Sim.mapArray {f : A → B} {u : X → Except Fault A} {v : X → Except Fault B}
    (h : ∀ x, Sim f (u x) (v x)) (xs : Array X) :
    Sim (Array.map f) (mapExceptArray u xs) (mapExceptArray v xs) := by
  have aux (ys : List X) (init : Array A) :
      Sim (Array.map f) (mapExceptArray.go u ys init)
        (mapExceptArray.go v ys (init.map f)) := by
    induction ys generalizing init with
    | nil => exact Sim.pure rfl
    | cons x ys ih =>
      rw [mapExceptArray.go, mapExceptArray.go]
      refine Sim.bind (h x) fun a => ?_
      simpa only [Array.map_push] using ih (init.push a)
  simpa [mapExceptArray] using aux xs.toList #[]

def stepMap (f : A → B) : ForInStep A → ForInStep B
  | .yield a => .yield (f a)
  | .done a => .done (f a)

theorem Sim.loop {f : A → B}
    {u : X → A → Except Fault (ForInStep A)} {v : X → B → Except Fault (ForInStep B)}
    (h : ∀ x a, Sim (stepMap f) (u x a) (v x (f a))) (xs : List X) (a : A) :
    Sim f (forIn xs a u) (forIn xs (f a) v) := by
  induction xs generalizing a with
  | nil => exact Sim.pure rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine Sim.bind (h x a) fun s => ?_
    cases s with
    | yield b => exact ih b
    | done b => exact Sim.pure rfl

theorem Sim.fold {f : A → B} {u : A → X → Except Fault A} {v : B → X → Except Fault B}
    (h : ∀ a x, Sim f (u a x) (v (f a) x)) (xs : List X) (a : A) :
    Sim f (xs.foldlM u a) (xs.foldlM v (f a)) := by
  induction xs generalizing a with
  | nil => exact Sim.pure rfl
  | cons x xs ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    exact Sim.bind (h a x) ih

theorem array_fold {f : A → B} {g : C → D}
    {u : A → C → A} {v : B → D → B}
    (h : ∀ a c, v (f a) (g c) = f (u a c)) (xs : Array C) (a : A) :
    (xs.map g).foldl v (f a) = f (xs.foldl u a) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
  induction xs.toList generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, h, ih]

theorem atIndex_correct (f : A → B) (xs : Array A) (i : Nat) (str str' : String) :
    Sim f (Permutation.atIndex xs i str) (Permutation.atIndex (xs.map f) i str') := by
  simp only [Permutation.atIndex, Array.getElem?_map]
  cases xs[i]? with
  | none => exact Checks.reject _ _ _
  | some _ => exact Sim.pure rfl



end Midfall.CheckedGenerator.Direct.Structured

