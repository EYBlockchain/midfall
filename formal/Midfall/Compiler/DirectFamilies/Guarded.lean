import Midfall.Compiler.DirectFamilies.Inverse

/-! Guard accumulation follows the same order as the native verifier.
Composition concatenates obligations and propagates the first failed
inverse before any subsequent code can run. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

structure Guarded (A : Type) where
  guards : List Term
  value : A

variable {A B C D : Type}

def Guarded.run (m : Memory) (f : A → B) (x : Guarded A) : Except Fault B :=
  if nonzero m x.guards then .ok (f x.value) else .error inverseFault

def chain (s : Except Fault (Guarded A)) (k : A → Except Fault (Guarded C)) :
    Except Fault (Guarded C) := do
  let x ← s
  let y ← k x.value
  return ⟨x.guards ++ y.guards, y.value⟩

theorem Checks.chain {m : Memory} {f : A → B} {g : C → D}
    {s : Except Fault (Guarded A)} {r : Except Fault B}
    {u : A → Except Fault (Guarded C)} {v : B → Except Fault D}
    (h : Checks (Guarded.run m f) s r)
    (k : ∀ a, Checks (Guarded.run m g) (u a) (v (f a))) :
    Checks (Guarded.run m g) (Structured.chain s u) (r >>= v) := by
  intro z hz
  unfold Structured.chain at hz
  cases hs : s with
  | error => rw [hs] at hz; cases hz
  | ok x =>
    rw [hs] at hz
    simp only [Bind.bind, Except.bind] at hz
    cases hu : u x.value with
    | error => rw [hu] at hz; cases hz
    | ok y =>
      rw [hu] at hz
      cases hz
      rw [h x hs]
      by_cases hx : nonzero m x.guards
      · simp only [Guarded.run, hx, nonzero_append, true_and, ite_true, Bind.bind, Except.bind]
        exact k x.value y hu
      · simp [Guarded.run, hx, Bind.bind, Except.bind]

theorem Checks.unit {m : Memory} {f : A → B} {a : A} {b : B} (h : b = f a) :
    Checks (Guarded.run m f) (.ok ⟨[], a⟩) (.ok b) := by
  intro z hz
  cases hz
  simp [Guarded.run, h]

theorem partials_bind (m : Memory) (xs : Array Term) (k : FrR → Except Fault B) :
    let fs := xs.map (Term.eval m)
    let p := fs.foldl (· * ·) 1
    (mapExceptArray (partialAt p) fs >>= fun parts => k (parts.foldl (· + ·) 0)) =
      if nonzero m xs.toList then k ((derivative xs.toList).eval m) else .error inverseFault := by
  have h := congrArg (fun u => u >>= k) (partials_eval m xs)
  simp only [bind_assoc, pure_bind] at h
  dsimp only
  rw [h]
  split <;> rfl

#assert_axioms Checks.chain [propext, Classical.choice, Quot.sound] native []
#assert_axioms partials_bind [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

