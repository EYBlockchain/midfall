import Midfall.Compiler.NativeGates

/-! Compositional laws for the verifier's fallible evaluation. Success
evidence is inverted locally, preserving the actual continuations. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Runs

variable {ε A B S : Type}

theorem bind {x : Except ε A} {f : A → Except ε B} {z : B} :
    (x >>= f) = Except.ok z ↔ ∃ a, x = .ok a ∧ f a = .ok z := by
  cases x <;> simp [Bind.bind, Except.bind]

theorem fail {x : Except ε A} {f : A → Except ε B} {e : ε} :
    (x >>= f) = Except.error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x <;> simp [Bind.bind, Except.bind]

theorem length_mapM {f : A → Except ε B} {xs : List A} {ys : List B}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_, _, hrest⟩ := bind.mp h
    obtain ⟨bs, hbs, hlast⟩ := bind.mp hrest
    cases hlast
    simp only [List.length_cons, ih hbs]

theorem forIn_count {step : A → S → Except ε (ForInStep S)}
    {count : S → Nat}
    (inc : ∀ a s r, step a s = .ok r → ∃ t, r = .yield t ∧ count t = count s + 1)
    {xs : List A} {s t : S} (ok : forIn xs s step = .ok t) :
    count t = count s + xs.length := by
  induction xs generalizing s with
  | nil => rw [List.forIn_nil] at ok; cases ok; rfl
  | cons a xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨r, hr, hnext⟩ := bind.mp ok
    obtain ⟨s', rfl, hcount⟩ := inc a s r hr
    have tail := ih (s := s') hnext
    rw [List.length_cons]
    omega

/-- Folding a fallible array-valued operation appends exactly the expected
    projection. The step may be data dependent and may fail. -/
theorem fold_projection {C : Type} {step : Array B → A → Except ε (Array B)}
    (proj : B → C) (view : A → List C)
    (inc : ∀ a s t, step s a = .ok t →
      t.toList.map proj = s.toList.map proj ++ view a)
    {xs : List A} {s t : Array B} (ok : xs.foldlM step s = .ok t) :
    t.toList.map proj = s.toList.map proj ++ xs.flatMap view := by
  induction xs generalizing s with
  | nil => cases ok; simp
  | cons a xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨u, hu, ht⟩ := bind.mp ok
    rw [ih ht, inc a _ _ hu, List.flatMap_cons, List.append_assoc]

#assert_axioms bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms fail [propext, Classical.choice, Quot.sound] native []
#assert_axioms forIn_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms fold_projection [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Runs
