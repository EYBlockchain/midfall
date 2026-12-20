import Midfall.Compiler.Weights.Memory

/-! Unambiguous serialization of one proof's algebra reader result. The
length of every variable-size record is part of the checked shape.
The stream and the two families not present in calldata uniquely
determine all values read by the native identity evaluator. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


variable {A B : Type}

structure Shape where
  inst : Nat
  advice : Nat
  fixed : Nat
  sigma : Nat
  sets : List Nat
  lookups : List Nat
  trash : Nat
  deriving DecidableEq, Repr

def shape (a : Openings A) : Shape where
  inst := a.inst.length
  advice := a.advice.length
  fixed := a.fixed.length
  sigma := a.sigma.length
  sets := a.sets.map fun z => (setWords z).length
  lookups := a.lookups.map fun e => (lookupWords e).length
  trash := a.trash.length

def publicEntries (cs : ConstraintSystem FrR) (a : Openings A) : List A :=
  restrict (fun q => !committed q) cs.instanceQueries.toList a.inst

def selectors (cs : ConstraintSystem FrR) (a : Openings A) : List A :=
  restrict (fun q => !ordinary cs q) cs.fixedQueries.toList a.fixed

@[simp] theorem restrict_nil (keep : Query → Bool) (xs : List A) :
    restrict keep [] xs = [] := rfl

@[simp] theorem restrict_cons (keep : Query → Bool) (q : Query) (qs : List Query) (x : A) (xs : List A) :
    restrict keep (q :: qs) (x :: xs) =
      if keep q then x :: restrict keep qs xs else restrict keep qs xs := by
  cases hk : keep q <;> simp [restrict, hk]

theorem restrict_length (keep : Query → Bool) {qs : List Query} {xs : List A}
    (h : xs.length = qs.length) :
    (restrict keep qs xs).length = (qs.filter keep).length := by
  induction qs generalizing xs with
  | nil => simp
  | cons q qs ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      specialize ih (xs := xs) (by simpa using h)
      cases hk : keep q <;> simp [hk, ih]

theorem restrict_map (keep : Query → Bool) (qs : List Query) (xs : List A) (f : A → B) :
    restrict keep qs (xs.map f) = (restrict keep qs xs).map f := by
  induction qs generalizing xs with
  | nil => simp
  | cons q qs ih =>
    cases xs with
    | nil => simp [restrict]
    | cons x xs => cases hk : keep q <;> simp [hk, ih]

theorem restrict_joint (keep : Query → Bool) {qs : List Query} {xs ys : List A}
    (hx : xs.length = qs.length) (hy : ys.length = qs.length)
    (hi : restrict keep qs xs = restrict keep qs ys)
    (ho : restrict (fun q => !keep q) qs xs = restrict (fun q => !keep q) qs ys) : xs = ys := by
  induction qs generalizing xs ys with
  | nil => simp at hx hy; rw [hx, hy]
  | cons q qs ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        cases hk : keep q <;> simp [hk] at hi ho
        · exact congrArg₂ List.cons ho.1 (ih hx hy hi ho.2)
        · exact congrArg₂ List.cons hi.1 (ih hx hy hi.2 ho)

private theorem flat_inj (f : A → List B) (hinj : Function.Injective f)
    {xs ys : List A} (h : xs.flatMap f = ys.flatMap f)
    (hl : xs.map (fun x => (f x).length) = ys.map (fun y => (f y).length)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hl
      rw [List.flatMap_cons, List.flatMap_cons] at h
      obtain ⟨hxy, htail⟩ := List.append_inj h hl.1
      exact congrArg₂ List.cons (hinj hxy) (ih htail hl.2)

private theorem setWords_inj : Function.Injective (@setWords A) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  cases c <;> cases f <;> simp_all [setWords]

private theorem lookupWords_inj : Function.Injective (@lookupWords A) := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he
  simp only [lookupWords, List.cons.injEq] at he
  have hlen := congrArg List.length he.2
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_right_cancel_iff] at hlen
  obtain ⟨hbf,hrest⟩ := List.append_inj he.2 hlen
  simp only [List.cons.injEq] at hrest
  rw [he.1, Array.toList_inj.mp hbf, hrest.1, hrest.2.1]

private theorem trash_inj : Function.Injective (@Trash.Eval.trashEval A) := by
  rintro ⟨a⟩ ⟨b⟩ h
  cases h
  rfl

theorem stream_inj (cs : ConstraintSystem FrR) {a b : Openings A}
    (hi : a.inst.length = cs.instanceQueries.size)
    (hf : a.fixed.length = cs.fixedQueries.size)
    (hshape : shape a = shape b)
    (hs : stream cs a = stream cs b)
    (hp : publicEntries cs a = publicEntries cs b)
    (hc : selectors cs a = selectors cs b) :
    a = b := by
  have hii := congrArg Shape.inst hshape
  have hff := congrArg Shape.fixed hshape
  have haa := congrArg Shape.advice hshape
  have hss := congrArg Shape.sigma hshape
  have hpp := congrArg Shape.sets hshape
  have hll := congrArg Shape.lookups hshape
  dsimp only [shape] at hii hff haa hss hpp hll
  rw [← Array.length_toList] at hi hf
  have hb := hii.symm.trans hi
  have hbf := hff.symm.trans hf
  unfold stream at hs
  simp only [List.append_assoc] at hs
  obtain ⟨he, h1⟩ := List.append_inj hs ((restrict_length _ hi).trans (restrict_length _ hb).symm)
  obtain ⟨ha, h2⟩ := List.append_inj h1 haa
  obtain ⟨hfix, h3⟩ := List.append_inj h2 ((restrict_length _ hf).trans (restrict_length _ hbf).symm)
  obtain ⟨hsig, h4⟩ := List.append_inj h3 hss
  obtain ⟨hpe, h5⟩ := List.append_inj h4 (by rw [List.length_flatMap, List.length_flatMap, hpp])
  obtain ⟨hle, hte⟩ := List.append_inj h5 (by rw [List.length_flatMap, List.length_flatMap, hll])
  have he' := restrict_joint _ hi hb he hp
  have hfix' := restrict_joint _ hf hbf hfix hc
  have hpe' := flat_inj _ setWords_inj hpe hpp
  have hle' := flat_inj _ lookupWords_inj hle hll
  have hte' := List.map_injective_iff.mpr trash_inj hte
  cases a
  cases b
  simp only [Openings.mk.injEq]
  exact ⟨he', ha, hfix', hsig, hpe', hle', hte'⟩

#assert_axioms stream_inj [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

