import Midfall.Compiler.Direct

/-! The gate part of `partiallyEvaluateIdentities`, including constraint
order and the first simple selector of each gate. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2

variable {F : Type}

def target (g : Gate F) : Option Nat :=
  let simples := (g.queriedSelectors.toList.filter (fun s => s.isSimple)).map (fun s => s.index)
  match simples with | x :: _ => some x | [] => none

abbrev Identity (F : Type) := Option Nat × Expr F

def compileGates (cs : ConstraintSystem F) : List (Gate F) → Option (List (Identity F))
  | [] => some []
  | g :: gs => do
    let block ← g.polynomials.toList.mapM (lower cs)
    let rest ← compileGates cs gs
    return (block.map fun e => (target g, e)) ++ rest

def evalRows [Field F] (read : Slot → F) (code : List (Identity F)) :
    List (Option Nat × F) :=
  code.map (fun i => (i.1, i.2.eval read))

def gateStep (cb : Expression.Callbacks F (Except Fault F))
    (acc : Array (Option Nat × F)) (g : Gate F) :
    Except Fault (Array (Option Nat × F)) := do
  let es ← mapExceptArray (fun poly => Expression.evaluate cb poly) g.polynomials
  return acc ++ (es.map fun e => (target g, e))

private theorem mapM_parts {α β : Type} {f : α → Option β} {x : α} {xs : List α}
    {ys : List β} (h : (x :: xs).mapM f = some ys) :
    ∃ b bs, f x = some b ∧ xs.mapM f = some bs ∧ ys = b :: bs := by
  rw [List.mapM_cons] at h
  cases hx : f x with
  | none => rw [hx] at h; cases h
  | some b =>
    rw [hx] at h
    cases ht : xs.mapM f with
    | none => rw [ht] at h; cases h
    | some bs => rw [ht] at h; exact ⟨b, bs, rfl, rfl, (Option.some.inj h).symm⟩

theorem compilePolys_correct [Field F] (cs : ConstraintSystem F) (read : Slot → F)
    {es : Array (Expression F)} {block : List (Expr F)}
    (h : es.toList.mapM (lower cs) = some block) :
    mapExceptArray (Expression.evaluate (callbacks cs read)) es =
      .ok ((block.map (Expr.eval read)).toArray) := by
  have aux : ∀ (xs : List (Expression F)) (ys : List (Expr F)) (acc : Array F),
      xs.mapM (lower cs) = some ys →
      mapExceptArray.go (Expression.evaluate (callbacks cs read)) xs acc =
        .ok (acc ++ (ys.map (Expr.eval read)).toArray) := by
    intro xs
    induction xs with
    | nil => intro ys acc he; cases he; simp [mapExceptArray.go]
    | cons x xs ih =>
      intro ys acc he
      obtain ⟨y, ys, hx, ht, rfl⟩ := mapM_parts he
      rw [mapExceptArray.go, lower_correct cs read hx]
      simp only [Bind.bind, Except.bind, ih ys _ ht]
      congr 1
      apply Array.toList_inj.mp
      simp
  simpa [mapExceptArray] using aux es.toList block #[] h

/-- Applies at arbitrary prefix length. Every polynomial of every gate is
    included exactly once and in source order. -/
theorem compileGates_correct [Field F] (cs : ConstraintSystem F) (read : Slot → F)
    {gs : List (Gate F)} {program : List (Identity F)}
    (h : compileGates cs gs = some program) (acc : Array (Option Nat × F)) :
    gs.foldlM (gateStep (callbacks cs read)) acc =
      .ok (acc ++ (evalRows read program).toArray) := by
  induction gs generalizing acc program with
  | nil => cases h; simp [evalRows]; rfl
  | cons g gs ih =>
    rw [compileGates] at h
    cases hpolys : g.polynomials.toList.mapM (lower cs) with
    | none => rw [hpolys] at h; cases h
    | some block =>
      rw [hpolys] at h
      cases hgs : compileGates cs gs with
      | none => rw [hgs] at h; cases h
      | some rest =>
        rw [hgs] at h
        cases h
        have hstep : gateStep (callbacks cs read) acc g =
            .ok (acc ++ ((block.map (Expr.eval read)).toArray.map (fun e => (target g,e)))) := by
          unfold gateStep
          rw [compilePolys_correct cs read hpolys]
          rfl
        rw [List.foldlM_cons, hstep]
        simp only [Bind.bind, Except.bind, ih hgs]
        congr 1
        apply Array.toList_inj.mp
        simp [evalRows, Function.comp_def]

theorem gate_count (cs : ConstraintSystem F)
    {gs : List (Gate F)} {program : List (Identity F)}
    (h : compileGates cs gs = some program) :
    program.length = (gs.map fun g => g.polynomials.size).sum := by
  have lengths : ∀ (xs : List (Expression F)) (ys : List (Expr F)),
      xs.mapM (lower cs) = some ys → ys.length = xs.length := by
    intro xs
    induction xs with
    | nil => intro ys he; cases he; rfl
    | cons x xs ih =>
      intro ys he
      obtain ⟨_, t, _, ht, rfl⟩ := mapM_parts he
      simp [ih t ht]
  induction gs generalizing program with
  | nil => cases h; rfl
  | cons g gs ih =>
    rw [compileGates] at h
    cases hp : g.polynomials.toList.mapM (lower cs) with
    | none => rw [hp] at h; cases h
    | some b =>
      rw [hp] at h
      cases hs : compileGates cs gs with
      | none => rw [hs] at h; cases h
      | some t =>
        rw [hs] at h
        cases h
        simp [lengths _ _ hp, ih hs]

#assert_axioms compilePolys_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms compileGates_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms gate_count [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
