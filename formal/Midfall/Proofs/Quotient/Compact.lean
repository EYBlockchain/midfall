import Midfall.Proofs.Quotient.Machine

/-!
# Midfall.Proofs.Quotient.Compact: runs of added products

## Purpose
The pass that replaces a run of neighbouring additions by one counted instruction
(`Midfall/Gen/Plan/Quotient/Compact.lean`) does not change what the program does. Layer: algebra
(SPEC §3), for the compiler (§7.4).

## Main definitions
* `Refines`: a piece of code can stand for another one.

## Main statements
* `runs_flatten`, `runs_pieces`: the pieces together are the code; a piece with more than one
  instruction has only additions.
* `compact_ok`: when no instruction of the result is refused, none of the original code is except
  single added products, and every run of the original code is one of the result.

## Proof strategy
An addition changes the top only, by something that does not depend on the top, so a run of them
adds the sum. Of the three counted instructions two are refused; there is one case left.

## Assumptions
None.

## Not covered
`runConstMem` and `affineSum`: the compiler refuses them.

## References
SPEC §7.4; `docs/quotient-compiler-inventory.md` §10.2.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open Midfall.Ir.Qvm Midfall.Gen.Quotient

/-- The pieces together are the code. -/
theorem runs_flatten (code : List CInstr) : (runs code).flatten = code := by
  induction code with
  | nil => rfl
  | cons i is ih =>
    unfold runs
    split
    · next hr => rw [hr] at ih; split <;> simp [← ih]
    · simp [ih]

/-- A piece with more than one instruction has only additions. -/
theorem runs_pieces (code : List CInstr) :
    ∀ g ∈ runs code, g.length ≤ 1 ∨ ∀ i ∈ g, inRun i = true := by
  induction code with
  | nil => simp [runs]
  | cons i is ih =>
    unfold runs
    split
    · next j g gs hi hr =>
      rw [hr] at ih
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 ih
      split
      · next hj =>
        refine List.forall_mem_cons.2 ⟨.inr (List.forall_mem_cons.2 ⟨hi, ?_⟩), h2⟩
        rcases h1 with h1 | h1
        · cases g with
          | nil => simpa using hj
          | cons _ _ => simp at h1
        · exact h1
      · exact List.forall_mem_cons.2 ⟨.inl (by simp), ih⟩
    · exact List.forall_mem_cons.2 ⟨.inl (by simp), ih⟩

section
variable {p : ℕ} (M : Machine p) (O : Operands)

/-- **The code `d` can stand for `c`**: if nothing of `d` is refused, `c` has a meaning; every run
    of `c` is a run of `d`; and the operands of `d` are in range when those of `c` are. -/
structure Refines (c d : List CInstr) : Prop where
  /-- The original code has a meaning. -/
  meant : ∀ i ∈ c, i.meant = true
  /-- It does the same. -/
  run : ∀ s s', M.run s c = some s' → M.run s d = some s'
  /-- The operands are in range. -/
  ok : (∀ i ∈ c, i.Ok O) → ∀ i ∈ d, i.Ok O

/-- **A run of scaled products of two words** adds their sum. -/
theorem run_prods (ps : List (Nat × Nat × Nat)) (b : Fr p) (l : List (Fr p)) (A : Accs p) :
    M.run ⟨b :: l, A⟩ (ps.map fun t => .addProdConst t.1 t.2.1 t.2.2) =
      some ⟨(b + (ps.map fun t => prodV M.mem (t.1, t.2.1) * M.const t.2.2).sum) :: l, A⟩ := by
  induction ps generalizing b with
  | nil => simp [Machine.run]
  | cons t ps ih =>
    rw [List.map_cons, run_cons, Machine.step]
    simp only [CInstr.effect, Option.bind_some, ih, List.map_cons, List.sum_cons, Machine.value,
      add_assoc]

variable {M O}

/-- A piece of additions without scaled words has only scaled products. -/
theorem eq_prods : ∀ {g : List CInstr}, (∀ i ∈ g, inRun i = true) → g.filterMap asLin = [] →
    g = (g.filterMap asProd).map fun t => .addProdConst t.1 t.2.1 t.2.2 := by
  intro g
  induction g with
  | nil => intros; rfl
  | cons i g ih =>
    intro h hl
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    rw [List.filterMap_cons] at hl
    cases hi : asProd i with
    | none => cases hj : asLin i <;> simp_all [inRun]
    | some t =>
      have hi' : i = .addProdConst t.1 t.2.1 t.2.2 := by
        unfold asProd at hi; split at hi <;> cases hi; rfl
      have hg : g.filterMap asLin = [] := by
        split at hl
        · exact hl
        · cases hl
      rw [List.filterMap_cons, hi, List.map_cons, ← hi']
      exact congrArg _ (ih h2 hg)

/-- **One piece.** -/
theorem compactRun_ok {g d : List CInstr} (hg : g.length ≤ 1 ∨ ∀ i ∈ g, inRun i = true)
    (h : compactRun g = .ok d) (hd : ∀ i ∈ d, refusal i = none) : Refines M O g d := by
  unfold compactRun at h
  dsimp only at h
  split at h
  · cases h
    exact ⟨fun i hi => by rw [CInstr.meant, hd i hi]; rfl, fun _ _ h => h, fun h => h⟩
  next h4 =>
  split at h <;> [cases h; skip]
  next hlen =>
  split at h <;> [(cases h; cases hd _ (List.mem_singleton_self _)); skip]
  split at h <;> cases h
  · next hps hls =>
    have hg : ∀ i ∈ g, inRun i = true := hg.resolve_left fun h => by
      have := List.length_filterMap_le asLin g
      have h2 := List.length_filterMap_le asProd g
      rw [List.isEmpty_iff.1 hls] at h4
      simp only [List.length_nil] at h4
      omega
    have e := eq_prods hg (List.isEmpty_iff.1 hls)
    generalize g.filterMap asProd = ps at *
    subst e
    refine ⟨fun i hi => ?_, fun ⟨l, A⟩ s' h => ?_, fun h => ?_⟩
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hi
      rfl
    · cases l with
      | nil =>
        cases ps with
        | nil => simp at hps
        | cons t ps => simp [run_cons, Machine.step, CInstr.effect] at h
      | cons b l => rw [run_prods] at h; rw [← h]; rfl
    · simp only [List.mem_singleton, forall_eq]
      refine ⟨by omega, fun t ht => ?_⟩
      exact h _ (List.mem_map_of_mem (f := fun t => CInstr.addProdConst t.1 t.2.1 t.2.2) ht)
  · cases hd _ (List.mem_singleton_self _)

/-- **The pass keeps the meaning.**

    In words: when `compact` turns `c` into `d` and nothing of `d` is refused, then the run of `d`
    is the run of `c`, wherever that is defined, and its operands are in range when those of `c`
    are.

    What it does not say: anything about programs with a refused instruction.

    Used by `compile_run` (`Program.lean`). -/
theorem compact_ok {c d : List CInstr} (h : compact c = .ok d) (hd : ∀ i ∈ d, refusal i = none) :
    Refines M O c d := by
  have hp := runs_pieces c
  rw [← runs_flatten c]
  obtain ⟨ds, hm, h⟩ := bind_ok h
  cases h
  generalize runs c = gs at *
  clear h
  induction gs generalizing ds with
  | nil => cases hm; exact ⟨by simp, fun _ _ h => h, fun h => h⟩
  | cons g gs ih =>
    rw [List.mapM_cons] at hm
    obtain ⟨g', h1, hm⟩ := bind_ok hm
    obtain ⟨gs', h2, hm⟩ := bind_ok hm
    cases hm
    simp only [List.flatten_cons, List.mem_append, or_imp, forall_and, List.forall_mem_cons] at *
    have r1 := compactRun_ok (M := M) (O := O) hp.1 h1 hd.1
    have r2 := ih gs' hd.2 hp.2 h2
    refine ⟨?_, fun s s' h => ?_, fun h => ?_⟩
    · exact fun i hi => (List.mem_append.1 hi).elim (r1.meant i) (r2.meant i)
    · rw [run_append] at h ⊢
      obtain ⟨s1, h1, h⟩ := Option.bind_eq_some_iff.1 h
      rw [r1.run _ _ h1]
      exact r2.run _ _ h
    · exact fun i hi => (List.mem_append.1 hi).elim
        (r1.ok (fun i hi => h i (List.mem_append_left _ hi)) i)
        (r2.ok (fun i hi => h i (List.mem_append_right _ hi)) i)

end

end Midfall.Proofs.Quotient
