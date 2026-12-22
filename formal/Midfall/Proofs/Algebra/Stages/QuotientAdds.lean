import Midfall.Ir.Blocks.Quotient.Emit
import Midfall.Proofs.Algebra.Stages.Refine

/-!
# Midfall.Proofs.Algebra.Stages.QuotientAdds: code that adds identities, for any way to keep the sum

## Purpose
The code of the quotient is a sequence of pieces, and each piece adds the values of some identities
to a sum. The contract keeps this sum in two ways: the interpreter's block has one accumulator and
buckets, and multiplies by `y` before each addition; the direct quotient has a table of the powers
of `y`. This file has the form of the statement about a piece, and the rules that make a statement
about the whole from those about the pieces, for any way to keep the sum. Layer: algebra
(SPEC §10).

The way to keep the sum enters through two parameters:
* `step x t`: the sum `x` after one more identity `t`;
* `rep n x σ`: in the store `σ`, after `n` identities, the sum is `x`. The number matters only where
  it is part of the way the sum is kept (`SumAt`, `QuotientSum.lean`).

## Main definitions
* `Adds`: **a part of a body adds the identities `ts`**, from number `n` on; it may declare
  variables.
* `AddsPiece`: **so does a piece that keeps the variables.**
* `Numbered`: the parts of a list have consecutive numbers.

## Main statements
* `Adds.append`, `Adds.mono`, `Adds.flatMap`, `Adds.block`: composition.
* `Adds.loop`: **a counting loop whose iterations add one identity each.**

## Proof strategy
The composition rules follow from the definitions: a part ends normally, so the next one starts from
the variables and the store that it leaves; the inputs are in slots that no part writes. The loop is
`forIter_inv` with the sum so far.

## Assumptions
None.

## Not covered
Which ways to keep the sum there are: `QuotientSum.lean` (the families, in both ways) and
`QuotientRel.lean` (the accumulators of the interpreter's block).

## References
`Midfall/Ir/Blocks/Quotient/*.lean`; PLAN §3, decision 107; ADR 0009.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256 ExecEnv)
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Algebra

section Defs
variable {X T : Type} (step : X → T → X) (rep : Nat → X → Store → Prop)

/-- **A part of a body adds the identities `ts`**, the first of which has the number `n`.

    In words: from variables with `I`, a store with the inputs `In`, and the sum `x` after `n`
    identities, the part ends normally with variables that satisfy `O`, a store with `Out`, and the
    sum after `ts` in order; only slots of `W` have changed. `Out` is what the part leaves for the
    next one (a table in the scratch memory), `fun _ => True` when there is nothing. -/
def Adds (W : Slot → Prop) (In Out : Store → Prop) (n : Nat) (ts : List T) (I O : Vars → Prop)
    (m : Meaning) : Prop :=
  ∀ x V σ, I V → In σ → rep n x σ →
    ∃ V' σ', m V σ = .next V' σ' ∧ O V' ∧ Out σ' ∧ rep (n + ts.length) (ts.foldl step x) σ' ∧
      ∀ k, ¬ W k → σ' k = σ k

/-- **A piece that keeps the variables adds the identities `ts`**, the first of which has the number
    `n`. `Y` is what the piece needs to know of the variables beside the modulus `r`. -/
def AddsPiece (Y : Vars → Prop) (W : Slot → Prop) (In : Store → Prop) (n : Nat) (ts : List T)
    (m : Meaning) : Prop :=
  ∀ x V σ, look V "r" = some rW → Y V → In σ → rep n x σ →
    ∃ σ', m V σ = .next V σ' ∧ rep (n + ts.length) (ts.foldl step x) σ' ∧ ∀ k, ¬ W k → σ' k = σ k

/-- **The parts `xs` have consecutive numbers from `n` on**, where part `x` has `len x` identities:
    each part has the property `P` for the number of its first identity. -/
def Numbered {A : Type} (P : A → Nat → Prop) (len : A → Nat) : Nat → List A → Prop
  | _, [] => True
  | n, x :: xs => P x n ∧ Numbered P len (n + len x) xs

end Defs

/-- A property that every part has for every number is one of the parts of any list. -/
theorem Numbered.of_all {A : Type} {P : A → Nat → Prop} {len : A → Nat} (h : ∀ x n, P x n) :
    ∀ (xs : List A) (n : Nat), Numbered P len n xs
  | [], _ => trivial
  | _ :: xs, _ => ⟨h _ _, Numbered.of_all h xs _⟩

/-- **A weaker property of the parts.** The new one may use that the part is in the list, and that
    its last number is not after the last one of the list. `hl`: the lengths may be written in
    another way. -/
theorem Numbered.imp {A : Type} {P P' : A → Nat → Prop} {len len' : A → Nat} :
    ∀ {xs : List A} {n N : Nat}, n + (xs.map len).sum ≤ N → (∀ x ∈ xs, len' x = len x) →
      (∀ x ∈ xs, ∀ n, n + len x ≤ N → P x n → P' x n) → Numbered P len n xs → Numbered P' len' n xs
  | [], _, _, _, _, _, _ => trivial
  | x :: xs, n, N, hN, hl, h, hx => by
      rw [List.map_cons, List.sum_cons] at hN
      refine ⟨h x (List.mem_cons_self ..) n (by omega) hx.1, ?_⟩
      rw [hl x (List.mem_cons_self ..)]
      exact hx.2.imp (by omega) (fun z hz => hl z (List.mem_cons_of_mem _ hz)) fun z hz =>
        h z (List.mem_cons_of_mem _ hz)

/-- The parts of a list `xs.map f`, as those of `xs`. -/
theorem Numbered.of_map {A B : Type} {P : B → Nat → Prop} {len : B → Nat} {f : A → B} :
    ∀ {xs : List A} {n : Nat}, Numbered P len n (xs.map f) →
      Numbered (fun x => P (f x)) (fun x => len (f x)) n xs
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1, Numbered.of_map h.2⟩

section Rules
variable {X T : Type} {step : X → T → X} {rep : Nat → X → Store → Prop}
  {W W₁ W₂ : Slot → Prop} {In In₂ Mid Out : Store → Prop} {n : Nat} {ts us : List T}
  {I J O Y : Vars → Prop} {m m₁ m₂ : Meaning}

/-- **Two parts in a row.** The second may read what the first left (`Mid`) and the inputs, which
    the first does not write. -/
theorem Adds.append (h₁ : Adds step rep W₁ In Mid n ts I J m₁)
    (h₂ : Adds step rep W₂ In₂ Out (n + ts.length) us J O m₂) (hs : Stable W₁ In)
    (hi : ∀ σ, In σ → Mid σ → In₂ σ) :
    Adds step rep (fun k => W₁ k ∨ W₂ k) In Out n (ts ++ us) I O (seqM m₁ m₂) := by
  intro x V σ hI hin ha
  obtain ⟨V₁, σ₁, e₁, hJ, hm, a₁, f₁⟩ := h₁ x V σ hI hin ha
  obtain ⟨V₂, σ₂, e₂, hO, ho, a₂, f₂⟩ := h₂ _ V₁ σ₁ hJ (hi σ₁ (hs σ σ₁ f₁ hin) hm) a₁
  refine ⟨V₂, σ₂, by simp only [seqM, e₁, e₂], hO, ho, ?_, fun k hk =>
    (f₂ k fun h => hk (.inr h)).trans (f₁ k fun h => hk (.inl h))⟩
  rwa [List.length_append, ← Nat.add_assoc, List.foldl_append]

/-- More slots, weaker conditions. -/
theorem Adds.mono {W' : Slot → Prop} {Out' : Store → Prop} {I' O' : Vars → Prop}
    (h : Adds step rep W In Out n ts I O m) (hW : ∀ k, W k → W' k) (hI : ∀ V, I' V → I V)
    (hO : ∀ V, O V → O' V) (ho : ∀ σ, Out σ → Out' σ) :
    Adds step rep W' In Out' n ts I' O' m := by
  intro x V σ hV hin ha
  obtain ⟨V', σ', e, h1, h2, h3, h4⟩ := h x V σ (hI V hV) hin ha
  exact ⟨V', σ', e, hO V' h1, ho σ' h2, h3, fun k hk => h4 k fun h => hk (hW k h)⟩

/-- **Two parts in a row that may change the same slots**, where the first leaves nothing for the
    second. -/
theorem Adds.then (h₁ : Adds step rep W In (fun _ => True) n ts I J m₁)
    (h₂ : Adds step rep W In Out (n + ts.length) us J O m₂) (hs : Stable W In) :
    Adds step rep W In Out n (ts ++ us) I O (seqM m₁ m₂) :=
  (h₁.append h₂ hs fun _ h _ => h).mono (fun _ h => h.elim id id) (fun _ h => h) (fun _ h => h)
    fun _ h => h

/-- No code adds no identity. -/
theorem Adds.nil (C : Ctx) (env : ExecEnv) (ω : Oracle) :
    Adds step rep W In (fun _ => True) n [] I I (semL C env ω []) :=
  fun _ V σ hV _ ha => ⟨V, σ, by simp [semL], hV, trivial, ha, fun _ _ => rfl⟩

/-- And no code is a piece that adds no identity. -/
theorem AddsPiece.nil (C : Ctx) (env : ExecEnv) (ω : Oracle) :
    AddsPiece step rep Y W In n [] (semL C env ω []) :=
  fun _ _ σ _ _ _ ha => ⟨σ, by simp [semL], ha, fun _ _ => rfl⟩

/-- **Two pieces in a row.** -/
theorem AddsPiece.append (hs : Stable W In) (h₁ : AddsPiece step rep Y W In n ts m₁)
    (h₂ : AddsPiece step rep Y W In (n + ts.length) us m₂) :
    AddsPiece step rep Y W In n (ts ++ us) (seqM m₁ m₂) := by
  intro x V σ hr hy hi ha
  obtain ⟨σ₁, e₁, a₁, f₁⟩ := h₁ x V σ hr hy hi ha
  obtain ⟨σ₂, e₂, a₂, f₂⟩ := h₂ _ V σ₁ hr hy (hs σ σ₁ f₁ hi) a₁
  refine ⟨σ₂, by simp only [seqM, e₁, e₂], ?_, fun k hk => (f₂ k hk).trans (f₁ k hk)⟩
  rwa [List.length_append, ← Nat.add_assoc, List.foldl_append]

/-- **A list of parts with consecutive numbers**, all with the same condition on the variables. -/
theorem Adds.flatMap (hs : Stable W In) {A : Type} (C : Ctx) (env : ExecEnv) (ω : Oracle)
    (c : A → List ACode) (t : A → List T) : ∀ (xs : List A) (n : Nat),
      Numbered (fun x n => Adds step rep W In (fun _ => True) n (t x) I I (semL C env ω (c x)))
        (fun x => (t x).length) n xs →
      Adds step rep W In (fun _ => True) n (xs.flatMap t) I I (semL C env ω (xs.flatMap c))
  | [], _, _ => .nil C env ω
  | x :: xs, n, h => by
      rw [List.flatMap_cons, List.flatMap_cons, semL_seqM]
      exact h.1.then (Adds.flatMap hs C env ω c t xs _ h.2) hs

/-- **A body in braces is a piece**: what it declares is forgotten at its end. -/
theorem Adds.block (C : Ctx) (env : ExecEnv) (ω : Oracle) {cs : List ACode} {W' : Slot → Prop}
    (hW : ∀ k, W k → W' k)
    (h : ∀ V0, look V0 "r" = some rW → Y V0 →
      Adds step rep W In Out n ts (· = V0) (fun V => ∃ A, V = A ++ V0) (semL C env ω cs)) :
    AddsPiece step rep Y W' In n ts (semL C env ω [.block cs]) := by
  intro x V σ hr hy hin ha
  obtain ⟨V', σ', e, ⟨A, rfl⟩, -, h1, h2⟩ := h V hr hy x V σ rfl hin ha
  refine ⟨σ', ?_, h1, fun k hk => h2 k fun h => hk (hW k h)⟩
  rw [semL_single, ACode.sem, e, blockRes_next]
  simp [restoreV]

/-- **A loop whose iterations add one identity each.**

    In words: let iteration `t` of a counting loop, from variables with `I`, a store with `Inv t`
    and any sum after `n₀ + t` identities, end normally, with variables that again satisfy `I`
    (below what it declared, `Z`, and the counter), a store with `Inv (t + 1)`, the sum after the
    identity `v t`, and only slots of `W` changed (`hstep`). Then the loop of `N` iterations, from
    `I` and `Inv 0`, ends normally with `I` and `Inv N`, and adds `v 0`, `v 1`, …, `v (N - 1)`, in
    this order, from number `n₀` on.

    `hlen`: all variables with `I` have the same length; leaving a scope is counted in variables.
    `w`: the counter has some value, about which the rule says nothing. `e` and `c` are the first
    value of the counter and the test; the meaning runs the annotated number of iterations.

    Strategy: `forIter_inv` with the conditions and the sum so far. Used by `permLinks_adds` and
    `permSets_adds`. -/
theorem Adds.loop (C : Ctx) (env : ExecEnv) (ω : Oracle) {N n₀ : Nat} {i : String} {e c : PExpr}
    {body : Nat → List PCode} {lay : ForLayout} {Inv : Nat → Store → Prop} {v : Nat → T} {len : Nat}
    (hlen : ∀ V, I V → V.length = len)
    (hstep : ∀ t < N, ∀ w x V σ, I V → Inv t σ → rep (n₀ + t) x σ →
      ∃ Z V' σ', semL C env ω (toACodeL (body t)) ((i, w) :: V) σ = .next (Z ++ (i, w) :: V') σ' ∧
        I V' ∧ Inv (t + 1) σ' ∧ rep (n₀ + t + 1) (step x (v t)) σ' ∧ ∀ k, ¬ W k → σ' k = σ k)
    {x : X} {V : Vars} {σ : Store} (hV : I V) (hσ : Inv 0 σ) (ha : rep n₀ x σ) :
    ∃ V' σ', (PCode.forN N [.letE i e] c (fun _ => [.assign i (padd (pv i) (pd 1))]) body
        lay).toACode.sem C env ω V σ = .next V' σ' ∧ I V' ∧ Inv N σ' ∧
      rep (n₀ + N) (((List.range N).map v).foldl step x) σ' ∧ ∀ k, ¬ W k → σ' k = σ k := by
  obtain ⟨V', σ', h1, ⟨w, V1, h2, h3⟩, h4, h5, h6⟩ := forIter_inv (iterStep
      (fun t W τ => blockRes W (semL C env ω (toACodeL (body t)) W τ))
      (fun _ W τ => blockRes W (semL C env ω (toACodeL [.assign i (padd (pv i) (pd 1))]) W τ)))
    (fun t V' σ' => (∃ w V1, V' = (i, w) :: V1 ∧ I V1) ∧ Inv t σ' ∧
      rep (n₀ + t) (((List.range t).map v).foldl step x) σ' ∧ ∀ k, ¬ W k → σ' k = σ k) N 0
    (fun t _ ht V' σ' h => by
      obtain ⟨⟨w, V1, rfl, h1⟩, h2, h3, h4⟩ := h
      obtain ⟨Z, V2, σ2, e1, g1, g2, g3, g4⟩ := hstep t (by omega) w _ V1 σ' h1 h2 h3
      refine ⟨(i, w + 1) :: V2, σ2, ?_, ⟨_, _, rfl, g1⟩, g2, ?_, fun k hk =>
        (g4 k hk).trans (h4 k hk)⟩
      · have hl : V2.length = V1.length := by rw [hlen _ g1, hlen _ h1]
        simp [iterStep, e1, restoreV, hl]
        simp [toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons, vset,
          restoreV, Op2.eval]
      · rw [List.range_succ, List.map_append, List.foldl_append]
        exact g3)
    ((i, e.toAExpr.eval env V σ) :: V) σ ⟨⟨_, _, rfl, hV⟩, hσ, ha, fun _ _ => rfl⟩
  rw [Nat.zero_add] at h4 h5
  subst h2
  refine ⟨V1, σ', ?_, h3, h4, h5, h6⟩
  have hi : semL C env ω (toACodeL [.letE i e]) V σ =
    .next ((i, e.toAExpr.eval env V σ) :: V) σ := rfl
  have hl : V1.length = V.length := by rw [hlen _ h3, hlen _ hV]
  rw [PCode.toACode, ACode.sem, hi]
  dsimp only
  rw [h1]
  simp [restoreV, hl]

end Rules

end Midfall.Proofs.Algebra.Stages
