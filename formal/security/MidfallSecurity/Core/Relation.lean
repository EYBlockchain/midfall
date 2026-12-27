import MidfallSecurity.Core.Circuit

/-!
# Core.Relation: the relation a circuit defines (CRUDE)

## What this file is
SECURITY-SPEC §5.4, second half: `Circuit.Satisfied`, with its four fields (gates, copies, lookups,
trash), and the plain NP form for circuits whose expressions read no challenge.

## What it is for
The first disjunct of T3 and the event of T4: the extracted table satisfies the circuit.

## Where it sits
Imports `Core/Circuit.lean`. Imported by `Core/Key.lean` and the layers.

## The main declarations
`Circuit.Satisfied`, `Expression.noChallenge`, `Circuit.ChallengeFree`,
`Circuit.satisfied_iff_of_challengeFree`.

## How to read it
Gates and trash constraints hold on all `n` rows; copies and lookups on the usable rows. A lookup
row and a trash row count only when the selector is exactly `1`.

## What it does not do
No booleanity of selectors (that is `KeyOf.boolean`). CRUDE SKELETON: definitions to be checked
by the layers that consume them; both proofs are done.
-/

set_option autoImplicit false

open Midfall.Halo2

namespace Midfall.Security

namespace Circuit

variable {F : Type} [Field F]

/-- The assignment `w` satisfies the circuit `C` at the challenge values `chal` and the public
    inputs `inst`. -/
structure Satisfied (C : Circuit F) (chal inst : Array F) (w : Assignment F) : Prop where
  /-- Every gate polynomial vanishes on every one of the `n` rows. -/
  gates : ∀ g ∈ C.cs.gates, ∀ P ∈ g.polys, ∀ i < C.n, C.denote chal inst w i P = 0
  /-- Every usable cell equals the cell the permutation sends it to. -/
  copies : ∀ c ∈ C.permCells, C.cell inst w (C.σ c) = C.cell inst w c
  /-- On a usable row whose selector is `1`, every input tuple is a table tuple of a usable row. -/
  lookup : ∀ L ∈ C.cs.lookups, ∀ i < C.usable, C.denote chal inst w i L.selector = 1 →
    ∀ ins ∈ L.inputExpressions, ∃ j < C.usable,
      ins.map (C.denote chal inst w i) = L.tableExpressions.map (C.denote chal inst w j)
  /-- On any row whose trash selector is `1`, every constraint of the trash argument vanishes. -/
  trash : ∀ T ∈ C.cs.trashcans, ∀ i < C.n, C.denote chal inst w i T.selector = 1 →
    ∀ e ∈ T.constraintExpressions, C.denote chal inst w i e = 0

end Circuit

/-- The expression contains no challenge node. -/
def Expression.noChallenge {F : Type} : Expression F → Bool
  | .challenge _ => false
  | .negated a | .scaled a _ => Expression.noChallenge a
  | .sum a b | .product a b => Expression.noChallenge a && Expression.noChallenge b
  | _ => true

namespace Circuit

variable {F : Type} [Field F]

/-- No expression of the circuit (gates, lookups, trash) reads a challenge: the syntactic condition
    of the plain NP relation (T4′). -/
def ChallengeFree (C : Circuit F) : Prop :=
  (∀ g ∈ C.cs.gates, ∀ P ∈ g.polys, Expression.noChallenge P = true) ∧
  (∀ L ∈ C.cs.lookups, Expression.noChallenge L.selector = true ∧
    (∀ ins ∈ L.inputExpressions, ∀ e ∈ ins, Expression.noChallenge e = true) ∧
    (∀ e ∈ L.tableExpressions, Expression.noChallenge e = true)) ∧
  (∀ T ∈ C.cs.trashcans, Expression.noChallenge T.selector = true ∧
    ∀ e ∈ T.constraintExpressions, Expression.noChallenge e = true)

/-- **A challenge-free expression does not read `chal`.**
    In words: changing the challenge values does not change the value of such an expression.
    Proof: induction on the expression. -/
theorem denote_chal_irrel (C : Circuit F) (chal chal' inst : Array F) (w : Assignment F) (i : ℕ)
    (e : Expression F) (h : Expression.noChallenge e = true) :
    C.denote chal inst w i e = C.denote chal' inst w i e := by
  -- Induction on `e`; the challenge case is excluded by `h`.
  induction e with
  | constant c => rfl
  | selector s => rfl
  | fixed q => rfl
  | advice q => rfl
  | «instance» q => rfl
  | challenge c => simp [Expression.noChallenge] at h
  | negated a ih => simp only [denote]; rw [ih h]
  | sum a b iha ihb =>
      simp only [Expression.noChallenge, Bool.and_eq_true] at h
      simp only [denote]; rw [iha h.1, ihb h.2]
  | product a b iha ihb =>
      simp only [Expression.noChallenge, Bool.and_eq_true] at h
      simp only [denote]; rw [iha h.1, ihb h.2]
  | scaled a s ih => simp only [denote]; rw [ih h]

/-- **The plain relation.** In words: for a challenge-free circuit, `Satisfied` does not depend on
    the challenge values.
    Hypotheses: `h`, the circuit reads no challenge.
    Does not say: anything when an expression reads a challenge.
    Proof: rewrite every `denote` with `denote_chal_irrel`, field by field. -/
theorem satisfied_iff_of_challengeFree (C : Circuit F) (h : C.ChallengeFree)
    (chal chal' inst : Array F) (w : Assignment F) :
    C.Satisfied chal inst w ↔ C.Satisfied chal' inst w := by
  -- Strategy.
  -- 1. One direction suffices, for any two challenge vectors `a`, `b` (`key`); the `iff` is `key`
  --    applied both ways.
  -- 2. Field by field: every `denote` under `b` is rewritten to the same `denote` under `a` with
  --    `denote_chal_irrel`, using the part of `h` that covers the expression. `copies` reads no
  --    expression, so it is the same field.
  -- 3. For the lookup tuples, the two `Array.map`s agree because they agree on every member
  --    (`Array.map_congr_left`).
  obtain ⟨hg, hl, ht⟩ := h
  have key : ∀ a b : Array F, C.Satisfied a inst w → C.Satisfied b inst w := by
    intro a b hs
    refine ⟨?_, hs.copies, ?_, ?_⟩
    · -- Step 2, gates.
      intro g hgm P hP i hi
      rw [denote_chal_irrel C b a inst w i P (hg g hgm P hP)]
      exact hs.gates g hgm P hP i hi
    · -- Steps 2 and 3, lookups: the selector, then both sides of the tuple equality.
      intro L hL i hi hsel ins hins
      obtain ⟨hLs, hLi, hLt⟩ := hl L hL
      rw [denote_chal_irrel C b a inst w i L.selector hLs] at hsel
      obtain ⟨j, hj, heq⟩ := hs.lookup L hL i hi hsel ins hins
      refine ⟨j, hj, ?_⟩
      have e1 : ins.map (C.denote b inst w i) = ins.map (C.denote a inst w i) :=
        Array.map_congr_left fun e he => denote_chal_irrel C b a inst w i e (hLi ins hins e he)
      have e2 : L.tableExpressions.map (C.denote b inst w j) =
          L.tableExpressions.map (C.denote a inst w j) :=
        Array.map_congr_left fun e he => denote_chal_irrel C b a inst w j e (hLt e he)
      rw [e1, e2]
      exact heq
    · -- Step 2, trash: the selector, then each constraint.
      intro T hT i hi hsel e he
      obtain ⟨hTs, hTe⟩ := ht T hT
      rw [denote_chal_irrel C b a inst w i T.selector hTs] at hsel
      rw [denote_chal_irrel C b a inst w i e (hTe e he)]
      exact hs.trash T hT i hi hsel e he
  exact ⟨key chal chal', key chal' chal⟩

end Circuit

end Midfall.Security
