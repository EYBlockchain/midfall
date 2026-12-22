import Midfall.Proofs.Algebra.Stages.Refine
import Midfall.Proofs.Algebra.Stages.Compare

/-!
# Midfall.Proofs.Algebra.Stages.Chain: the good path from the stages

## Purpose
The typed program as six stage functions in the order of the contract (`StageFns`), the typed
states at the cuts between the sections, and the composition of the functions. That the code
computes them, section by section, is `goodPath_of_sections` (`Stages/Glue/ChainGood.lean`).
Layer: algebra (SPEC §10), part 1.

## Main definitions
* `Reads`, `Lagr`, `Quot`: the typed values of the transcript, the Lagrange block and the
  quotient block.
* `StageFns`: the stage functions. `StageFns.program`: the typed program they make.
* `St1` … `St7`: the typed state after each section. Each is the one before with one more
  component, so a relation on an earlier state is still stated on the later ones.
* `StageFns.step1` … `step7`, `StageFns.pre`: the stages on these states, and their composition.

## Main statements
* `StageFns.tacc_iff`: the typed verdict is "`pre` succeeds and the batched points pass".
* `seqM_assoc`: three pieces of code in a row can be grouped either way.

## Proof strategy
Case analysis on the result of each stage, in order.

## Assumptions
None.

## Not covered
The composition of the statements about the code: `Stages/Glue/`. The stage statements themselves:
the folders that docs/STAGES.md §6 lists. The other half of part 1: `Stages/Garbage/`.

## References
docs/STAGES.md §2 to §4; `templates/contracts/Halo2Verifier.sol:111-125` for the order.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir

/-! ### The typed values -/

/-- **What the transcript block leaves**: the points and scalars of the proof and every
    challenge. `none`-free: the block has already checked the scalars. -/
structure Reads (F G : Type) where
  /-- The points of the proof in reading order (`ProtocolPlan.points`): commitments, limbs of
      the quotient, `f_com`, `pi`. -/
  pts : List G
  /-- The evaluations at `x`, in reading order (`ProtocolPlan.evals`). -/
  evals : List F
  /-- The evaluations of the batched polynomials at `x3`, one for each point set. -/
  qEvals : List F
  /-- The challenges of the user phases, in the order squeezed. -/
  user : List F
  /-- Lookup challenge. -/
  theta : F
  /-- Permutation and lookup challenge. -/
  beta : F
  /-- Permutation challenge. -/
  gamma : F
  /-- Trash challenge. -/
  trash : F
  /-- The challenge that folds the identities. -/
  y : F
  /-- The evaluation challenge. -/
  x : F
  /-- Batches the polynomials of a point set. -/
  x1 : F
  /-- Batches the point sets. -/
  x2 : F
  /-- The second evaluation challenge (cut to 128 bits when challenges are truncated). -/
  x3 : F
  /-- Batches the final evaluations and commitments. -/
  x4 : F

/-- **What the Lagrange block leaves.** -/
structure Lagr (F : Type) where
  /-- `x^n`. -/
  xn : F
  /-- `l_0(x)`. -/
  l0 : F
  /-- `l_last(x)`. -/
  lLast : F
  /-- The sum of the Lagrange values of the blinding rows. -/
  lBlind : F
  /-- The evaluation of the public inputs' polynomial at `x`. -/
  instEval : F

/-- **What the quotient block leaves.** -/
structure Quot (F : Type) where
  /-- The word at `QUOTIENT_EVAL_MPTR`: the evaluation claimed for the linearized polynomial,
      minus the fold of the identities that no simple selector multiplies. -/
  eval : F
  /-- One fold for each simple selector: the scalar of its commitment in the last
      multiplication. -/
  buckets : List F

/-- **The stage functions**, in the order of the contract. `none` is a rejection inside the
    section. -/
structure StageFns (F G : Type) where
  /-- The accumulator's early check, before the transcript (`VkLoading.yul:117-131`). -/
  acc : Array F → Option (Option (G × G))
  /-- The transcript (`TranscriptProofParser.yul`). On messages of the scheduled kinds it does
      not fail. -/
  transcript : Array F → List (Msg F G) → Option (Reads F G)
  /-- The Lagrange block (`Lagrange.yul`): `none` when `x` is in the domain. -/
  lagrange : Array F → Reads F G → Option (Lagr F)
  /-- The quotient block: total. -/
  quotient : Reads F G → Lagr F → Quot F
  /-- The two scalars of the linearization: total. -/
  lin : Reads F G → F × F
  /-- The opening block (`Pcs.yul`): `none` when an inversion of `f_eval` fails. -/
  opening : Reads F G → Quot F → F × F → Option (PairIn G)

/-- The typed program of the stage functions. -/
def StageFns.program {F G : Type} (S : StageFns F G) : Program F G where
  acc := S.acc
  main := fun inst ms =>
    (S.transcript inst ms).bind fun rd => (S.lagrange inst rd).bind fun lg =>
      S.opening rd (S.quotient rd lg) (S.lin rd)

/-! ### The typed states at the cuts -/

section States
variable (F G : Type)

/-- At the entry of the accumulator's check: public inputs and messages. -/
abbrev St0 := Array F × List (Msg F G)
/-- After the accumulator's check. -/
abbrev St1 := St0 F G × Option (G × G)
/-- After the transcript. -/
abbrev St2 := St1 F G × Reads F G
/-- After the Lagrange block. -/
abbrev St3 := St2 F G × Lagr F
/-- After the quotient block. -/
abbrev St4 := St3 F G × Quot F
/-- After the linearization scalars. -/
abbrev St5 := St4 F G × (F × F)
/-- After the opening block. -/
abbrev St6 := St5 F G × PairIn G
/-- After the batching with the accumulator. -/
abbrev St7 := St6 F G × PairIn G

end States

/-! ### Names for the parts of the states

A state is a nested pair: each stage puts its result on the right of the state before. The names
below say which part is which, so that the proofs write `a.reads` and not `a.1.1.1.2`. They are
abbreviations: `a.reads` and `a.1.1.1.2` are the same term to Lean, and a proof may use either. Only
the names that the proofs use are defined. -/

section Names
variable {F G : Type}

/-- The public inputs, after the accumulator's check. -/
abbrev St1.inst (a : St1 F G) : Array F := a.1.1
/-- The messages, after the accumulator's check. -/
abbrev St1.msgs (a : St1 F G) : List (Msg F G) := a.1.2
/-- The accumulator's points, after the accumulator's check. -/
abbrev St1.accPts (a : St1 F G) : Option (G × G) := a.2
/-- The public inputs, after the transcript. -/
abbrev St2.inst (a : St2 F G) : Array F := a.1.1.1
/-- The transcript's reads, after the transcript. -/
abbrev St2.reads (a : St2 F G) : Reads F G := a.2
/-- The transcript's reads, after the Lagrange block. -/
abbrev St3.reads (a : St3 F G) : Reads F G := a.1.2
/-- The Lagrange values, after the Lagrange block. -/
abbrev St3.lagr (a : St3 F G) : Lagr F := a.2
/-- The transcript's reads, after the quotient block. -/
abbrev St4.reads (a : St4 F G) : Reads F G := a.1.1.2
/-- The state after the accumulator's check, seen from after the linearization. -/
abbrev St5.upToAcc (a : St5 F G) : St1 F G := a.1.1.1.1
/-- The transcript's reads, after the linearization. -/
abbrev St5.reads (a : St5 F G) : Reads F G := a.1.1.1.2
/-- The quotient's values, after the linearization. -/
abbrev St5.quot (a : St5 F G) : Quot F := a.1.2
/-- The two scalars of the linearization. -/
abbrev St5.lin (a : St5 F G) : F × F := a.2
/-- The entry (public inputs and messages), after the opening. -/
abbrev St6.entry (a : St6 F G) : St0 F G := a.1.1.1.1.1.1
/-- The accumulator's points, after the opening. -/
abbrev St6.accPts (a : St6 F G) : Option (G × G) := a.1.1.1.1.1.2
/-- The two points of the opening. -/
abbrev St6.pair (a : St6 F G) : PairIn G := a.2
/-- The entry, after the batching. -/
abbrev St7.entry (a : St7 F G) : St0 F G := a.1.1.1.1.1.1.1
/-- The two points of the pairing, after the batching. -/
abbrev St7.pair (a : St7 F G) : PairIn G := a.2

end Names

section Steps
variable {F G : Type} (S : StageFns F G)

/-- Stage 1 on states. -/
def StageFns.step1 (a : St0 F G) : Option (St1 F G) := (S.acc a.1).map fun b => (a, b)
/-- Stage 2 on states. -/
def StageFns.step2 (a : St1 F G) : Option (St2 F G) :=
  (S.transcript a.inst a.msgs).map fun b => (a, b)
/-- Stage 3 on states. -/
def StageFns.step3 (a : St2 F G) : Option (St3 F G) :=
  (S.lagrange a.inst a.reads).map fun b => (a, b)
/-- Stage 4 on states. -/
def StageFns.step4 (a : St3 F G) : Option (St4 F G) := some (a, S.quotient a.reads a.lagr)
/-- Stage 5 on states. -/
def StageFns.step5 (a : St4 F G) : Option (St5 F G) := some (a, S.lin a.reads)
/-- Stage 6 on states. -/
def StageFns.step6 (a : St5 F G) : Option (St6 F G) :=
  (S.opening a.reads a.quot a.lin).map fun b => (a, b)

end Steps

section Chain
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- Stage 7 on states: the batching with the accumulator. Total. -/
def step7 (H : Hash) (g1 : G1Codec G₁) (a : St6 (Fr r) G₁) : Option (St7 (Fr r) G₁) :=
  some (a, batchT (p := r) H g1 a.accPts a.pair)

/-- The seven stages in a row. -/
def StageFns.pre (S : StageFns (Fr r) G₁) (H : Hash) (g1 : G1Codec G₁)
    (a : St0 (Fr r) G₁) : Option (St7 (Fr r) G₁) :=
  (((((((S.step1 a).bind S.step2).bind S.step3).bind S.step4).bind S.step5).bind S.step6).bind
    (step7 H g1))

/-- **The typed verdict is the seven stages and the check.** -/
theorem StageFns.tacc_iff (S : StageFns (Fr r) G₁) (H : Hash) (g1 : G1Codec G₁)
    (params : ParamsVerifierKZG G₁ G₂) (inst : Array (Fr r)) (ms : List (Msg (Fr r) G₁)) :
    S.program.Tacc H g1 params inst ms ↔
      ∃ b, S.pre H g1 (inst, ms) = some b ∧ checkT params b.2 := by
  unfold Program.Tacc StageFns.program StageFns.pre StageFns.step1
  dsimp only
  cases ha : S.acc inst with
  | none => simp
  | some a =>
    cases ht : S.transcript inst ms with
    | none => simp [StageFns.step2, ht]
    | some rd =>
      cases hl : S.lagrange inst rd with
      | none => simp [StageFns.step2, StageFns.step3, ht, hl]
      | some lg =>
        cases ho : S.opening rd (S.quotient rd lg) (S.lin rd) with
        | none =>
            simp [StageFns.step2, StageFns.step3, StageFns.step4, StageFns.step5,
              StageFns.step6, ht, hl, ho]
        | some k =>
            simp [StageFns.step2, StageFns.step3, StageFns.step4, StageFns.step5,
              StageFns.step6, step7, ht, hl, ho]

/-- `seqM` is associative. -/
theorem seqM_assoc (a b c : Meaning) : seqM (seqM a b) c = seqM a (seqM b c) := by
  funext V σ
  simp only [seqM]
  cases a V σ <;> rfl

end Chain

end Midfall.Proofs.Algebra.Stages
