import Midfall.Proofs.Algebra.Stages.Direct.Block
import Midfall.Proofs.Algebra.Stages.Direct.Writes
import Midfall.Proofs.Algebra.Stages.Garbage.QuotientWrites
import Midfall.Proofs.Algebra.Stages.Quotient.Block
import Midfall.Proofs.QuotientPart

/-!
# Midfall.Proofs.Algebra.Stages.Glue.Quotient: the meaning of the quotient, for both options

## Purpose
The generator computes the quotient with an interpreter, or with Solidity code without one. Each way
has its own proof. This file joins the two: what the chain of the sections, the statement on garbage
and the comparison with the Reference need of the quotient is proved here once, for the quotient of
a plan, whichever way it is computed. No later file of the algebra proof asks which one it is.
Layer: algebra (SPEC §10).

## Main definitions
None.

## Main statements
For `QuotientOf H p c Q`: `Q` is the quotient's part of the verifier that the planner makes for the
plan `p`.
* `QuotientOf.common`: the planner's results for the three families of identities (`QCommon`), which
  the comparison with the Reference starts from.
* `QuotientOf.refines`: **the block computes `quotientT`**, and changes only the slots `quotW`.
* `QuotientOf.quotOk`: the block has no `return` and names one word of `data` as written.

## Proof strategy
Two cases, and in each the theorem of its way: `quotient_refines` and `quotOk_of_parts` for the
interpreter, `direct_refines` and `direct_quotOk` for the direct quotient.

## Assumptions
None beyond the hypotheses, which the facts of a generated contract meet (`Glue/Facts.lean`).

## Not covered
That the check accepts the block: `QuotientOf.accepted` (`Midfall/Proofs/Coverage/Main.lean`).

## References
`Midfall/Proofs/QuotientPart.lean` (`QuotientOf`); `Stages/Quotient/Block.lean`;
`Stages/Direct/Block.lean`; PLAN §3, decision 107; ADR 0009.
-/

set_option autoImplicit false

namespace Midfall.Proofs

open YulSemantics.EVM (ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir (Ctx Oracle semL)
open Midfall.Gen (Plan QuotientSizes QuotientCode QuotientSection permQueried)
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages

variable {H : Halo2.Hash} {I : GenInput} {z : QuotientSizes} {p : Plan} {c : QuotientCode}
  {Q : QuotientSection}

/-- **The planner's results for the three families of identities**, for a typed key `vk`.

    In words: if `Q` is the quotient of the plan `p`, there are a permutation argument, lookups and
    trash arguments that the planner made for the constraint system of `vk`. Hypotheses: `cs`,
    `deg`: the typed key has the planned constraint system and degree; `queried`: every column of
    the permutation has its query (`permQueried_of_plan`). Used by the comparison with the Reference
    (`QComp.planned`). -/
theorem QuotientOf.common {G : Type} {vk : VerifyingKey (Fr r) G} (h : QuotientOf H p c Q)
    (hp : Plan.of I z = .ok p) (cs : p.input.vk.cs = vk.cs)
    (deg : p.input.vk.csDegree = vk.csDegree) (queried : permQueried vk.cs = true) :
    ∃ pp ls ts, QCommon p vk pp ls ts := by
  cases h with
  | vm _ hq hb =>
      obtain ⟨D, hD, -, -⟩ := exists_quotOf hq hb
      exact ⟨_, _, _, (QPlanned.mk ⟨I, z, hp⟩ hD cs deg queried).common⟩
  | direct hd => exact ⟨_, _, _, .of_direct hd.plan ⟨I, z, hp⟩ cs deg queried⟩

/-- **The quotient's block computes `quotientT`.**

    In words: from every state in which `success` is 1, `r` is the modulus and the block's inputs
    are in memory (`QuotIn`), the block ends normally with the same variables; the word at
    `QUOTIENT_EVAL_MPTR` and the buckets hold the two components of `quotientT` (`RepQuot`); and
    only the slots `quotW` have changed. It never rejects.

    Hypotheses, besides those of `QuotientOf.common`:
    * `htop`: the contract's memory ends below `2^32`.
    * `hkey`: the key has a commitment. Only the interpreter needs it: it reads whole words of its
      program, so a word must follow the program.
    * `hF`: the functions of the quotient are in the table of functions. -/
theorem QuotientOf.refines {G : Type} {vk : VerifyingKey (Fr r) G} (h : QuotientOf H p c Q)
    (hp : Plan.of I z = .ok p) (cs : p.input.vk.cs = vk.cs)
    (deg : p.input.vk.csDegree = vk.csDegree) (queried : permQueried vk.cs = true)
    (htop : p.layout.traceMptr < 2 ^ 32)
    (hkey : 0 < (p.input.vk.fixedCommitments ++ p.input.vk.permutation.commitments).size)
    {C : Ctx} (hF : InTable C.F Q.fns) (env : ExecEnv) (ω : Oracle) :
    RefinesIn (quotW p) (QuotIn p) (RepQuot p) (fun a => some (quotientT p vk frDelta a.1 a.2))
      (semL C env ω [Q.code.toACode]) := by
  cases h with
  | vm _ hq hb =>
      obtain ⟨D, hD, -, -⟩ := exists_quotOf hq hb
      have S : QPlanned p vk _ D := ⟨⟨I, z, hp⟩, hD, cs, deg, queried⟩
      exact quotient_refines { S with wf := wf_of_plan S htop hkey, helpers := hF }
  | direct hd => exact direct_refines (.of_direct hd.plan ⟨I, z, hp⟩ cs deg queried) hd htop hF

/-- **The quotient's block has no `return`, and the only word of the region `data` that it names as
    written is `QUOTIENT_EVAL_MPTR`.** So a run that returned a word can be cut after the block, and
    the block does not write over a point of the proof. No hypothesis on the plan: it follows from
    the shape of the code. Used by `garbage_of_linked`. -/
theorem QuotientOf.quotOk (h : QuotientOf H p c Q) : QuotOk p Q := by
  cases h with
  | vm _ hq hb =>
      obtain ⟨D, hD, -, -⟩ := exists_quotOf hq hb
      exact quotOk_of_parts hD
  | direct => exact direct_quotOk _ _

end Midfall.Proofs
