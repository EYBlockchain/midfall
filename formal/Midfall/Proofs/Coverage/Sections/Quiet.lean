import Midfall.Gen.Plan.Quotient.Parts
import Midfall.Proofs.Coverage.Blocks.Quotient.Sites
import Midfall.Proofs.Coverage.Sections.Main

/-!
# Midfall.Proofs.Coverage.Sections.Quiet: code that makes no precompile call

## Purpose
The soundness theorem numbers the precompile calls of the main block in program order
(`Midfall.Ir.sitesL`), and the assembler refuses a block whose numbers are wrong. Most of the
code makes no call, so the count goes through it unchanged. This file names that property, gives the
rules that compute it on code built from a plan, and proves it for the sections that make no call
except the quotient (`Midfall.Proofs.Coverage.Sections.QuietQuotient`). Layer: coverage
(SPEC §3, §6).

## Main definitions
* `ACode.Quiet`, `QuietL`: a statement, or a list, makes no precompile call, in any iteration of its
  loops, any arm of its switches, any instance of a helper it calls.
* `Quiet`: the same of decorated lines.
* The tactic `quiet`: computes `Quiet` of a list built with `++`, `map`, `flatMap`, `if`.

## Main statements
* `ACode.Quiet.sites`, `QuietL.sites`, `Quiet.sites`: **the count goes through such code
  unchanged**, from any number.
* `key_quiet`, `tr_quiet`, `lin_quiet`: the key section, the transcript and the linearization make
  no call, for every plan.

## Proof strategy
`Quiet` is a conjunction over the statements, so it follows the way builders are written: a rule for
each list operation, and `simp` for the rest. The count is then one induction over the code, whose
only interesting case is a loop (`loopSites_id`).

`Quiet` is defined with a quantifier over the lines and not as `QuietL (toACodeL cs)`: the latter
computes, and Lean then unfolds a whole section each time it looks at the statement.

## Assumptions
None.

## Not covered
The sections with calls (`Midfall.Proofs.Coverage.Sections.Sites`).

## References
`Midfall/Ir/Code.lean` (`ACode.sites`); SPEC §6; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall.Ir Midfall.Gen Midfall.Proofs.Lowering

/-! ### The property -/

mutual
/-- **The statement makes no precompile call**: none in any iteration of a loop (whatever its
    number), in any arm of a switch, in the instance of a helper it calls. -/
def _root_.Midfall.Ir.ACode.Quiet : ACode → Prop
  | .callRevert .. | .callFlag .. => False
  | .block b | .ifNZ _ b | .call _ _ _ _ b | .withCall _ _ _ _ _ _ b => QuietL b
  | .forN _ init _ post body => QuietL init ∧ (∀ i, QuietL (body i)) ∧ ∀ i, QuietL (post i)
  | .switch _ _ _ arm => ∀ j, QuietL (arm j)
  | _ => True
/-- No statement of the list makes a precompile call. -/
def QuietL : List ACode → Prop
  | [] => True
  | c :: cs => c.Quiet ∧ QuietL cs
end

mutual
/-- **The count of the precompile calls goes through a statement that makes none**: from any number
    `n` it ends at `n`. -/
theorem ACode.Quiet.sites : ∀ {c : ACode}, c.Quiet → ∀ n, c.sites n = some n
  | .callRevert .., h, _ | .callFlag .., h, _ => by simp [ACode.Quiet] at h
  | .block _, h, n | .ifNZ _ _, h, n | .call .., h, n
  | .withCall .., h, n => by
      simp only [ACode.Quiet] at h; simpa only [ACode.sites] using QuietL.sites h n
  | .forN k init _ post body, h, n => by
      simp only [ACode.Quiet] at h
      simp only [ACode.sites, QuietL.sites h.1 n]
      exact loopSites_id _ _ (fun i m => QuietL.sites (h.2.1 i) m)
        (fun i m => QuietL.sites (h.2.2 i) m) _ _ _
  | .switch _ _ _ arm, h, n => by
      simp only [ACode.Quiet] at h
      simp only [ACode.sites]
      exact loopSites_id _ _ (fun i m => QuietL.sites (h i) m) (fun _ _ => rfl) _ _ _
  | .letE .., _, _ | .let0 _, _, _ | .assign .., _, _ | .store .., _, _ | .copyCd .., _, _
  | .copyM .., _, _ | .revert0, _, _ | .leave, _, _ | .ret .., _, _ | .codeCopy .., _, _
  | .pop .., _, _ => rfl
/-- The count goes through a list that makes no call. -/
theorem QuietL.sites : ∀ {cs : List ACode}, QuietL cs → ∀ n, sitesL cs n = some n
  | [], _, _ => rfl
  | c :: cs, h, n => by
      simp only [QuietL] at h
      simp only [sitesL, ACode.Quiet.sites h.1 n, QuietL.sites h.2 n]
end

/-- **The decorated lines make no precompile call.** -/
def Quiet (cs : List PCode) : Prop := ∀ c ∈ cs, c.toACode.Quiet

/-- The property does not depend on the decorations: it is that of the erased code. -/
theorem toACodeL_quiet (a : List PCode) : QuietL (toACodeL a) ↔ Quiet a := by
  induction a with
  | nil => simp [Quiet, toACodeL, QuietL]
  | cons c a ih => simp [Quiet, toACodeL, QuietL, ih]

/-- **The count goes through decorated lines that make no call.** -/
theorem Quiet.sites {cs : List PCode} (h : Quiet cs) : ∀ n, sitesL (toACodeL cs) n = some n :=
  QuietL.sites ((toACodeL_quiet cs).2 h)

/-! ### The rules -/

/-- No line, no call. -/
theorem quiet_nil : Quiet [] := by simp [Quiet]
/-- The first line and the others. -/
theorem quiet_cons (c : PCode) (cs : List PCode) :
    Quiet (c :: cs) ↔ c.toACode.Quiet ∧ Quiet cs := by simp [Quiet]
/-- Two lists after each other. -/
theorem quiet_append (a b : List PCode) : Quiet (a ++ b) ↔ Quiet a ∧ Quiet b := by
  simp [Quiet, or_imp, forall_and]
/-- One line for each element. -/
theorem quiet_map {α : Type} (f : α → PCode) (l : List α) :
    Quiet (l.map f) ↔ ∀ a ∈ l, (f a).toACode.Quiet := by simp [Quiet]
/-- Several lines for each element. -/
theorem quiet_flatMap {α : Type} (f : α → List PCode) (l : List α) :
    Quiet (l.flatMap f) ↔ ∀ a ∈ l, Quiet (f a) := by
  simp only [Quiet, List.mem_flatMap]; aesop
/-- Lines that are printed on a condition. -/
theorem quiet_ite (c : Prop) [Decidable c] (a b : List PCode) :
    Quiet (if c then a else b) ↔ (c → Quiet a) ∧ (¬ c → Quiet b) := by split <;> simp_all
/-- A comment before the first line makes no call (transcript). -/
theorem quiet_withPre (t : List Trivia) (a : List PCode) : Quiet (withPre t a) ↔ Quiet a := by
  cases a <;> simp [withPre, quiet_cons, PCode.toACode]
/-- A comment before the first line makes no call (quotient). -/
theorem quiet_prePC (t : List Trivia) (a : List PCode) : Quiet (Qvm.prePC t a) ↔ Quiet a := by
  cases a <;> simp [Qvm.prePC, quiet_cons, PCode.toACode]
/-- Another indentation makes no call. -/
theorem quiet_flush (a : List PCode) : Quiet (a.map .flush) ↔ Quiet a := by
  simp [Quiet, PCode.toACode]

/-- Computes `Quiet` of a list of lines, and `ACode.Quiet` of a line, from the rules above and the
    hypotheses in the context. Unfold the builder first (`simp only [builder]`). -/
macro "quiet" : tactic => `(tactic| simp [quiet_nil, quiet_cons, quiet_append, quiet_map,
  quiet_flatMap, quiet_ite, quiet_withPre, quiet_prePC, quiet_flush, toACodeL_quiet,
  PCode.toACode, ACode.Quiet, *])

/-! ### The key section and the linearization -/

/-- **The key section makes no precompile call.** -/
theorem key_quiet (P : VkLoadPlan) : (vkLoadPC P).toACode.Quiet := by
  simp only [vkLoadPC, vkKeyPC, vkHeaderPC, vkAbiPC, headerEq, foldSuccess, requireSuccess]
  quiet

/-- **The linearization makes no precompile call.** -/
theorem lin_quiet (P : LinPlan) : (linearizationPC P).toACode.Quiet := by
  simp only [linearizationPC]
  quiet

/-! ### The transcript -/

/-- `common_uncompressed_g1` makes no call: it is arithmetic and a copy. -/
theorem g1I_quiet (t : Nat) : QuietL (g1I t) := by simp [g1I, QuietL, ACode.Quiet, rangeI]
/-- `common_word` makes no call. -/
theorem cwI_quiet (t : Nat) : QuietL (cwI t) := by simp [cwI, QuietL, ACode.Quiet]
/-- `squeeze_to` makes no call: the hash is an opcode, not a precompile. -/
theorem sqI_quiet (tm w : Nat) (r : RegionName) (i : Nat) : QuietL (squeezeI tm w r i) := by
  simp [squeezeI, QuietL, ACode.Quiet]
/-- `transcript_init` makes no call. -/
theorem tiI_quiet (tm : Nat) : QuietL (tiI tm) := by simp [tiI, QuietL, ACode.Quiet]

/-- The read of one point makes no call. -/
theorem g1Read_quiet (pre note : List Trivia) (dst : PExpr) (wk : Option String) (r : RegionName)
    (t a : Nat) : Quiet (g1ReadPC pre note dst wk r t a) := by
  have := g1I_quiet
  simp only [g1ReadPC]
  cases wk <;> quiet

/-- The loop that reads points makes no call. -/
theorem g1Loop_quiet (pre : List Trivia) (wk : String) (r : RegionName) (note : List Trivia)
    (n t0 a0 : Nat) : (g1LoopPC pre wk r note n t0 a0).toACode.Quiet := by
  have := g1Read_quiet
  simp only [g1LoopPC]
  quiet

/-- A squeeze makes no call. -/
theorem sqCall_quiet (a : PExpr) (tm w ic : Nat) (rc : RegionName) :
    (sqCallPC a tm w ic rc).toACode.Quiet := by
  have := sqI_quiet
  simp only [sqCallPC]
  quiet

/-- The loop that reads scalars makes no call. -/
theorem frLoop_quiet (chk : List Trivia) (spill : Bool) (n t0 e0 : Nat) (ev : RegionName) :
    (frLoopPC chk spill n t0 e0 ev).toACode.Quiet := by
  have := cwI_quiet
  simp only [frLoopPC, frBodyPC]
  cases spill <;> quiet

/-- The user phases make no call, whatever their number and sizes. -/
theorem phases_quiet (p : TranscriptPlan) :
    ∀ (us : List UserPhase) (k tw a : Nat), Quiet (phasesPC p k tw a us)
  | [], _, _, _ => quiet_nil
  | u :: us, k, tw, a => by
      have := phases_quiet p us
      have := g1Loop_quiet
      have := sqCall_quiet
      simp only [phasesPC, advLoopPC, userSqPC]
      quiet

/-- The lookups' reads make no call. -/
theorem lookups_quiet : ∀ (ns : List Nat) (i tw h z : Nat), Quiet (lookupsPC i tw h z ns)
  | [], _, _, _, _ => quiet_nil
  | n :: ns, i, tw, h, z => by
      have := lookups_quiet ns
      have := g1Loop_quiet
      have := g1Read_quiet
      simp only [lookupsPC]
      quiet

/-- **The transcript makes no precompile call.** -/
theorem tr_quiet (p : TranscriptPlan) : Quiet (transcriptPC p) := by
  have := phases_quiet p
  have := lookups_quiet
  have := g1Loop_quiet
  have := g1Read_quiet
  have := sqCall_quiet
  have := frLoop_quiet
  have := cwI_quiet
  have := tiI_quiet
  have := g1I_quiet
  simp only [transcriptPC, namedSqPC, headPC, idAbsorbPC, instBlockPC, proofCursorPC, x3MaskPC,
    closePC]
  quiet

end Midfall.Proofs.Coverage
