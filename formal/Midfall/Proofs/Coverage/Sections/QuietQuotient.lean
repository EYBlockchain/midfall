import Midfall.Gen.Plan.Direct.Parts
import Midfall.Proofs.Coverage.Sections.Quiet

/-!
# Midfall.Proofs.Coverage.Sections.QuietQuotient: the quotient makes no precompile call

## Purpose
The quotient block evaluates field expressions only: `addmod`, `mulmod`, loads and stores. So it
makes no precompile call, whatever the circuit. The interpreter's part of this is
`Midfall.Proofs.Coverage.Qvm.iter_sites`, under the condition that the generated bodies of the
native arms make none. This file proves the condition for the bodies that the planner generates (the
gates printed inline or as native arms, the permutation argument, the lookups, the trash
arguments), and then the statement for the whole section. The bodies of the three families are also
those of functions of the direct quotient, so these functions make no call either.
Layer: coverage (SPEC §3, §6).

## Main definitions
* `QParts.Quiet`: the generated parts of a quotient block make no call.

## Main statements
* `parts_quiet`: **the parts that the planner generates make no call**, for all its arguments.
* `families_quiet`: **the functions of the families in the direct quotient make no call.**
* `quot_sites`: the count of the calls goes through a quotient block whose parts make none.

## Proof strategy
One lemma for each builder of `Midfall/Ir/Blocks/Quotient`, by the rules of `Quiet`, for both ways
to add up the identities. The steps of an
expression (`QStep`) are the only place with a helper call, of `q_pow5` or `q_limb7`, whose bodies
are fixed.

## Assumptions
None.

## Not covered
What the parts compute (`Midfall.Proofs.Algebra`), and that they are accepted (tasks Q1 to Q8).

## References
`Midfall/Gen/Plan/Quotient/Parts.lean` (`partsOf`); `docs/COVERAGE.md` §3; for the
direct quotient PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Proofs.Lowering

/-! ### Expressions and folds -/

/-- **A step of an expression makes no call**: it is one `let`, at most with a call of a helper
    that is arithmetic only. -/
theorem step_quiet (D : Nat) (m : MainMap) (G : Folding) (q : QStep) :
    (q.toPCode D (G.pow5PF m)).toACode.Quiet := by
  cases q <;> simp [QStep.toPCode, PCode.toACode, ACode.Quiet]
  · cases G <;> simp [Folding.pow5PF, qPow5PF, qPow5DirectPF] <;> quiet
  · rename_i w _ _ _ _ _ _ _ _
    cases w <;> simp [qLimb7PF] <;> quiet

/-- The fold into the main accumulator makes no call. -/
theorem mainFold_quiet (m : MainMap) (v : PExpr) : Quiet (mainFoldPC m v) := by
  simp only [mainFoldPC, advancePC]; quiet

/-- The fold of an identity makes no call, for both ways to add the identities up. -/
theorem familyFold_quiet (m : MainMap) (G : Folding) (s : FoldSite) (v : String) :
    Quiet (familyFoldPC m G s v) := by
  cases G
  · exact mainFold_quiet m _
  · simp only [familyFoldPC]; quiet

/-- An identity of a gate makes no call. -/
theorem ident_quiet (m : MainMap) (i : QIdent) : Quiet (identPC m i) := by
  have := fun D q => step_quiet D m .horner q
  simp only [Folding.pow5PF] at this
  have := mainFold_quiet
  simp only [identPC, identEvalPC]
  cases i.target <;> simp only [selFoldPC, advancePC] <;> quiet

/-- A trash argument makes no call. -/
theorem trashTerm_quiet (m : MainMap) (G : Folding) (t : QTrash) :
    (trashTermPC m G t).toACode.Quiet := by
  have := step_quiet
  have := familyFold_quiet
  simp only [trashTermPC]
  quiet

/-- The block of the trash arguments makes no call. -/
theorem trash_quiet (m : MainMap) (G : Folding) (tau : Nat) (ts : List QTrash) :
    (trashPC m G tau ts).toACode.Quiet := by
  have := trashTerm_quiet
  simp only [trashPC]
  quiet

/-! ### The permutation argument -/

/-- The copy of a table of evaluations makes no call. -/
theorem copyRuns_quiet (d : Nat) (dst : String) (k0 : Nat) (pfx : String) :
    ∀ (fuel k : Nat) (es : List CopyEntry), Quiet (copyRunsPC d dst k0 pfx fuel k es)
  | 0, _, _ => quiet_nil
  | _ + 1, _, [] => quiet_nil
  | fuel + 1, k, e :: es => by
      have := copyRuns_quiet d dst k0 pfx fuel
      simp only [copyRunsPC, copyRunPC, cloopPC]
      split <;> quiet

/-- **The body of the permutation argument makes no call.** -/
theorem perm_quiet (P : NativePlan) (p : PermPlan) : Quiet (permBodyPC P p) := by
  have := copyRuns_quiet
  have := familyFold_quiet
  simp only [permBodyPC, permHeadPC, permTablesPC, permBoundaryPC, permContPC, permSetsPC,
    permColPC, cloopPC, foldPC]
  quiet

/-! ### The lookups -/

/-- The lines of a scope make no call. -/
theorem code_quiet (P : NativePlan) (n : Names) : Quiet (n.code P) := by
  have := step_quiet
  simp only [Names.code, NativePlan.steps]
  quiet

/-- The inputs of a chunk, one by one, make no call. -/
theorem inputList_quiet (P : NativePlan) : ∀ (es : List (List NExpr)) (i : Nat) (n : Names),
    Quiet (inputListPC P i es n)
  | [], _, _ => quiet_nil
  | e :: es, i, n => by
      have := step_quiet
      simp only [inputListPC, NativePlan.steps, quiet_append, quiet_map, quiet_cons]
      exact ⟨fun _ _ => this _ _ _ _, trivial, inputList_quiet P es _ _⟩

/-- The inputs of a chunk make no call, with a shared prefix or without. -/
theorem inputs_quiet (P : NativePlan) (es : List (List NExpr)) : Quiet (inputsPC P es) := by
  have := inputList_quiet P
  have := code_quiet P
  simp only [inputsPC]
  split
  · simp only [sharedPrefixPC, cloopPC]; quiet
  · quiet

/-- The identity of a chunk makes no call. -/
theorem lkChunk_quiet (P : NativePlan) (M : Nat) (es : List (List NExpr)) (h : EvalWord)
    (j : Nat) : (lkChunkPC P M es h j).toACode.Quiet := by
  have := inputs_quiet P
  have := code_quiet P
  have := familyFold_quiet
  simp only [lkChunkPC, foldPC, productsPC, cloopPC]
  split <;> quiet

/-- The identity of the accumulator makes no call. -/
theorem lkAcc_quiet (P : NativePlan) (l : LookupPlan) : (lkAccPC P l).toACode.Quiet := by
  have := code_quiet P
  have := familyFold_quiet
  simp only [lkAccPC, foldPC]
  cases l.hs <;> quiet

/-- One lookup makes no call. -/
theorem lookupOne_quiet (P : NativePlan) (M : Nat) (l : LookupPlan) :
    (lookupPC P M l).toACode.Quiet := by
  have := lkChunk_quiet P
  have := lkAcc_quiet P
  have := familyFold_quiet
  simp only [lookupPC, lkBoundaryPC, foldPC]
  quiet

/-- **The body of the lookups makes no call.** -/
theorem lookup_quiet (P : NativePlan) (ls : List LookupPlan) : Quiet (lookupBodyPC P ls) := by
  have := lookupOne_quiet P
  simp only [lookupBodyPC, lookupHeadPC]
  quiet

/-! ### The parts and the block -/

/-- **The generated parts of a quotient block make no precompile call**: the inline gates, the body
    of every native arm, the trash arguments. -/
structure _root_.Midfall.Ir.Qvm.QParts.Quiet (q : QParts) : Prop where
  /-- The inline gates. -/
  inline : Coverage.Quiet q.inline
  /-- The native arms, each one. -/
  native : ∀ k, Coverage.Quiet (q.native k)
  /-- The trash arguments. -/
  trash : Coverage.Quiet q.trash

/-- **The parts that the planner generates make no call**, for all gates, permutation plans, lookup
    plans, trash arguments and addresses. -/
theorem parts_quiet (A : QuotientMap) (inl nat : List QIdent) (perm : PermPlan)
    (ls : List LookupPlan) (ts : List QTrash) (tails : List Nat) :
    (partsOf A inl nat perm ls ts tails).Quiet where
  inline := by
    have := ident_quiet
    simp only [partsOf]; quiet
  native k := by
    have := ident_quiet
    have := perm_quiet
    have := lookup_quiet
    cases k <;> simp only [partsOf]
    · quiet
    · quiet
    · rename_i k; cases nat[k]? <;> simp [*, quiet_nil]
  trash := by
    have := trash_quiet
    simp only [partsOf]; quiet

/-- **The functions of the permutation argument, the lookups and the trash arguments in the direct
    quotient make no precompile call**, for every program and all records. -/
theorem families_quiet {p : ℕ} (D : Direct.Placed p) (perm : PermPlan) (ls : List LookupPlan)
    (ts : List QTrash) : ∀ f ∈ Direct.families D perm ls ts, Quiet f.body := by
  have h1 := perm_quiet
  have h2 := lookup_quiet
  have h3 := trash_quiet
  intro f hf
  have hl : (Direct.leavePC "family").toACode.Quiet := by simp only [Direct.leavePC]; quiet
  simp only [Direct.families, List.mem_append] at hf
  rcases hf with (hf | hf) | hf <;> split at hf <;>
    simp only [List.not_mem_nil, List.mem_singleton] at hf <;> subst hf <;>
    simp only [Direct.familyPF, quiet_cons]
  · exact ⟨hl, h1 _ _⟩
  · exact ⟨hl, h2 _ _⟩
  · exact ⟨hl, h3 _ _ _ _, quiet_nil⟩

/-- **The quotient block makes no precompile call** when its generated parts make none: the count
    goes through it, from any number. The configuration and the program are arbitrary. -/
theorem quot_sites (cfg : QCfg) (prog : List QInstr) (q : QParts) (h : q.Quiet) (n : Nat) :
    (quotientBlockPC cfg prog q).toACode.sites n = some n := by
  have hp : Quiet (qProloguePC cfg (encodeProg prog).length (q.inline.map .flush)) := by
    have := (quiet_flush _).2 h.inline
    simp only [qProloguePC, qRegsPC, qBucketsPC, qPowersPC, qVmRegsPC, quiet_append,
      quiet_prePC, this]
    quiet
  have he : Quiet qEpiloguePC := by simp only [qEpiloguePC]; quiet
  have hs : Quiet (qSuffixPC cfg (encodeProg prog).length (q.trash.map .flush) q.tails
      q.quotEval) := by
    have := (quiet_flush _).2 h.trash
    simp only [qSuffixPC, qFinishPC, qTailsPC, qExpectedPC, quiet_append, quiet_prePC, this]
    quiet
  have hl : ∀ n, (qLoopPC cfg prog fun k => (q.native k).map .flush).toACode.sites n = some n :=
    fun n => loopSites_id _ _ (fun i m => Qvm.iter_sites cfg _ _ _ _
      (fun k n => Quiet.sites ((quiet_flush _).2 (h.native k)) n) ..) (fun _ _ => rfl) _ _ _
  simp only [quotientBlockPC, PCode.toACode, ACode.sites, toACodeL_append, sitesL_append,
    toACodeL, sitesL, Quiet.sites hp, Quiet.sites he, Quiet.sites hs, hl, Option.bind_some]

end Midfall.Proofs.Coverage
