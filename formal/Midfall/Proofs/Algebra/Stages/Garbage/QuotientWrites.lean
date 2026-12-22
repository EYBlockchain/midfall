import Midfall.Gen.Plan.Direct.Parts
import Midfall.Proofs.Algebra.Stages.Garbage.Writes
import Midfall.Proofs.Algebra.Stages.QuotientPlan

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.QuotientWrites: what the quotient's block writes in `data`

## Purpose
The quotient's part of the plan is code of the planner. It has no `return`, and the only word of
`data` that it writes is `QUOTIENT_EVAL_MPTR`. So the block does not write over a point of the proof
before the opening reads it. Layer: algebra (SPEC §10), part 1, group W0 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `quotientParts_only`: the generated parts (gates, permutation, lookups, trash) write no word of
  `data`.
* `families_only`: neither do the functions of the permutation argument, the lookups and the trash
  arguments in the direct quotient.
* `iter_only`: neither does an iteration of the interpreter, whatever its annotations.
* `quotientBlock_only`: the block writes one word of `data`, the one where its result goes.
* `quotOk_of_parts`: **the quotient's part returns not, and writes one word of `data`** (`QuotOk`).

## Proof strategy
One lemma for each builder, computed by `only_in`, in the order of the count of precompile calls
(`Proofs/Coverage/Sections/QuietQuotient.lean`, `Coverage/Blocks/Quotient/Sites.lean`). The set `S`
is arbitrary: a builder whose stores are all to `stack`, `numer`, `sel` or `spow` satisfies `Only S`
for every `S`. The one store to `data` is in `qExpectedPC`. Its index is counted from the
interpreter's base of the region, which `checkMap` compared with the map's.

## Assumptions
None. The program, the configuration and the parts are arbitrary up to the last theorem. The lemmas
on the families hold for both ways to add up their identities.

## Not covered
The other regions: see `QuotOk` (`GarbageCode.lean`) on the bucket that an arm that never runs
names.

## References
`Ir/Blocks/Quotient/*.lean`; `Gen/Plan/Quotient/Parts.lean` (`partsOf`, `checkMap`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Ir Midfall.Ir.Qvm
open Midfall.Spec (GenInput)
open Midfall.Gen (Plan QuotientBlock QuotientSizes)
open Midfall.Gen.Quotient (QuotientMap partsOf)

variable {S : ℕ → Prop}

/-! ### Expressions and folds -/

/-- A step of an expression is one `let`, at most with a call of an arithmetic helper; with either
    definition of `q_pow5`. -/
theorem step_only (F : Folding) (m : MainMap) (D : ℕ) (q : QStep) :
    OnlyIn S (q.toPCode D (F.pow5PF m)).toACode := by
  cases q <;> simp only [QStep.toPCode]
  case pow5 => cases F <;> simp only [Folding.pow5PF, qPow5PF, qPow5DirectPF] <;> only_in
  case limb7 w _ _ _ _ _ _ _ _ => cases w <;> simp only [qLimb7PF] <;> only_in
  all_goals only_in

/-- The fold into the main accumulator. -/
theorem mainFold_only (m : MainMap) (v : PExpr) : Only S (mainFoldPC m v) := by
  simp only [mainFoldPC, advancePC]; only_in

/-- The fold of an identity of a family, for both ways to fold. -/
theorem familyFold_only (m : MainMap) (F : Folding) (s : FoldSite) (v : String) :
    Only S (familyFoldPC m F s v) := by
  cases F <;> simp only [familyFoldPC]
  · exact mainFold_only m _
  · only_in

/-- An identity of a gate. -/
theorem ident_only (m : MainMap) (i : QIdent) : Only S (identPC m i) := by
  have := step_only (S := S) .horner m
  simp only [Folding.pow5PF] at this
  have := mainFold_only (S := S)
  simp only [identPC, identEvalPC]
  cases i.target <;> simp only [selFoldPC, advancePC] <;> only_in

/-- A trash argument. -/
theorem trashTerm_only (m : MainMap) (F : Folding) (t : QTrash) :
    OnlyIn S (trashTermPC m F t).toACode := by
  have := step_only (S := S) F m
  have := familyFold_only (S := S)
  simp only [trashTermPC]
  only_in

/-- The block of the trash arguments. -/
theorem trash_only (m : MainMap) (F : Folding) (tau : ℕ) (ts : List QTrash) :
    OnlyIn S (trashPC m F tau ts).toACode := by
  have := trashTerm_only (S := S) m F
  simp only [trashPC]
  only_in

/-! ### The permutation argument -/

/-- The copy of a table of evaluations. -/
theorem copyRuns_only (d : ℕ) (dst : String) (k0 : ℕ) (pfx : String) :
    ∀ (fuel k : ℕ) (es : List CopyEntry), Only S (copyRunsPC d dst k0 pfx fuel k es)
  | 0, _, _ => only_nil
  | _ + 1, _, [] => only_nil
  | fuel + 1, k, e :: es => by
      have := copyRuns_only d dst k0 pfx fuel
      simp only [copyRunsPC, copyRunPC, cloopPC]
      split <;> only_in

/-- **The body of the permutation argument.** -/
theorem perm_only (P : NativePlan) (p : PermPlan) : Only S (permBodyPC P p) := by
  have := copyRuns_only (S := S)
  have := familyFold_only (S := S)
  simp only [permBodyPC, permHeadPC, permTablesPC, permBoundaryPC, permContPC, permSetsPC,
    permColPC, cloopPC, foldPC]
  only_in

/-! ### The lookups -/

/-- The lines of a scope. -/
theorem code_only (P : NativePlan) (n : Names) : Only S (n.code P) := by
  have := step_only (S := S) P.fold P.toMainMap
  simp only [Names.code, NativePlan.steps]
  only_in

/-- The inputs of a chunk, one by one. -/
theorem inputList_only (P : NativePlan) : ∀ (es : List (List NExpr)) (i : ℕ) (n : Names),
    Only S (inputListPC P i es n)
  | [], _, _ => only_nil
  | e :: es, i, n => by
      have h1 := step_only (S := S) P.fold P.toMainMap
      have h2 := inputList_only P es
      simp only [inputListPC, NativePlan.steps, only_append, only_map, only_cons]
      exact ⟨fun _ _ => h1 _ _, by only_in, h2 _ _⟩

/-- The inputs of a chunk, with a shared prefix or without. -/
theorem inputs_only (P : NativePlan) (es : List (List NExpr)) : Only S (inputsPC P es) := by
  have := inputList_only (S := S) P
  have := code_only (S := S) P
  simp only [inputsPC]
  split
  · simp only [sharedPrefixPC, cloopPC]; only_in
  · only_in

/-- The identity of a chunk. -/
theorem lkChunk_only (P : NativePlan) (M : ℕ) (es : List (List NExpr)) (h : EvalWord)
    (j : ℕ) : OnlyIn S (lkChunkPC P M es h j).toACode := by
  have := inputs_only (S := S) P
  have := code_only (S := S) P
  have := familyFold_only (S := S)
  simp only [lkChunkPC, foldPC, productsPC, cloopPC]
  split <;> only_in

/-- The identity of the accumulator. -/
theorem lkAcc_only (P : NativePlan) (l : LookupPlan) : OnlyIn S (lkAccPC P l).toACode := by
  have := code_only (S := S) P
  have := familyFold_only (S := S)
  simp only [lkAccPC, foldPC]
  cases l.hs <;> only_in

/-- One lookup. -/
theorem lookupOne_only (P : NativePlan) (M : ℕ) (l : LookupPlan) :
    OnlyIn S (lookupPC P M l).toACode := by
  have := lkChunk_only (S := S) P
  have := lkAcc_only (S := S) P
  have := familyFold_only (S := S)
  simp only [lookupPC, lkBoundaryPC, foldPC]
  only_in

/-- **The body of the lookups.** -/
theorem lookup_only (P : NativePlan) (ls : List LookupPlan) : Only S (lookupBodyPC P ls) := by
  have := lookupOne_only (S := S) P
  simp only [lookupBodyPC, lookupHeadPC]
  only_in

/-- **The functions of the families in the direct quotient write no word of `data`**: each call of
    one of them, with its body. For all plans and numbers. With `S := fun _ => False` it says that
    they write no word of `data` at all and have no `return`. -/
theorem families_only {q : ℕ} (D : Midfall.Gen.Direct.Placed q) (perm : PermPlan)
    (ls : List LookupPlan) (ts : List QTrash) :
    ∀ f ∈ Midfall.Gen.Direct.families D perm ls ts,
      OnlyIn S (Midfall.Gen.Direct.callPC f).toACode := by
  have h2 := perm_only (S := S)
  have h3 := lookup_only (S := S)
  have h4 := trash_only (S := S)
  have h5 : OnlyIn S (Midfall.Gen.Direct.leavePC "family").toACode := by
    simp only [Midfall.Gen.Direct.leavePC]; only_in
  have h6 : ∀ (c : ℕ) (g : PFn), OnlyIn S (Midfall.Gen.Direct.callPC g).toACode →
      ∀ f ∈ (if c = 0 then [] else [g]), OnlyIn S (Midfall.Gen.Direct.callPC f).toACode := by
    intro c g hg f hf
    split at hf
    · simp at hf
    · exact List.mem_singleton.1 hf ▸ hg
  simp only [Midfall.Gen.Direct.families, List.forall_mem_append]
  refine ⟨⟨h6 _ _ ?_, h6 _ _ ?_⟩, h6 _ _ ?_⟩ <;>
    simp only [Midfall.Gen.Direct.callPC, Midfall.Gen.Direct.familyPF] <;> only_in

/-- **The parts that the planner generates write no word of `data`**, for all gates, permutation
    plans, lookup plans, trash arguments and addresses. -/
theorem quotientParts_only (A : QuotientMap) (inl nat : List QIdent) (perm : PermPlan)
    (ls : List LookupPlan) (ts : List QTrash) (tails : List ℕ) :
    Only S (partsOf A inl nat perm ls ts tails).inline ∧
      (∀ k, Only S ((partsOf A inl nat perm ls ts tails).native k)) ∧
      Only S (partsOf A inl nat perm ls ts tails).trash := by
  have h1 := ident_only (S := S)
  have h2 := perm_only (S := S)
  have h3 := lookup_only (S := S)
  have h4 := trash_only (S := S)
  refine ⟨?_, fun k => ?_, ?_⟩
  · simp only [partsOf]; only_in
  · cases k <;> simp only [partsOf]
    · only_in
    · only_in
    · rename_i k; cases nat[k]? <;> simp [h1, only_nil]
  · simp only [partsOf]; only_in

/-! ### The interpreter -/

/-- The read of the operands of a record. -/
theorem recRead_only (cfg : QCfg) (ro : Rom) (k : ℕ) (fs : List (String × Fld)) (adv : PExpr) :
    Only S (recReadPC cfg ro k fs adv) := by
  simp only [recReadPC]; only_in

/-- **`modarith7`**: five counted loops, some with a counted loop inside. -/
theorem ma7_only (cfg : QCfg) (len : ℕ) (ro : Rom) (o d : ℕ) (m : MA7) :
    Only S (modarith7PC cfg len ro o d m) := by
  have hr := recRead_only (S := S) cfg ro
  have h1 : OnlyIn S (linGroupPC cfg len ro (m.kLin o) m.lin).toACode := by
    simp only [linGroupPC, term3PC, accAddPC, accToPC, cloopPC]; only_in
  have h2 : OnlyIn S (rowGroupPC cfg len ro (m.kRow o) m.rows).toACode := by
    simp only [rowGroupPC, rowHeadPC, term3PC, accAddPC, accToPC, cloopPC, advPC]; only_in
  have h3 : OnlyIn S (pairGroupPC cfg len ro (m.kPair o) m.pairs).toACode := by
    simp only [pairGroupPC, accAddPC, accToPC, cloopPC, advPC]; only_in
  have h4 : OnlyIn S (memGroupPC cfg len ro (m.kMem o) m.mems).toACode := by
    simp only [memGroupPC, term3PC, accAddPC, accToPC, cloopPC]; only_in
  have h5 : OnlyIn S (prodGroupPC cfg len ro (m.kProd o) m.prods).toACode := by
    simp only [prodGroupPC, prodReadPC, accAddPC, accToPC, cloopPC]; only_in
  simp only [modarith7PC, ma7GroupsPC, ma7PrePC, ma7PostPC, advPC, spillPC]
  only_in

/-- The arm of every opcode, whatever its annotations, when the native bodies write no word of
    `data` but those of `S`. -/
theorem arm_only (cfg : QCfg) (len : ℕ) (ro : Rom) (nb : NK → List PCode)
    (hnb : ∀ k, Only S (nb k)) (a : QAbs) (i : QInstr) (o : ℕ) :
    Only S (qArmPC cfg len ro nb a i o) := by
  have hr := recRead_only (S := S) cfg ro
  have hm := ma7_only (S := S) cfg len ro
  unfold qArmPC
  split <;> try simp only [pushMemU16PC, popPC, negPC, pushConstU8PC, constU8PC, memU16PC,
    addConstMemPC, addProdPC, runPC, runItemPC, lin7PC, lin7PrePC, lin7LoopPC, foldSelectorPC,
    nativePermPC, nativeLookupPC, nativeIdentPC, natResetPC, ptrPC, spillPC, advPC, accToPC,
    accAddPC, term3PC, cloopPC]
  all_goals only_in

/-- **An iteration of the interpreter**, whatever its annotations. -/
theorem iter_only (cfg : QCfg) (len : ℕ) (ro : Rom) (nb : NK → List PCode) (ops : List ℕ)
    (hnb : ∀ k, Only S (nb k)) (a : QAbs) (i : QInstr) :
    Only S (iterPC cfg len ro nb ops a i) := by
  have := arm_only (S := S) cfg len ro nb hnb a i
  simp only [iterPC, fetchPC, advPC]
  only_in

/-! ### The block -/

/-- **The quotient's block writes one word of `data`**: where its result goes, counted from the
    interpreter's base of the region. The configuration, the program and the parts are
    arbitrary. -/
theorem quotientBlock_only (cfg : QCfg) (prog : List QInstr) (q : QParts)
    (hi : Only S q.inline) (hn : ∀ k, Only S (q.native k)) (ht : Only S q.trash)
    (hS : S (dataIx (cfg.dataAddr (encodeProg prog).length) q.quotEval)) :
    OnlyIn S (quotientBlockPC cfg prog q).toACode := by
  have h1 := (only_flush _).2 hi
  have h2 := (only_flush _).2 ht
  have hp : Only S (qProloguePC cfg (encodeProg prog).length (q.inline.map .flush)) := by
    simp only [qProloguePC, qRegsPC, qBucketsPC, qPowersPC, qVmRegsPC, only_append, only_prePC, h1]
    only_in
  have he : Only S qEpiloguePC := by simp only [qEpiloguePC]; only_in
  have hs : Only S (qSuffixPC cfg (encodeProg prog).length (q.trash.map .flush) q.tails
      q.quotEval) := by
    simp only [qSuffixPC, qFinishPC, qTailsPC, qExpectedPC, only_append, only_prePC, h2]
    only_in
  have hl : OnlyIn S (qLoopPC cfg prog fun k => (q.native k).map .flush).toACode := by
    have := fun a i => iter_only (S := S) cfg (encodeProg prog).length (qRom cfg prog)
      (fun k => (q.native k).map .flush) (qOps prog) (fun k => (only_flush _).2 (hn k)) a i
    simp only [qLoopPC]
    only_in
  simp only [quotientBlockPC, PCode.toACode, OnlyIn, toACodeL_only, only_append, only_cons,
    only_nil, hp, he, hs, hl, and_self]

/-- **The quotient's part of the plan returns not, and writes one word of `data`.**

    In words: let `Q'` be what the quotient's planner computed for the plan `p` (`QuotOf`; the steps
    are `D`). Then its block has no `return`, and the only word of the region `data` that it names
    as written is `QUOTIENT_EVAL_MPTR`.

    The planner's success is needed for the address only: `checkMap` compared the interpreter's base
    of `data` with the map's. Used by `garbage_of_linked`, for the hypothesis `QuotOk` of
    `garbage`; `exists_quotOf` gives `QuotOf` from a successful run of the planner. -/
theorem quotOk_of_parts {p : Plan} {Q' : QuotientBlock} {D : QSteps}
    (hq : QuotOf p Q' D) : QuotOk p Q'.section := by
  -- The interpreter counts the words of `data` from the map's address.
  have hb : Q'.cfg.dataAddr (encodeProg Q'.prog).length = p.quotientMap.dataBase := by
    have hA := hq.map
    unfold Midfall.Gen.Quotient.checkMap at hA
    split at hA <;> [cases hA; skip]
    next hf =>
    have h := List.find?_eq_none.1 hf _ (List.mem_cons_self ..)
    rw [Midfall.Proofs.Quotient.toQL_encode hq.prog]
    have h' : Q'.cfg.dataAddr D.program.bytes.length = p.quotientMap.dataBase := by simpa using h
    exact h'
  have hw : OnlyInL (· = slotIx p .quotientEval)
      (toACodeL [quotientBlockPC Q'.cfg Q'.prog Q'.parts]) := by
    obtain ⟨h1, h2, h3⟩ := quotientParts_only (S := (· = slotIx p .quotientEval)) p.quotientMap
      D.inline D.native D.perm D.lookups D.trash D.program.tails
    rw [← hq.parts] at h1 h2 h3
    simp only [toACodeL, OnlyInL, and_true]
    refine quotientBlock_only Q'.cfg Q'.prog Q'.parts h1 h2 h3 ?_
    rw [hb, hq.parts]
    rfl
  exact ⟨hw.retFree, fun _ => hw.writes⟩

end Midfall.Proofs.Algebra.Stages
