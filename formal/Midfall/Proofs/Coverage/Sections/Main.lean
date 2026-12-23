import Midfall.Gen.Assemble
import Midfall.Proofs.Lowering.Assemble
import Midfall.Proofs.Lowering.Block
import Midfall.Proofs.Coverage.Sections.Slots
import Midfall.Proofs.MainParts

/-!
# Midfall.Proofs.Coverage.Sections.Main: from the sections to the last stage of the generator

## Purpose
The composition of the coverage proof, with nothing left open in it: if each section of the main
block is accepted from the lower bound at the cut before it and ends above the bound at the cut
after it (`SectionsOk`), then the check accepts the whole block from the state the assembler
starts it in (`main_accepted`); and if every condition of the last stage holds, the stage returns
a contract (`recordsAgree_ok`, `assembleParts_ok`, `assemble_ok`). The conditions that hold for
every plan are proved here, so that what is left is exactly the list in `docs/COVERAGE.md` §4.
Layer: coverage (SPEC §3, §11).

## Main definitions
* `entryS`, `preKeyS`: the states before the layout guard and before the key section.
* `Sec`: the code of each section of a main plan.
* `SectionsOk C M`: one acceptance triple per section. `SitesOk M`: one count of precompile calls
  per section.

## Main statements
* `partsCode_sections`: the main code is the sections, in order.
* `main_accepted`: **the sections' triples give the check of the block.**
* `main_sites`: the sections' counts give the numbering of the block.
* `table_small`, `table_window`: the two conditions on the regions, from the order of the map.
* `head_ok`, `startsWithLayoutGuard_parts`: the first block and the layout guard, for every plan.
* `recordsAgree_ok`, `assembleParts_ok`, `assemble_ok`: **the stage returns a contract.**

## Proof strategy
`Acc.append` along the list of sections; the tests of the stage are taken in its order, each one a
hypothesis or a fact proved above.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
The sections' triples and counts themselves (`docs/COVERAGE.md` §3), and the
conditions on the planner's records (`docs/COVERAGE.md` §4).

## References
`Midfall/Gen/Assemble.lean`; `Midfall/Gen/Main.lean` (`MainPlan.parts`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Spec
open Midfall.Proofs.Lowering (sitesL_append need_ok)

/-! ### The states before the first cut -/

/-- **The state the assembler starts the main block in** (`assembleParts`): the two variables of
    `verifyProof`, every slot meaningful except solc's window, the key's and the tables'. -/
def entryS (L : Layout) (mode : LayoutMode) : SState :=
  { ns := ["vk", "shell_selector"], K := [], D := L.entryD 0x80 (lowBase mode), clean := true,
    flags := [] }

/-- **The lower bound before the key section**: `r` is known, and the slots are those of the
    start (the key section tests the free-memory pointer, which is not in `persD`). -/
def preKeyS (L : Layout) (mode : LayoutMode) : SState :=
  { ns := baseNames, K := [("r", BitVec.ofNat 256 frMod)], D := L.entryD 0x80 (lowBase mode),
    clean := true, flags := [] }

/-! ### The sections -/

/-- **The code of each section of a main plan**, in the order of `MainPlan.parts`. -/
structure Sec where
  /-- The layout guard (nothing in the pin layout). -/
  guard : List ACode
  /-- `r` and `success`. -/
  rs : List ACode
  /-- The key's check and load, and the checks on the calldata. -/
  key : List ACode
  /-- The accumulator's early check (nothing without an accumulator). -/
  acc : List ACode
  /-- The transcript. -/
  tr : List ACode
  /-- The Lagrange evaluations and the instance evaluation. -/
  lag : List ACode
  /-- The quotient section, whichever way the quotient is computed. -/
  quot : List ACode
  /-- The linearization. -/
  lin : List ACode
  /-- The multi-open. -/
  opening : List ACode
  /-- The final pairing. -/
  pairing : List ACode
  /-- The return. -/
  fin : List ACode

/-- The sections of the plan `M`. -/
def sec (M : MainPlan) : Sec where
  guard := toACodeL (guardPC M.mode)
  rs := toACodeL rAndSuccessPC
  key := [(vkLoadPC M.key).toACode]
  acc := toACodeL M.accPart
  tr := toACodeL (transcriptPC M.transcript)
  lag := toACodeL (lagrangePC M.lagrange M.lagrangeSite)
  quot := [M.quotient.code.toACode]
  lin := [(linearizationPC M.lin).toACode]
  opening := [(M.opening.openingPC M.openingSite M.fEval.sets.length
    (fEvalBodyPC M.fEval M.openingSite)).toACode]
  pairing := toACodeL (finalPairingPC M.pairing M.acc.isSome M.pairingSite)
  fin := toACodeL (finalPC M.pairing.lowMptr)

/-- **The main code is the sections, in order.** -/
theorem partsCode_sections (M : MainPlan) : partsCode M.parts =
    (sec M).guard ++ ((sec M).rs ++ ((sec M).key ++ ((sec M).acc ++ ((sec M).tr ++ ((sec M).lag ++
      ((sec M).quot ++ ((sec M).lin ++ ((sec M).opening ++ ((sec M).pairing ++
        (sec M).fin))))))))) := by
  rw [mainCode_eq]
  simp only [sec, List.singleton_append]

/-- **One acceptance triple per section**, between the lower bounds at the cuts
    (`docs/COVERAGE.md` §2). `t` is the scope after the transcript. The return has no normal end,
    so the bound after it says nothing. -/
structure SectionsOk (C : Ctx) (M : MainPlan) : Prop where
  /-- The layout guard changes nothing. -/
  guard : Acc C none (entryS C.L M.mode) (sec M).guard (entryS C.L M.mode)
  /-- `r` and `success`. -/
  rs : Acc C none (entryS C.L M.mode) (sec M).rs (preKeyS C.L M.mode)
  /-- The key section loads the payload and fills `data`. -/
  key : Acc C none (preKeyS C.L M.mode) (sec M).key (cutS C.L baseNames false true)
  /-- The accumulator's early check keeps the cut. -/
  acc : Acc C none (cutS C.L baseNames false true) (sec M).acc (cutS C.L baseNames false true)
  /-- The transcript declares the walk cursors. -/
  tr : Acc C none (cutS C.L baseNames false true) (sec M).tr
    (cutS C.L (tNames M.transcript) false true)
  /-- The Lagrange section keeps the cut. -/
  lag : Acc C none (cutS C.L (tNames M.transcript) false true) (sec M).lag
    (cutS C.L (tNames M.transcript) false true)
  /-- The quotient block leaves the selector sums. -/
  quot : Acc C none (cutS C.L (tNames M.transcript) false true) (sec M).quot
    (cutS C.L (tNames M.transcript) true true)
  /-- The linearization reads them. -/
  lin : Acc C none (cutS C.L (tNames M.transcript) true true) (sec M).lin
    (cutS C.L (tNames M.transcript) true true)
  /-- The multi-open ends with `success` untested. -/
  opening : Acc C none (cutS C.L (tNames M.transcript) true true) (sec M).opening
    (cutS C.L (tNames M.transcript) false false)
  /-- The final pairing tests `success`. -/
  pairing : Acc C none (cutS C.L (tNames M.transcript) false false) (sec M).pairing
    (cutS C.L (tNames M.transcript) false true)
  /-- The return. -/
  fin : Acc C none (cutS C.L (tNames M.transcript) false true) (sec M).fin
    (cutS C.L (tNames M.transcript) false true)

/-- **The sections' triples give the check of the block**: the check accepts the main code from
    the state the assembler starts it in. Reading guide:
    * Hypothesis: one triple per section (`SectionsOk`), for the context `C`.
    * It does not say that the triples hold: each section has its own file. -/
theorem main_accepted {C : Ctx} {M : MainPlan} (h : SectionsOk C M) :
    ∃ R, checkL C none (entryS C.L M.mode) 0 (partsCode M.parts) = .ok R := by
  rw [partsCode_sections]
  have := h.guard.append <| h.rs.append <| h.key.append <| h.acc.append <| h.tr.append <|
    h.lag.append <| h.quot.append <| h.lin.append <| h.opening.append <| h.pairing.append h.fin
  obtain ⟨R, hR, -⟩ := this _ (SLe.refl _ _)
  exact ⟨R, hR⟩

/-! ### The numbering of the precompile calls -/

/-- **One count of precompile calls per section**: the accumulator's check makes the calls before
    `lagrangeSite`, the Lagrange section those before `openingSite`, the multi-open those before
    `pairingSite`, the pairing some, and the other sections none. -/
structure SitesOk (M : MainPlan) : Prop where
  /-- The key section makes no call. -/
  key : ∀ n, sitesL (sec M).key n = some n
  /-- The accumulator's check. -/
  acc : sitesL (sec M).acc 0 = some M.lagrangeSite
  /-- The transcript makes no call. -/
  tr : ∀ n, sitesL (sec M).tr n = some n
  /-- The Lagrange section. -/
  lag : sitesL (sec M).lag M.lagrangeSite = some M.openingSite
  /-- The quotient block makes no call. -/
  quot : ∀ n, sitesL (sec M).quot n = some n
  /-- The linearization makes no call. -/
  lin : ∀ n, sitesL (sec M).lin n = some n
  /-- The multi-open. -/
  opening : sitesL (sec M).opening M.openingSite = some M.pairingSite
  /-- The final pairing's calls are numbered in order. -/
  pairing : (sitesL (sec M).pairing M.pairingSite).isSome = true

/-- **The sections' counts give the numbering of the block**: the precompile calls of the main
    code are numbered `0, 1, …` in program order. The guard, `r` and `success`, and the return
    make no call, for every plan. -/
theorem main_sites {M : MainPlan} (h : SitesOk M) :
    (sitesL (partsCode M.parts) 0).isSome = true := by
  have hg : sitesL (sec M).guard 0 = some 0 := by
    simp only [sec]; cases M.mode <;> rfl
  have hf : ∀ n, sitesL (sec M).fin n = some n := fun n => rfl
  have hp := h.pairing
  rw [Option.isSome_iff_exists] at hp
  obtain ⟨k, hk⟩ := hp
  rw [partsCode_sections]
  simp only [sitesL_append, hg, h.key, h.acc, h.tr, h.lag, h.quot, h.lin, h.opening, hk, hf,
    Option.bind_some, Option.isSome_some, show ∀ n, sitesL (sec M).rs n = some n from fun _ => rfl]

/-! ### The conditions of the stage that hold for every plan -/

/-- **Every region ends below `2^32`** when the regions are in order and the last ends below
    `2^32`. The one size condition of the layout. -/
theorem table_small (m : MainMap) (hm : m.ok = true) (ht : m.top < 2 ^ 32) :
    m.table.all (fun q => decide (q.2.base + 32 * q.2.words < 2 ^ 32)) = true := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, -⟩ := (MainMap.ok_iff m).mp hm
  simp only [MainMap.table, List.all_append, List.all_cons, List.all_nil, List.all_map,
    Function.comp_def, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ => ?_⟩ <;> omega

/-- **No region meets solc's window** `[0x80, lowBase mode)` when the regions are in order and the
    lowest starts at the layout's base: all but the free-memory pointer's are above it. -/
theorem table_window (m : MainMap) (mode : LayoutMode) (hm : m.ok = true)
    (hl : lowBase mode ≤ m.low) :
    m.table.all (fun q => decide (lowBase mode ≤ q.2.base ∨ q.2.base + 32 * q.2.words ≤ 0x80)) =
      true := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, -⟩ := (MainMap.ok_iff m).mp hm
  simp only [MainMap.table, List.all_append, List.all_cons, List.all_nil, List.all_map,
    Function.comp_def, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ => ?_⟩ <;> omega

/-- **The first block is accepted** whatever the layout, the helpers and the position it reads:
    it reads the calldata only. -/
theorem head_ok (C : Ctx) (D : DSet) (n : Nat) :
    ∃ R, checkL C none { ns := ["shell_selector"], K := [], D := D, clean := true, flags := [] } 0
      (toACodeL (abiGuardPC n)) = .ok R :=
  by
  rw [abiGuardPC_toACode]
  simp [checkL, ACode.check, AExpr.ok, AExpr.stat, atE, bindE, exitBlock, joinO]

/-- **In the raised layout the main code starts with the layout guard**, for every plan. -/
theorem startsWithLayoutGuard_parts (M : MainPlan) (h : M.mode = .raised) :
    startsWithLayoutGuard (lowBase .raised) (partsCode M.parts) = true := by
  rw [partsCode_sections]
  simp only [sec, h]
  rfl

/-- **The fixed tables are among the map's eight**, when there are at most eight point sets: a
    table is named by its set's position. -/
theorem tabs_names {M : MainPlan} (h : M.opening.sets.length ≤ 8) :
    ∀ t ∈ M.tabs, ∃ s < 8, t.1 = evalTab s := by
  intro t ht
  simp only [MainPlan.tabs, OpeningSchedule.tabs, List.mem_filterMap, Prod.exists] at ht
  obtain ⟨P, s, hm, he⟩ := ht
  have hs := (List.mem_zipIdx hm).2.1
  split at he
  · cases he; exact ⟨s, by omega, rfl⟩
  · cases he

/-! ### The stage returns a contract -/

/-- Going on after a test that holds. -/
theorem need_true {α : Type} {b : Bool} (why : String) (f : Unit → Except GenError α)
    (h : b = true) : (need b why >>= f) = f () := by
  subst h; rfl

/-- **The test of the records passes**, from its conditions one by one. Hypotheses, in the order
    of the stage: the layout modes agree (`hmode`); the shell's values fit (`hS`); no trace and no
    gas checkpoint (`htr`); the key contract's words fill its sections (`hK`); the regions of
    memory do not overlap (`hm`, for a plan by `QuotientOf.map_ok`); the opening's tables fit
    (`hwf`); the calldata positions are the canonical ones (`habi`, `hni`); the two texts read back
    as their code (`htext`). -/
theorem recordsAgree_ok {mode : LayoutMode} {M : MainPlan} {S : ShellPlan} {K : KeyPlan}
    {lines : List SolLine} (hmode : M.mode = S.layout.mode ∧ S.layout.mode = mode)
    (hS : S.ok = true) (htr : S.trace = false ∧ S.gasCheckpoints = false)
    (hK : ∃ k, KeyPlan.of K.name K.words K.quotientConsts K.quotientProgram K.fixedComms
      K.permutationComms = .ok k)
    (hm : S.layout.mainMap.ok = true) (hwf : M.opening.wf = true) (habi : M.key.AbiOk)
    (hni : M.key.numInstanceC = S.layout.numInstanceCptr)
    (htext : textOk S (partsCst M.parts) K = true) :
    recordsAgree mode M S K lines = .ok () := by
  obtain ⟨k, hk⟩ := hK
  unfold recordsAgree
  rw [need_true _ _ (decide_eq_true hmode), need_true _ _ hS,
    need_true _ _ (by simp [htr.1, htr.2])]
  simp only [hk]
  rw [need_true _ _ hm, need_true _ _ hwf, need_true _ _ (decide_eq_true habi),
    need_true _ _ (beq_iff_eq.mpr hni)]
  simp [need, htext]

/-- **The general part returns a contract**, from its conditions. Hypotheses: every region ends
    below `2^32` (`hsmall`); none meets solc's window (`hwin`); the first block is the argument
    guard (`hhead`); in the raised layout the main code starts with the layout guard (`hguard`);
    the precompile calls are numbered in order (`hsites`); the check accepts the main code
    (`hmain`), in the context the stage builds. -/
theorem assembleParts_ok {mode : LayoutMode} {p : Parts} {n : Nat}
    (hsmall : p.table.all (fun q => decide (q.2.base + 32 * q.2.words < 2 ^ 32)) = true)
    (hwin : p.table.all (fun q =>
      decide (lowBase mode ≤ q.2.base ∨ q.2.base + 32 * q.2.words ≤ 0x80)) = true)
    (hhead : p.headCode = toACodeL (abiGuardPC n))
    (hguard : mode = .raised → startsWithLayoutGuard (lowBase .raised) (partsCode p.main) = true)
    (hsites : (sitesL (partsCode p.main) 0).isSome = true)
    (hmain : ∃ R, checkL ⟨Layout.ofRegions p.table (some ⟨.vk, "vk", p.payload⟩) hsmall p.tabs,
        partsFns p.main⟩ none
      (entryS (Layout.ofRegions p.table (some ⟨.vk, "vk", p.payload⟩) hsmall p.tabs) mode) 0
      (partsCode p.main) = .ok R) :
    ∃ A, assembleParts mode p = .ok A := by
  obtain ⟨R, hR⟩ := hmain
  obtain ⟨R0, hR0⟩ := head_ok ⟨Layout.ofRegions p.table (some ⟨.vk, "vk", p.payload⟩) hsmall
    p.tabs, partsFns p.main⟩ ((Layout.ofRegions p.table (some ⟨.vk, "vk", p.payload⟩) hsmall
    p.tabs).entryD 0 0) n
  have hg : (mode != .raised || startsWithLayoutGuard (lowBase .raised) (partsCode p.main)) =
      true := by
    cases mode
    · rfl
    · simpa using hguard rfl
  unfold assembleParts
  rw [dite_eq_left_of_eq_true (eq_true hsmall)]
  simp only [entryS] at hR
  simp only [hhead, need_true _ _ hwin, need_true _ _ (show isOneGuard (toACodeL (abiGuardPC n)) =
    true from rfl), need_true _ _ (show decide (sitesL (toACodeL (abiGuardPC n)) 0 = some 0) = true
    from rfl), hR0, hR, needAccepted, need_true _ _ hg, need_true _ _ hsites]
  exact ⟨_, rfl⟩

/-- **The last stage returns a contract**, from the conditions on the records and the two facts
    about the main block. Reading guide:
    * Hypotheses: `hrec`, the test of the records passes (`recordsAgree_ok`); `hm`, the regions of
      memory do not overlap; `htop`, memory ends below `2^32`; `hsets`, at most eight point sets,
      the number of table names of the map; `hsites`, the calls are numbered in order
      (`main_sites`); `hmain`, the check accepts the main code in any context of the stage's shape
      (`main_accepted`), whose read-only region is the payload of the key contract `K`.
    * Everything else the stage tests is proved here for every plan.
    * Used by the coverage theorem, with the records of `Plan.build`. -/
theorem assemble_ok {I : GenInput} {M : MainPlan} {S : ShellPlan} {K : KeyPlan}
    (hrec : recordsAgree I.render.layout M S K (shellLines S (partsCst M.parts)) = .ok ())
    (hm : S.layout.mainMap.ok = true) (htop : S.layout.traceMptr < 2 ^ 32)
    (hsets : M.opening.sets.length ≤ 8)
    (hsites : (sitesL (partsCode M.parts) 0).isSome = true)
    (hmain : ∀ L : Layout, IsMain L S.layout.mainMap → L.tabs = M.tabs →
      L.rom = some ⟨.vk, "vk", (K.runtime.drop 1).toArray⟩ →
      ∃ R, checkL ⟨L, partsFns M.parts⟩ none (entryS L M.mode) 0 (partsCode M.parts) = .ok R) :
    ∃ A, assemble I M S K = .ok A := by
  have hmode : M.mode = S.layout.mode ∧ S.layout.mode = I.render.layout := by
    unfold recordsAgree at hrec
    exact of_decide_eq_true (need_ok hrec).1
  have hsmall := table_small _ hm htop
  unfold assemble
  simp only [hrec]
  refine assembleParts_ok (n := S.layout.numInstanceCptr) hsmall
    (table_window _ _ hm (by rw [← hmode.2]; exact Nat.le_refl _)) rfl
    (fun hr => startsWithLayoutGuard_parts M (by rw [hmode.1, hmode.2, hr])) hsites ?_
  have := hmain _ (isMain_ofRegions _ (K.runtime.drop 1).toArray hsmall M.tabs
    (tabs_names hsets)) rfl rfl
  rwa [hmode.1, hmode.2] at this

end Midfall.Proofs.Coverage
