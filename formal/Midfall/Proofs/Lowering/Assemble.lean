import Midfall.Gen.Assemble
import Midfall.Gen.Plan.Blocks
import Midfall.Proofs.Lists
import Midfall.Proofs.Lowering.Main
import Midfall.Proofs.Lowering.Shell.ShapeChecks
import Midfall.Proofs.MainParts
import Midfall.Proofs.Text.Main

/-!
# Midfall.Proofs.Lowering.Assemble: what the last stage of the generator gives

## Purpose
The last stage of the generator (`Midfall.Gen.assemble`) runs checks and returns an error when one
fails. This file proves that success gives every fact the lowering theorems use (`GenFacts`), for
any records it is given. With `Midfall.Proofs.Lowering.Main` this is all that is needed to derive
the statements `Lowering`, `FailureMonotone`, `GuardFailsClosed` and `MemorySafe` for a generator
that ends with this stage. Layer: the lowering proofs (SPEC §3, §9, §12).

## Main definitions
None.

## Main statements
* `assembleParts_facts`: success of the general part gives every field of `GenFacts` but the
  decoder's.
* `genFacts_of_assembleParts`: with the decoder's field, for code that starts with the key section.
* `genFacts_of_assemble`: **success of the stage gives `GenFacts`**, with no other hypothesis;
  `genFacts_of_stage`: so for every output of a generator that ends with the stage.
* `endsRet_of_assemble`: the main code of the result ends with a `return`.
* `mainMap_ok`: the memory regions computed from any sizes do not overlap; `planMap_ok`: those of
  a plan.

## Proof strategy
Each condition of the stage is a test that stops with an error when it fails, so success gives them
all, one after the other (`need_ok`, `needAccepted_ok`). Each field of `GenFacts` is one of these
conditions, or holds by construction: the main block is the helper table and the erasure of the code
(`isBlockOf_parts`), and the read-only region holds the payload. The decoder's field comes from
`decoder_of_shape`: the code of `MainPlan.parts` is the layout guard, if there is one, `r`,
`success`, then the key section.

## Assumptions
None.

## Not covered
That the stage succeeds: for the inputs the generator supports, this is the coverage statement
(`docs/SKELETON.md` §9, task C2). That the texts read back as the code (task X3 there).

## References
SPEC §9, §12; `docs/SKELETON.md` §2 and §9, task G1.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open Midfall Midfall.Spec Midfall.Generator Midfall.Ir Midfall.Gen

/-- `isOneGuard` says what it is named after. -/
theorem isOneGuard_spec {p : List ACode} (h : isOneGuard p = true) :
    ∃ c, p = [.ifNZ c [.revert0]] := by
  unfold isOneGuard at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- `startsWithLayoutGuard` says what it is named after. -/
theorem startsWithLayoutGuard_spec {b : Nat} {p : List ACode}
    (h : startsWithLayoutGuard b p = true) :
    ∃ rest, p = .ifNZ (.op2 .gt (.load (.lit 0x40) .fmp 0) (.lit b)) [.revert0] :: rest := by
  unfold startsWithLayoutGuard at h
  split at h
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := of_decide_eq_true h
    exact ⟨_, rfl⟩
  · cases h

/-- A condition that did not stop the stage holds. -/
theorem need_ok {α : Type} {b : Bool} {why : String} {f : Unit → Except GenError α} {a : α}
    (h : (need b why >>= f) = .ok a) : b = true ∧ f () = .ok a := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

/-- A check that did not stop the stage accepted. -/
theorem needAccepted_ok {α : Type} {what : String} {r : Except CErr CRes}
    {f : Unit → Except GenError α} {a : α} (h : (needAccepted what r >>= f) = .ok a) :
    (∃ R, r = .ok R) ∧ f () = .ok a := by
  cases r with
  | error e => cases h
  | ok R => exact ⟨⟨R, rfl⟩, h⟩

/-- **What success of the general part gives.** Reading guide:
    * Statement: if it returns `A` for the layout mode of the input `I`, then `A` satisfies the
      facts about the main block and about the first block, its main code starts with the layout
      guard when the layout is `raised`, and its two codes are those of the parts.
    * Hypothesis: `h`, it succeeded. Nothing is asked of the parts.
    * It does not say: that solc's argument decoder passes when the meaning accepts
      (`genFacts_of_assembleParts`); that the texts print the code.
    * Used by `genFacts_of_assembleParts`. -/
theorem assembleParts_facts {I : GenInput} {p : Parts} {A : Artifacts}
    (h : assembleParts I.render.layout p = .ok A) :
    MainChecked I A ∧ HeadChecked A ∧
    (I.render.layout = .raised → ∃ rest,
      A.code = .ifNZ (.op2 .gt (.load (.lit 0x40) .fmp 0) (.lit (lowBase .raised))) [.revert0]
        :: rest) ∧
    A.headCode = p.headCode ∧ A.code = partsCode p.main := by
  -- Strategy: take the conditions off one by one, in the order of the stage.
  unfold assembleParts at h
  split at h
  swap
  · cases h
  next hsmall =>
  obtain ⟨hfp, h⟩ := need_ok h
  obtain ⟨hguard, h⟩ := need_ok h
  obtain ⟨hs0, h⟩ := need_ok h
  obtain ⟨hhead, h⟩ := needAccepted_ok h
  obtain ⟨hlay, h⟩ := need_ok h
  obtain ⟨hsites, h⟩ := need_ok h
  obtain ⟨hmain, h⟩ := needAccepted_ok h
  cases h
  refine ⟨⟨Text.isBlockOf_parts p.main, hmain, Option.isSome_iff_exists.mp hsites,
    fun a ha hb => ?_, fun ro hr => ?_⟩,
    ⟨rfl, isOneGuard_spec hguard, hhead, of_decide_eq_true hs0⟩, fun hr => ?_, rfl, rfl⟩
  · exact footprint_ofRegions p.table none hsmall 0x80 I.layoutBase hfp a ha hb
  · cases hr; exact ⟨rfl, rfl⟩
  · exact startsWithLayoutGuard_spec (by simpa [hr] using hlay)

/-- **`GenFacts` from the general part, for code that starts as the builders make it.** Reading
    guide:
    * Statement: if the general part returns `A`, then `GenFacts I A`.
    * Hypotheses: `h`, it succeeded; the first block is the builder's head guard (`hhead`); the main
      code is some straight code, the key section's block, and the rest (`hpre`, `hcode`); the
      plan's calldata positions are those of the canonical encoding (`hP`). The last four give the
      decoder's field. `genFacts_of_assemble` proves them for the generator's own records.
    * Used by `genFacts_of_assemble`, and by `Midfall.Examples.ShellRun`. -/
theorem genFacts_of_assembleParts {I : GenInput} {p : Parts} {A : Artifacts}
    (h : assembleParts I.render.layout p = .ok A) (P : VkLoadPlan) (hP : P.AbiOk)
    (hhead : p.headCode = toACodeL (abiGuardPC P.numInstanceC)) {pre rest : List ACode}
    (hpre : pre.all ACode.straight = true)
    (hcode : partsCode p.main = pre ++ (vkLoadPC P).toACode :: rest) : GenFacts I A :=
  have ⟨h1, h2, h3, h4, h5⟩ := assembleParts_facts h
  ⟨h1, h2, h3, fun fmp W Pr H call =>
    decoder_of_shape P hP (h4.trans hhead) hpre (h5.trans hcode) fmp W Pr H call⟩

/-- What stands before the key section in the main block: the layout guard in the raised layout,
    then `r` and `success`. -/
theorem beforeKey_straight (mode : LayoutMode) :
    (toACodeL (guardPC mode ++ rAndSuccessPC)).all ACode.straight = true := by
  cases mode <;> rfl

/-- **The code of a main block starts with the layout guard, if there is one, `r`, `success` and
    the key section**, whatever its plan. -/
theorem partsCode_parts (M : MainPlan) :
    ∃ rest, partsCode M.parts =
      toACodeL (guardPC M.mode ++ rAndSuccessPC) ++ (vkLoadPC M.key).toACode :: rest := by
  have h : toACodeL (guardPC M.mode ++ rAndSuccessPC) =
      toACodeL (guardPC M.mode) ++ toACodeL rAndSuccessPC := by cases M.mode <;> rfl
  rw [Midfall.Proofs.mainCode_eq, h, ← List.append_assoc]
  exact ⟨_, rfl⟩

/-- Success of the test of the records gives the two conditions the decoder's field needs. -/
theorem recordsAgree_abi {mode : LayoutMode} {M : MainPlan} {S : ShellPlan} {K : KeyPlan}
    {ls : List SolLine} (h : recordsAgree mode M S K ls = .ok ()) :
    M.key.AbiOk ∧ M.key.numInstanceC = S.layout.numInstanceCptr := by
  -- Strategy: take the conditions off in order; the key contract's is a `match`.
  unfold recordsAgree at h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  split at h
  · cases h
  obtain ⟨-, h⟩ := need_ok (f := fun _ => _) h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨hP, h⟩ := need_ok h
  obtain ⟨hn, -⟩ := need_ok h
  exact ⟨of_decide_eq_true hP, beq_iff_eq.mp hn⟩

/-- **Success of the last stage gives `GenFacts`.** Reading guide:
    * Statement: for any input `I` and any three records, if the stage returns the contract `A`,
      then `A` has every fact the lowering theorems use: both blocks passed the check, the first is
      one guard, the main block is the erasure of its code with the helpers, the read-only region
      holds the key's payload, no region meets solc's window, and an accepting meaning implies that
      solc's argument decoder passes.
    * Hypothesis: `h`, the stage succeeded. Nothing is asked of the records: how they were computed
      does not matter here.
    * It does not say: that the stage succeeds for some records; that the texts of `A` read back as
      its code; that the pinned hash is the key contract's.
    * Used by the generator's `gen_facts`: a generator that ends with this stage satisfies the
      hypothesis of `lowering_of_facts`, `failureMonotone_of_facts`, `guardFailsClosed_of_facts` and
      `memorySafe_of_facts`. -/
theorem genFacts_of_assemble {I : GenInput} {M : MainPlan} {S : ShellPlan} {K : KeyPlan}
    {A : Artifacts} (h : assemble I M S K = .ok A) : GenFacts I A := by
  -- Strategy: split the stage into its two halves; the first gives the plan's conditions, the
  -- second is the general part, whose code starts with the key section by definition.
  unfold assemble at h
  cases hr : recordsAgree I.render.layout M S K (shellLines S (partsCst M.parts)) with
  | error e => simp only [hr] at h; cases h
  | ok u =>
    simp only [hr] at h
    obtain ⟨hP, hn⟩ := recordsAgree_abi hr
    obtain ⟨rest, hc⟩ := partsCode_parts M
    exact genFacts_of_assembleParts h M.key hP (by rw [hn]; rfl)
      (beforeKey_straight M.mode) hc

/-- **The main code of every contract ends with a `return`**, whatever the records: the last section
    of the block is `Midfall.Ir.finalPC`. Hypothesis: the stage succeeded. Used for
    `MemorySafeDespiteFailures`. -/
theorem endsRet_of_assemble {I : GenInput} {M : MainPlan} {S : ShellPlan} {K : KeyPlan}
    {A : Artifacts} (h : assemble I M S K = .ok A) : EndsRet A.code := by
  unfold assemble at h
  cases hr : recordsAgree I.render.layout M S K (shellLines S (partsCst M.parts)) with
  | error e => simp only [hr] at h; cases h
  | ok u =>
    simp only [hr] at h
    obtain ⟨-, -, -, -, hc⟩ := assembleParts_facts h
    -- The code is the sections one after the other, and the last one is `mstore`, `return`.
    have hf : EndsRet (toACodeL (finalPC M.pairing.lowMptr)) := ⟨[_], _, _, _, rfl⟩
    rw [hc]
    show EndsRet (partsCode M.parts)
    rw [Midfall.Proofs.mainCode_eq]
    -- From the end: the pairing; the opening, the linearization and the quotient, one statement
    -- each; the Lagrange section, the transcript, the accumulator; the key; `r`; the guard.
    exact (((hf.append _).append [_]).append [_]).append [_] |>.append _ |>.append _ |>.append _
      |>.append [_] |>.append _ |>.append _

/-- **A generator that ends with this stage satisfies the hypothesis of the four statements'
    theorems.** Hypothesis `h`: every output of `gen` is a result of the stage, for the same input
    and some records. Used with `lowering_of_facts` and the three theorems after it. -/
theorem genFacts_of_stage {gen : Generator}
    (h : ∀ H I A, gen H I = .ok A → ∃ M S K, assemble I M S K = .ok A) :
    ∀ H I A, gen H I = .ok A → GenFacts I A := fun H I A hg =>
  have ⟨_, _, _, ha⟩ := h H I A hg
  genFacts_of_assemble ha

/-! ### The test of the memory map never stops the stage -/

/-- The maximum of multiples of 32 is one. -/
theorem foldl_max_dvd (l : List Nat) (a : Nat) (ha : 32 ∣ a) (h : ∀ x ∈ l, 32 ∣ x) :
    32 ∣ l.foldl max a := by
  induction l generalizing a with
  | nil => simpa
  | cons b l ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at h
      exact ih _ (by rcases Nat.le_total a b with hab | hab <;> simp [hab, ha, h.1]) h.2

/-- The maximum of a list, rounded up to a multiple of 32, is at least every element, and is a
    multiple of 32. -/
theorem roundUp_max {l : List Nat} {x : Nat} (h : x ∈ l) :
    x ≤ (l.foldl max 0 + 31) / 32 * 32 ∧ (l.foldl max 0 + 31) / 32 * 32 % 32 = 0 := by
  have := (le_foldl_max l 0).2 x h
  omega

/-- **The regions computed from any sizes do not overlap**, if the quotient's state has its two
    words and its scratch has room for the words before it (`quotientGateWords`: 0 with the
    interpreter; the vectors and tables of the direct quotient). This is what the Rust generator
    tests for each circuit (`self.map.validate()`, `layout/memory.rs:1023`), for the regions of
    `MainMap`; here it is proved once. So the test `MainMap.ok` of the stage always passes for a map
    that comes from the planner: its number of state words is two and those of the powers, and its
    stack counts the words before it (`QuotientOf.map_ok`). For the coverage statement. -/
theorem mainMap_ok (p : LayoutPlan) (h : 2 ≤ p.quotientStateWords)
    (hg : p.quotientGateWords ≤ p.quotientStackWords) : p.mainMap.ok = true := by
  -- Strategy: `VK_MPTR` is a maximum of multiples of 32, one of them the end of the final pairing's
  -- frame; the addresses after it are sums; the end of memory is a maximum, rounded up, of a
  -- list with the stack's base in it.
  have hm := fun x hx => (le_foldl_max [p.transcriptEnd, p.pcsLowEnd, p.finalPairingEnd,
    p.low + 32, p.low + p.quotientReturnBytes] 0).2 x hx
  have hvk : p.low + 0x100 ≤ p.vkMptr := by
    have h1 : p.finalPairingEnd ≤ p.vkMptr := hm _ (.tail _ (.tail _ (.head _)))
    have h2 : p.finalPairingEnd = p.low + 0x5a0 := rfl
    omega
  have hlow : 0x80 ≤ p.low ∧ 32 ∣ p.low := by
    unfold LayoutPlan.low
    cases p.mode <;> exact ⟨Nat.le_of_ble_eq_true rfl, Nat.dvd_of_mod_eq_zero rfl⟩
  have hd : 32 ∣ p.vkMptr := by
    refine foldl_max_dvd _ _ (Nat.dvd_zero 32) fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> refine Nat.dvd_add ?_ ?_
    all_goals first
      | exact hlow.2
      | exact Nat.dvd_mul_right ..
      | exact Nat.dvd_of_mod_eq_zero rfl
      | exact Nat.dvd_add hlow.2 (Nat.dvd_of_mod_eq_zero rfl)
  have htop : p.quotientTmp + 32 * p.quotientStateWords +
      max (32 * p.quotientStackWords) modexpBytes ≤ p.traceMptr ∧ p.traceMptr % 32 = 0 := by
    refine roundUp_max (by iterate 15 apply List.mem_cons_of_mem
                           exact List.mem_cons_self)
  obtain ⟨ht1, ht2⟩ := htop
  obtain ⟨n, hn⟩ := hd
  obtain ⟨hl, l, hl'⟩ := hlow
  have hq : p.quotientTmp = 32 * (n + p.payloadWords + p.userChallenges + 220 + p.numEvals +
      4 * p.commitmentG1s + p.numSimpleSelectors) := by
    simp only [LayoutPlan.quotientTmp, LayoutPlan.selectorAccMptr, LayoutPlan.commsBase,
      LayoutPlan.evalsMptr, LayoutPlan.window, LayoutPlan.thetaMptr, LayoutPlan.challengeMptr,
      Window.word, Gen.g1Bytes]
    omega
  have hs : p.selectorAccMptr + 32 * p.numSimpleSelectors = p.quotientTmp := rfl
  have hc : p.challengeMptr = p.vkMptr + 32 * p.payloadWords := rfl
  unfold MainMap.ok LayoutPlan.mainMap
  rw [Bool.and_eq_true, decide_eq_true_eq]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
  omega

/-- **The regions of a plan do not overlap**, if the words of the quotient's gates are part of its
    scratch. `QuotientOf.gate_le` proves this for the plans that the generator returns. -/
theorem planMap_ok {p : Plan} (h : p.quotient.gate ≤ p.quotient.stack) :
    p.layout.mainMap.ok = true :=
  mainMap_ok p.layout (Nat.le_add_right 2 _) h

end Midfall.Proofs.Lowering
