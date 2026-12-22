import Midfall.Proofs.Coverage.Sections.QuotientPlan.Plan
import Midfall.Proofs.Domain

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.Key: the memory map and the key contract

## Purpose
Two tests of the planner's last steps never fail: the interpreter's regions are where the memory map
has them, and the words of the key contract are as many as its layout says and below `2^256`. Layer:
coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `checkMap_plan`: **the test `checkMap` succeeds.**
* `keyPlan_total`: **`KeyPlan.of` succeeds** on the words of a plan.
* `length_header`, `size_keyRest`: the sizes of the parts of the key.

## Proof strategy
Both sides of `checkMap` are sums of the same sizes. A key passed `keyChecks`, so each commitment
has 128 bytes and each point of the setup 256. A word made of 32 bytes is below `2^256`
(`wordsOf_lt`); `k` is at most 32 (`domainOk_le`).

## Assumptions
`I.ni < 2^256`: the number of public inputs is a word (the supported inputs have at most 172).

## Not covered
The other sizes of the key contract, such as its length as a contract.

## References
`Midfall/Gen/Plan/Quotient/Parts.lean` (`checkMap`), `Midfall/Gen/KeyContract.lean`,
`Midfall/Gen/Plan/Key.lean` (`headerWords`, `keyWords`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2 Midfall.Spec
open Midfall.Proofs.Quotient Midfall.Reference Midfall.Assumptions

/-! ### The sizes of the parts of the key -/

section
variable {I : GenInput} {q : QuotientSizes} {p : Plan} (h : Checked I q p)
include h


/-- **The header of the key has 32 words**: twelve numbers, a point of the first group and two of
    the second. -/
theorem length_header (c : Nat) : (p.headerWords c).length = 32 := by
  obtain ⟨h1, h2⟩ := h.key.srs
  have h3 := size_g2NegEip h2
  simp [Plan.headerWords, wordsOf_length, h.input, h1, h3, g1GeneratorWords]

end

/-! ### The memory map -/

/-- The key after the program: 128 bytes for each fixed and each permutation commitment. -/
theorem size_keyRest {I : GenInput} {q : QuotientSizes} {p : Plan} (h : Checked I q p) (c : Nat) :
    (p.keyRest c).tail.size = 128 * (p.protocol.fixedColumns + p.protocol.permColumns) := by
  have h1 : p.protocol.fixedColumns = I.vk.fixedCommitments.size := by
    rw [h.key.fixed, h.protocol]; rfl
  have h2 : p.protocol.permColumns = I.vk.permutation.commitments.size := by
    rw [h.counts.2.1, h.protocol]; rfl
  rw [Plan.keyRest, h.input, h1, h2, size_flatMap h.key.comSize, Array.size_append]

/-- **The interpreter's memory is where the memory map has it**, once the plan has the sizes of its
    program. `h4`: an interpreter has no words between its powers and its stack (`gate`). -/
theorem checkMap_plan {I : GenInput} {q : QuotientSizes} {p : Plan} (h : Checked I q p)
    {P : Program r} {s : QuotientSizes} (c : Nat)
    (ht : P.tails.length = (selectorCols I.vk.cs).length) (h1 : P.consts.length = s.consts)
    (h2 : P.bytes.length = s.len) (h3 : powerWords P.maxPower = s.powers) (h4 : s.gate = 0) :
    checkMap (interpCfg P (resize p s).quotientMap ((resize p s).keyRest c)) P.bytes.length s
      (resize p s).quotientMap = .ok () := by
  -- Strategy: each region's address is the sum of the words before it on both sides.
  have hh : ((resize p s).headerWords c).length = 32 := length_header h c
  have hb : ((resize p s).keyRest c).tail.size =
      128 * (p.protocol.fixedColumns + p.protocol.permColumns) := size_keyRest h c
  have hsel : p.protocol.selectors.length = (selectorCols I.vk.cs).length := by rw [h.protocol]; rfl
  obtain ⟨m, hm⟩ : ∃ m, (resize p s).layout = m := ⟨_, rfl⟩
  have hpay : m.payloadWords = 32 + s.consts + (s.len + 31) / 32 + 4 * p.protocol.fixedColumns +
    4 * p.protocol.permColumns := by rw [← hm]; rfl
  have hstate : m.quotientStateWords = 2 + s.powers := by rw [← hm]; rfl
  have hstack : m.quotientStackWords = s.stack := by rw [← hm]; rfl
  have hgate : m.quotientGateWords = 0 := by rw [← hm]; exact h4
  have hns : m.numSimpleSelectors = (selectorCols I.vk.cs).length := by rw [← hm, ← hsel]; rfl
  have hge : ∃ k, m.selectorAccMptr = m.challengeMptr + 32 * k := by
    simp only [LayoutPlan.selectorAccMptr, LayoutPlan.commsBase, LayoutPlan.evalsMptr,
      LayoutPlan.window, LayoutPlan.thetaMptr, g1Bytes]
    exact ⟨m.userChallenges + Window.evals.word + m.numEvals + 4 * m.commitmentG1s, by omega⟩
  obtain ⟨k, hk⟩ := hge
  set cfg := interpCfg P (resize p s).quotientMap ((resize p s).keyRest c) with hcfg
  have hbase : cfg.base = m.vkMptr := by rw [← hm]; rfl
  have hdata : cfg.dataAddr P.bytes.length = m.challengeMptr := by
    have hl : cfg.pre.length = 32 + s.consts := by
      change ((((resize p s).headerWords c).map (BitVec.ofNat 256)) ++ P.consts).length = _
      rw [List.length_append, List.length_map, hh, h1]
    have htl : cfg.tail.size = 128 * (p.protocol.fixedColumns + p.protocol.permColumns) := hb
    rw [QCfg.dataAddr, QCfg.nrom, hbase, hl, htl, h2, LayoutPlan.challengeMptr, hpay]
    omega
  have hnd : cfg.ndata = k := by
    change ((resize p s).layout.selectorAccMptr - (resize p s).layout.challengeMptr) / 32 = k
    rw [hm, hk]; omega
  have hs : cfg.selAddr P.bytes.length = m.selectorAccMptr := by
    rw [QCfg.selAddr, hdata, hnd, hk]
  have hn : cfg.numerAddr P.bytes.length = m.quotientTmp := by
    have : cfg.nsel = P.tails.length := rfl
    rw [QCfg.numerAddr, hs, this, ht, LayoutPlan.quotientTmp, hns]
  have hsp : cfg.spowAddr P.bytes.length = m.quotientTmp + 2 * 32 := by
    have : cfg.ngap = 1 := rfl
    rw [QCfg.spowAddr, hn, this]
  have hst : cfg.stackAddr P.bytes.length = m.quotientTmp + 32 * m.quotientStateWords := by
    have : cfg.npow = powerWords P.maxPower := rfl
    rw [QCfg.stackAddr, hsp, this, h3, hstate]; omega
  have htop : m.quotientTmp + 32 * m.quotientStateWords + 32 * s.stack ≤ m.traceMptr := by
    rw [← hstack]
    have h1 := (le_foldl_max [m.low + pairingBytes, m.transcriptEnd, m.pcsLowEnd, m.low + 32,
     m.low + m.quotientReturnBytes, m.finalPairingEnd, m.vkMptr - 8 * 32 + modexpBytes,
     m.challengeMptr, m.thetaMptr, m.window .rotPoints, m.window .g1Identity + g1Bytes,
     m.commsBase, m.selectorAccMptr, m.quotientTmp, m.selectorAccMptr + m.batchInvertBytes,
     m.quotientTmp + 32 * m.quotientStateWords + max (32 * m.quotientStackWords) modexpBytes,
     m.quotientTmp + 32 * m.qEvalSourceWords, m.quotientTmp + msmPairBytes * m.qComTraceTerms,
     m.quotientTmp + msmPairBytes * m.finalMsmTerms, m.selectorAccMptr + m.smokeBytes,
     max m.selectorAccMptr 0x7000 + msmPairBytes * m.accMsmTerms,
     m.pairingBatchStart + (pairingBytes - 2 * g1Bytes + 32)] 0).2
     (m.quotientTmp + 32 * m.quotientStateWords +
        max (32 * m.quotientStackWords) modexpBytes)
     (by simp only [List.mem_cons, true_or, or_true])
    have h2 := le_max_left (32 * m.quotientStackWords) modexpBytes
    unfold LayoutPlan.traceMptr
    dsimp only
    omega
  have hA : (resize p s).quotientMap.toMainMap = m.mainMap := by rw [← hm]; rfl
  unfold checkMap
  rw [hA, hdata, hs, hn, hsp, hst]
  simp [LayoutPlan.mainMap, hgate, htop]

/-! ### The words of the key -/

/-- A word of a string of bytes is a word. -/
theorem wordsOf_lt (b : Bytes) : ∀ w ∈ wordsOf b, w < 2 ^ 256 := by
  intro w hw
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hw
  have : ∀ (l : List Nat) (a n : Nat), a < 256 ^ n →
      l.foldl (fun a j => 256 * a + (b.data.getD (32 * i + j) 0).toNat) a <
        256 ^ (n + l.length) := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons j l ih =>
      intro a n h
      rw [List.foldl_cons, List.length_cons, show n + (l.length + 1) = (n + 1) + l.length by omega]
      refine ih _ _ ?_
      have := (b.data.getD (32 * i + j) 0).toNat_lt
      rw [Nat.pow_succ]; omega
  have := this (List.range 32) 0 0 (by decide)
  rw [List.length_range] at this
  calc _ < 256 ^ (0 + 32) := this
    _ = 2 ^ 256 := by norm_num

/-- **The header's numbers are words.** -/
theorem header_lt {I : GenInput} {q : QuotientSizes} {p : Plan} (h : Checked I q p)
    (hni : I.ni < 2 ^ 256) {c : Nat} (hc : c < 2 ^ 256) : ∀ w ∈ p.headerWords c, w < 2 ^ 256 := by
  have hr : ∀ x : Fr r, x.val < 2 ^ 256 := fun x =>
    (ZMod.val_lt x).trans (by norm_num [r, BLS12_381.scalarFieldSize])
  have hk : I.vk.domain.k < 2 ^ 256 := (domainOk_le h.domain).trans_lt (by norm_num)
  have hacc : ∀ f : AccumulatorEncoding → Nat, (∀ e ∈ I.config.accumulator, f e < 2 ^ 256) →
      (p.input.config.accumulator.map f).getD 0 < 2 ^ 256 := by
    intro f hf
    rw [h.input]
    cases ha : I.config.accumulator with
    | none => simp
    | some e => exact hf e ha
  have hA := h.accumulator
  intro w hw
  rw [Plan.headerWords] at hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ((hw | hw) | hw) | hw
  · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr _
    · rw [Plan.ni, h.input]; exact hni
    · rw [h.input]; exact hk
    · exact hr _
    · exact hr _
    · exact hr _
    · exact hr _
    · exact hacc _ fun e _ => by norm_num
    · exact hacc _ fun e he => by have := (hA e he).2.2.1; omega
    · exact hacc _ fun e he => by rw [(hA e he).1]; norm_num
    · exact hacc _ fun e he => by rw [(hA e he).2.1]; norm_num
    · exact hc
  · have : ∀ w ∈ g1GeneratorWords, w < 2 ^ 256 := by decide
    exact this w hw
  · exact wordsOf_lt _ w hw
  · exact wordsOf_lt _ w hw

/-- **The key contract can be made** when the program has the plan's sizes. -/
theorem keyPlan_total {I : GenInput} {q : QuotientSizes} {p : Plan} (h : Checked I q p)
    (hni : I.ni < 2 ^ 256) {c : QuotientCode} (h1 : c.consts.length = q.consts)
    (h2 : c.program.size = q.len) (h3 : ∀ w ∈ c.consts, w < 2 ^ 256)
    (h4 : c.certHash < 2 ^ 256) : ∃ K, p.keyPlan c = .ok K := by
  have hfix : p.protocol.fixedColumns = I.vk.fixedCommitments.size := by
    rw [h.key.fixed, h.protocol]; rfl
  have hperm : p.protocol.permColumns = I.vk.permutation.commitments.size := by
    rw [h.counts.2.1, h.protocol]; rfl
  have hcom : ∀ l : List Bytes, (∀ c ∈ l, c.size = 128) →
      (l.flatMap wordsOf).length = 4 * l.length := by
    intro l hl
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.flatMap_cons, List.length_append, wordsOf_length, hl c (List.mem_cons_self ..),
        ih fun c hc => hl c (List.mem_cons_of_mem _ hc), List.length_cons]
      omega
  have hlen : (p.keyWords c).length = vkHeaderWords + q.consts + q.programWords +
      4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns := by
    simp only [Plan.keyWords, List.length_append, length_header h, h1, wordsOf_length, h2, h.input]
    rw [hcom _ (fun c hc => h.key.fixedSize c (by simpa using hc)),
      hcom _ (fun c hc => h.key.permSize c (by simpa using hc)),
      Array.length_toList, Array.length_toList, hfix, hperm]
    rfl
  have hlt : ∀ w ∈ p.keyWords c, w < 2 ^ 256 := by
    intro w hw
    simp only [Plan.keyWords, List.mem_append, List.mem_flatMap] at hw
    rcases hw with (((hw | hw) | hw) | ⟨b, -, hw⟩) | ⟨b, -, hw⟩
    · exact header_lt h hni h4 w hw
    · exact h3 w hw
    all_goals exact wordsOf_lt _ w hw
  refine ⟨⟨"Halo2VerifyingKey", (p.keyWords c).toArray, q.consts, q.programWords,
    p.protocol.fixedColumns, p.protocol.permColumns, c.notes⟩, ?_⟩
  have hany : ¬ (p.keyWords c).toArray.any (fun w => decide (w ≥ 2 ^ 256)) = true := by
    simp only [List.any_toArray, List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
    exact fun w hw => by have := hlt w hw; omega
  have hid : ¬ (!solIdent "Halo2VerifyingKey") = true := by decide
  have hs : ¬ (KeyPlan.size ⟨"Halo2VerifyingKey", (p.keyWords c).toArray, q.consts,
      q.programWords, p.protocol.fixedColumns, p.protocol.permColumns, c.notes⟩ ≠
      (p.keyWords c).toArray.size) := by
    rw [List.size_toArray, hlen]; exact fun h => h rfl
  unfold Plan.keyPlan
  simp only [h.quotient, h1, h2, ne_eq, not_true_eq_false, or_self, ite_false]
  change KeyPlan.of _ _ _ _ _ _ _ = _
  unfold KeyPlan.of
  dsimp only
  rw [ite_eq_right hs, ite_eq_right hid, ite_eq_right hany]

end Midfall.Proofs.Coverage.QuotientPlan
