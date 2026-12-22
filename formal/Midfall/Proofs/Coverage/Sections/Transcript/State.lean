import Midfall.Proofs.Coverage.Cursor
import Midfall.Proofs.Coverage.Ext
import Midfall.Proofs.Coverage.Helpers
import Midfall.Proofs.Coverage.Sections.Lin

/-!
# Midfall.Proofs.Coverage.Sections.Transcript.State: the state while the transcript is absorbed

## Purpose
The transcript section keeps two cursors: `buf_len`, the end of what is absorbed in the buffer, and
`proof_cptr`, the position in the proof. The check must know both, since the lengths of the hashed
runs are literals in the annotations. This file has the slots of the section as a function of the
number `w` of absorbed words, and one rule for each statement that moves `w`. Layer: coverage
(SPEC §3, §11).

## Main definitions
* `trD L w`: the slots that outlive a block, and `w` words of the buffer.
* `kle`: the tactic for goals "these known values are known after the statement".

## Main statements
* `trD_tr`, `trD_sq`, `trD_data`: what an absorb, a squeeze and a store in `data` do to the slots.
* `ti_low`, `cw_low`, `g1_low`, `sq_low`: the four helper calls of the transcript.
* `store_data`, `store_tr`, `copy_data`, `guard_low`: the other statements.
* `Acc1.cursorLow`: **a cursor loop from the triples of its body**, for every section.

## Proof strategy
Slots: a word that outlives a block is above the buffer (`persD_off_tr`), so writes in the buffer
do not touch it; the rest is arithmetic of word numbers. Calls: one evaluation of the check at a
symbolic `w`, the erased body compared with the declared one by reflexivity. The loop: `Acc1.forN`,
whose condition is evaluated by `lt_eval_ofNat`.

## Assumptions
`m.ok = true`, and in each rule the signature of the called helper in the table.

## Not covered
The meaning of the calls (`Midfall.Proofs.Algebra`).

## References
`Midfall/Ir/Blocks/Transcript/Reads.lean`, `Absorb.lean`; `Midfall/Ir/Helpers.lean`;
`docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

/-- `kle` closes a goal `KLe K K'` (the known values of `K` are known in `K'`) between two lists
    with literal heads: it looks up one name in both lists and compares by cases. -/
scoped macro "kle" : tactic => `(tactic| (intro y v hy
                                          simp only [look_kset, look_cons, look_nil, AExpr.stat,
                                            Op2.eval] at hy ⊢
                                          grind))

variable {C : Ctx} {m : MainMap} {fs : Option (List String)}

/-! ### The slots -/

/-- **The slots while the transcript is absorbed**: those that outlive a block (`persD`) and the
    first `w` words of the transcript's buffer. -/
def trD (L : Layout) (w : Nat) : DSet := (persD L false).write L "tr" 0 w

section slots
variable {L : Layout}

/-- The transcript's buffer is the region from the low base to the key's payload. -/
theorem tr_region (h : IsMain L m) : L.region "tr" = ⟨m.low, (m.vk - m.low) / 32⟩ :=
  h.low _ (by decide)

/-- A slot that outlives a block is above the transcript's buffer. -/
theorem persD_off_tr (h : IsMain L m) (hm : m.ok = true) {q : RegionName} {j : Nat}
    (hq : (persD L false).has L q j = true) :
    (L.region "tr").base + 32 * (L.region "tr").words ≤ (L.region q).base + 32 * j := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hm
  have hb := L.bounded "tr"
  rcases persD_elim false hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hs, _⟩ | ha
  · simp only [tr_region h, h.dat]; omega
  · simp only [tr_region h, h.vk]; omega
  · cases hs
  · simp only [Layout.addr] at ha; omega

/-- **An absorb**: writing `k` words after the first `w` gives the slots for `w + k` words. -/
theorem trD_tr (h : IsMain L m) (hm : m.ok = true) {w k : Nat}
    (hw : w + k ≤ (L.region "tr").words) :
    DLe L (trD L (w + k)) ((trD L w).write L "tr" w k) := by
  intro q j hq
  simp only [trD, DSet.has_write_iff] at hq ⊢
  rcases hq with ⟨rfl, _, hj⟩ | ⟨hp, _⟩
  · by_cases hjw : w ≤ j
    · exact Or.inl ⟨rfl, hjw, by omega⟩
    · exact Or.inr ⟨Or.inl ⟨rfl, by omega, by omega⟩, by omega⟩
  · have := persD_off_tr h hm hp
    exact Or.inr ⟨Or.inr ⟨hp, by omega⟩, by omega⟩

/-- **A squeeze** writes word 0 (the digest becomes the seed of the next run): one word is left. -/
theorem trD_sq (h : IsMain L m) (hm : m.ok = true) {w : Nat}
    (hw : w ≤ (L.region "tr").words) :
    DLe L (trD L 1) ((trD L w).write L "tr" 0 1) := by
  intro q j hq
  simp only [trD, DSet.has_write_iff] at hq ⊢
  rcases hq with ⟨rfl, _, hj⟩ | ⟨hp, _⟩
  · exact Or.inl ⟨rfl, by omega, by omega⟩
  · have := persD_off_tr h hm hp
    exact Or.inr ⟨Or.inr ⟨hp, by omega⟩, by omega⟩

/-- Writing in `data` takes no slot away. -/
theorem trD_data (h : IsMain L m) (hm : m.ok = true) {w i k : Nat}
    (hw : w ≤ (L.region "tr").words) (hi : i + k ≤ (L.region "data").words) :
    DLe L (trD L w) ((trD L w).write L "data" i k) := by
  intro q j hq
  have hz := h.zone hm
  have hlow : (L.region "tr").base + 32 * (L.region "tr").words ≤ (L.region "vk").base := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hm
    simp only [tr_region h, h.vk]; omega
  rw [DSet.has_write_iff]
  by_cases hin : q = "data" ∧ i ≤ j ∧ j < i + k
  · exact Or.inl hin
  · refine Or.inr ⟨hq, ?_⟩
    simp only [trD, DSet.has_write_iff] at hq ⊢
    rcases hq with ⟨rfl, _, hj⟩ | ⟨hp, _⟩
    · omega
    · have hb := L.bounded "data"
      rcases persD_elim false hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hs, _⟩ | ha
      · simp only [true_and, not_and] at hin; omega
      · omega
      · cases hs
      · simp only [Layout.addr] at ha; omega

/-- Before the first absorb the slots are those that outlive a block. -/
theorem trD_zero : DLe L (trD L 0) (persD L false) := by
  intro q j hq
  simp only [trD, DSet.has_write_iff] at hq
  rcases hq with ⟨_, _, hj⟩ | ⟨hp, _⟩
  · omega
  · exact hp

/-- The slots that outlive a block are there at every point of the transcript. -/
theorem persD_trD (h : IsMain L m) (hm : m.ok = true) {w : Nat}
    (hw : w ≤ (L.region "tr").words) : DLe L (persD L false) (trD L w) := by
  intro q j hp
  have := persD_off_tr h hm hp
  simp only [trD, DSet.has_write_iff]
  exact Or.inr ⟨hp, by omega⟩

/-- The absorbed words are written. -/
theorem trD_has {w i : Nat} (hi : i < w) : (trD L w).has L "tr" i = true := by
  simp only [trD, DSet.has_write_iff, true_and]; exact Or.inl (by omega)

/-- Every word of `data` counts as written (the key section zeroes the region). -/
theorem trD_has_data (h : IsMain L m) (hm : m.ok = true) {w i : Nat}
    (hw : w ≤ (L.region "tr").words) (hi : i < (L.region "data").words) :
    (trD L w).has L "data" i = true := persD_trD h hm hw _ _ (persD_data h hm false hi)

end slots

/-! ### Statements -/

/-- A literal other than 0 is not a flag expression. -/
theorem isFlagE_lit {S : SState} {n : Nat} (h : n ≠ 0) : isFlagE S (.lit n) = false := by
  cases n with
  | zero => exact absurd rfl h
  | succ n => rfl

/-- **`let buf_len := transcript_init()`**: the cursor is declared, at the literal address `tm`. -/
theorem ti_low {tm : Nat} (hi : C.F.lookup "transcript_init" = some (transcriptInitPF tm).sig.2)
    (h0 : tm ≠ 0) (hvf : ∀ y, y ≠ "vk" → C.L.varFree y = true)
    {ns : List String} {K : List (String × U256)} {D : DSet} (hb : "buf_len" ∉ ns) :
    Acc1 C fs (lb ns K D) (.call true ["buf_len"] "transcript_init" [] (tiI tm))
      (lb ("buf_len" :: ns) (("buf_len", BitVec.ofNat 256 tm) :: K) D) := by
  have he : YulSemantics.SyntaxEq.stmtsBeq (emitL (tiI tm)) (transcriptInitPF tm).sig.2.body =
    true := stmtsBeq_refl _
  refine Acc1.of_check ⟨⟨some (lb ("buf_len" :: ns) (("buf_len", BitVec.ofNat 256 tm) ::
    K.filter (fun p => decide (p.1 ∉ ["buf_len"]))) D), none⟩, ?_, rfl,
    ⟨rfl, ?_, DLe.refl _ _, FLe.of_bot rfl rfl⟩⟩
  · simp only [ACode.check, hi, he]
    simp [PFn.sig, transcriptInitPF, tiI, checkL, ACode.check, AExpr.ok, AExpr.stat, fnStart,
      known, bindE, atE, exitBlock, exitTo, joinO, Except.map, kset, look_cons, callClean,
      callFlags, retFlags, setFlag, isFlagE_lit h0, noFlagL, ACode.noFlag, paramFlags, hvf, hb]
  · intro y v hy
    have hf : (fun p : String × U256 => decide (p.1 ∉ ["buf_len"])) =
      fun p => decide (p.1 ≠ "buf_len") := by funext p; simp
    rw [look_cons] at hy ⊢
    rw [hf, look_filter_ne]
    split at hy
    · next e => simpa [e] using hy
    · next e => rw [ite_eq_right e, ite_eq_right e]; exact hy

/-- **`buf_len := common_word(buf_len, e)`**: one word is absorbed. `K'` is any list of known values
    that holds after it. -/
theorem cw_low (h : IsMain C.L m) (hm : m.ok = true)
    (hF : C.F.lookup "common_word" = some (commonWordPF 0).sig.2)
    {ns : List String} {K K' : List (String × U256)} {w : Nat} {e : AExpr}
    (hb : "buf_len" ∈ ns) (hK : look K "buf_len" = some (BitVec.ofNat 256 (C.L.addr "tr" w)))
    (he : e.ok C.L (lb ns K (trD C.L w)) = true) (hw : w < (C.L.region "tr").words)
    (hK' : KLe K' (kset K "buf_len" (some (BitVec.ofNat 256 (C.L.addr "tr" (w + 1)))))) :
    Acc1 C fs (lb ns K (trD C.L w))
      (.call false ["buf_len"] "common_word" [av "buf_len", e] (cwI w))
      (lb ns K' (trD C.L (w + 1))) := by
  have hvf : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hro : C.L.isRom "tr" = false := h.isRom (by decide)
  have hb' : YulSemantics.SyntaxEq.stmtsBeq (emitL (cwI w)) (commonWordPF 0).sig.2.body =
    true := stmtsBeq_refl _
  refine Acc1.of_check ⟨⟨some (lb ns (kset K "buf_len"
    (some (BitVec.ofNat 256 (C.L.addr "tr" w) + 32#256))) ((trD C.L w).write C.L "tr" w 1)),
    none⟩, ?_, rfl, ⟨rfl, ?_, trD_tr h hm (by omega), FLe.of_bot rfl rfl⟩⟩
  · simp only [ACode.check, hF, hb']
    simp [PFn.sig, commonWordPF, checkL, ACode.check, cwI, AExpr.ok, AExpr.stat, he, hK, hb,
      slotOk, hw, fnStart, known, bindE, atE, exitBlock, exitTo, joinO, kset, look_cons,
      ksetMany, Except.map, Op2.eval, callClean, callFlags, retFlags, setFlag, isFlagE, noFlagL,
      ACode.noFlag, hvf, hro]
  · rw [addr_succ]; exact hK'

/-- **`buf_len := common_uncompressed_g1(buf_len, e)`**: one point, four words, is absorbed. -/
theorem g1_low (h : IsMain C.L m) (hm : m.ok = true)
    (hF : C.F.lookup "common_uncompressed_g1" = some (g1PF 0).sig.2)
    {ns : List String} {K K' : List (String × U256)} {w : Nat} {e : AExpr}
    (hb : "buf_len" ∈ ns) (hK : look K "buf_len" = some (BitVec.ofNat 256 (C.L.addr "tr" w)))
    (he : e.ok C.L (lb ns K (trD C.L w)) = true) (hw : w + 4 ≤ (C.L.region "tr").words)
    (hK' : KLe K' (kset K "buf_len" (some (BitVec.ofNat 256 (C.L.addr "tr" (w + 4)))))) :
    Acc1 C fs (lb ns K (trD C.L w))
      (.call false ["buf_len"] "common_uncompressed_g1" [av "buf_len", e] (g1I w))
      (lb ns K' (trD C.L (w + 4))) := by
  have hvf : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hro : C.L.isRom "tr" = false := h.isRom (by decide)
  have hb' : YulSemantics.SyntaxEq.stmtsBeq (emitL (g1I w)) (g1PF 0).sig.2.body = true :=
    stmtsBeq_refl _
  refine Acc1.of_check ⟨⟨some (lb ns (kset K "buf_len"
    (some (BitVec.ofNat 256 (C.L.addr "tr" w) + 0x80))) ((trD C.L w).write C.L "tr" w 4)),
    none⟩, ?_, rfl, ⟨rfl, ?_, trD_tr h hm hw, FLe.of_bot rfl rfl⟩⟩
  · simp only [ACode.check, hF, hb']
    simp [he, PFn.sig, g1PF]
    generalize e.stat K = o
    cases o <;>
    simp [g1I, checkL, ACode.check, AExpr.ok, AExpr.stat, hK, hb, fnStart, known, kset, look_cons,
      bindE, atE, exitBlock, exitTo, joinO, Except.map, Op2.eval, rangeI, hw, ksetMany, callClean,
      callFlags, retFlags, setFlag, isFlagE, skipClean, skipS, noFlagL, ACode.noFlag, paramFlags,
      ACode.guard, hvf, hro]
  · have : BitVec.ofNat 256 (C.L.addr "tr" w) + 0x80 =
        BitVec.ofNat 256 (C.L.addr "tr" (w + 4)) := by
      rw [show (0x80 : U256) = BitVec.ofNat 256 128 from rfl, BitVec.ofNat_add_ofNat]
      simp only [Layout.addr]; congr 1
    rw [this]; exact hK'

/-- **`buf_len := squeeze_to(buf_len, a)`**: the `w` absorbed words are hashed, the challenge is
    stored in `data[ic]`, whose address is the value of `a`, and one word is left in the buffer. -/
theorem sq_low (h : IsMain C.L m) (hm : m.ok = true)
    (hF : C.F.lookup "squeeze_to" = some (squeezePF m.low 0 "data" 0).sig.2)
    {ns : List String} {K K' : List (String × U256)} {w ic : Nat} {a : AExpr}
    (hb : "buf_len" ∈ ns) (hK : look K "buf_len" = some (BitVec.ofNat 256 (C.L.addr "tr" w)))
    (ha : a.ok C.L (lb ns K (trD C.L w)) = true)
    (hs : a.stat K = some (BitVec.ofNat 256 (C.L.addr "data" ic)))
    (hw : w ≤ (C.L.region "tr").words) (hic : ic < (C.L.region "data").words)
    (hK' : KLe K' (kset K "buf_len" (some (BitVec.ofNat 256 (C.L.addr "tr" 1))))) :
    Acc1 C fs (lb ns K (trD C.L w))
      (.call false ["buf_len"] "squeeze_to" [av "buf_len", a] (squeezeI m.low w "data" ic))
      (lb ns K' (trD C.L 1)) := by
  have hvf : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hro : C.L.isRom "tr" = false := h.isRom (by decide)
  have hrd : C.L.isRom "data" = false := h.isRom (by decide)
  have h1 : 6 ≤ (C.L.region "tr").words := by
    rw [tr_region h]; exact (h.lowWords hm (r := "tr") (by decide)).2
  have hbase : (C.L.region "tr").base = m.low := by rw [tr_region h]
  have hb' : YulSemantics.SyntaxEq.stmtsBeq (emitL (squeezeI m.low w "data" ic))
    (squeezePF m.low 0 "data" 0).sig.2.body = true := stmtsBeq_refl _
  have hK2 : look K "buf_len" = some (BitVec.ofNat 256 (m.low + 32 * w)) := by
    rw [hK]; simp [Layout.addr, hbase]
  have a0 : BitVec.ofNat 256 (C.L.addr "tr" 0) = BitVec.ofNat 256 m.low := by
    simp [Layout.addr, hbase]
  have a1 : BitVec.ofNat 256 (m.low + 32 * w) - BitVec.ofNat 256 m.low =
      BitVec.ofNat 256 (32 * w) := by
    rw [show m.low + 32 * w = 32 * w + m.low by omega, ← BitVec.ofNat_add_ofNat,
      BitVec.add_sub_cancel]
  have s0 : slotOk C.L "tr" 0 = true := by simp [slotOk]; omega
  have s1 : slotOk C.L "data" ic = true := by simp [slotOk, hic]
  have hD : ∀ j < w, (trD C.L w).has C.L "tr" j = true := fun j hj => trD_has hj
  refine Acc1.of_check ⟨⟨some (lb ns (kset K "buf_len"
    (some (BitVec.ofNat 256 m.low + 32#256))) (((trD C.L w).write C.L "tr" 0 1).write C.L
      "data" ic 1)), none⟩, ?_, rfl, ⟨rfl, ?_, ?_, FLe.of_bot rfl rfl⟩⟩
  · simp only [ACode.check, hF, hb']
    simp [PFn.sig, squeezePF, squeezeI, checkL, ACode.check, AExpr.ok, AExpr.stat, fnStart, known,
      kset, look_cons, bindE, atE, exitBlock, exitTo, joinO, Except.map, Op2.eval, ksetMany,
      callClean, callFlags, retFlags, setFlag, isFlagE, noFlagL, ACode.noFlag, paramFlags, hK2,
      a0, a1, s0, s1, hw, eq_true hD, hb, hvf, hro, hrd, ha, hs]
  · rw [← a0, addr_succ]; exact hK'
  · exact (trD_data (k := 1) h hm (by omega) (by omega)).trans
      (DLe.write (trD_sq h hm hw) _ _ _)

/-- A store into `data`. -/
theorem store_data (h : IsMain C.L m) (hm : m.ok = true) {ns : List String}
    {K : List (String × U256)} {w i : Nat} {a e : AExpr}
    (ha : a.ok C.L (lb ns K (trD C.L w)) = true) (he : e.ok C.L (lb ns K (trD C.L w)) = true)
    (hs : a.stat K = some (BitVec.ofNat 256 (C.L.addr "data" i)))
    (hw : w ≤ (C.L.region "tr").words) (hi : i < (C.L.region "data").words) :
    Acc1 C fs (lb ns K (trD C.L w)) (.store a "data" i e) (lb ns K (trD C.L w)) :=
  Acc1.of_check ⟨⟨some (lb ns K ((trD C.L w).write C.L "data" i 1)), none⟩,
    by simp [ACode.check, ha, he, hs, slotOk, hi, h.isRom (q := "data") (by decide)], rfl,
    ⟨rfl, KLe.refl _, trD_data h hm hw (by omega), FLe.of_bot rfl rfl⟩⟩

/-- A store into the transcript's buffer at its end. -/
theorem store_tr (h : IsMain C.L m) (hm : m.ok = true) {ns : List String}
    {K : List (String × U256)} {w : Nat} {a e : AExpr}
    (ha : a.ok C.L (lb ns K (trD C.L w)) = true) (he : e.ok C.L (lb ns K (trD C.L w)) = true)
    (hs : a.stat K = some (BitVec.ofNat 256 (C.L.addr "tr" w)))
    (hw : w < (C.L.region "tr").words) :
    Acc1 C fs (lb ns K (trD C.L w)) (.store a "tr" w e) (lb ns K (trD C.L (w + 1))) :=
  Acc1.of_check ⟨⟨some (lb ns K ((trD C.L w).write C.L "tr" w 1)), none⟩,
    by simp [ACode.check, ha, he, hs, slotOk, hw, h.isRom (q := "tr") (by decide)], rfl,
    ⟨rfl, KLe.refl _, trD_tr h hm (by omega), FLe.of_bot rfl rfl⟩⟩

/-- A copy of calldata into `data`. -/
theorem copy_data (h : IsMain C.L m) (hm : m.ok = true) {ns : List String}
    {K : List (String × U256)} {w i k : Nat} {a e : AExpr}
    (ha : a.ok C.L (lb ns K (trD C.L w)) = true) (he : e.ok C.L (lb ns K (trD C.L w)) = true)
    (hs : a.stat K = some (BitVec.ofNat 256 (C.L.addr "data" i)))
    (hw : w ≤ (C.L.region "tr").words) (hi : i + k ≤ (C.L.region "data").words) :
    Acc1 C fs (lb ns K (trD C.L w)) (.copyCd a "data" i e k) (lb ns K (trD C.L w)) :=
  Acc1.of_check ⟨_, check_copyCd_ok ha he hi (h.isRom (by decide)) hs, rfl,
    ⟨rfl, KLe.refl _, trD_data h hm hw hi, FLe.of_bot rfl rfl⟩⟩

/-- `if c { revert(0, 0) }`, for a condition whose value the check does not know. -/
theorem guard_low {ns : List String} {K : List (String × U256)} {D : DSet} {c : AExpr}
    (hc : c.ok C.L (lb ns K D) = true) (hs : c.stat K = none) :
    Acc1 C fs (lb ns K D) (.guard c) (lb ns K D) :=
  Acc1.of_check ⟨_, check_guard_unknown hc hs, rfl, SLe.skipS _ _ _⟩

/-! ### Cursor loops -/

open YulSemantics.SyntaxEq in
/-- **A cursor loop, from triples**: `n` iterations of `for { let e := add(c, d n) } lt(c, e)`.
    * Statement: if every iteration's body and post block are accepted between the bounds below, the
      loop is accepted from `K 0`, `D 0` to `K n`, `D n`.
    * `K j`, `D j`: known values and slots at the head of iteration `j`; `KU j`: known values
      between body and post block. The end cursor `e` is added to them here.
    * `herase`: all iterations print the same text (the check's own condition). `hK`: the cursor is
      `p + d j`. `hKn`: the bounds name only variables of the scope. `xs`: the body's own variables.
    * Used by the loops of the transcript; it is stated for any region, so it serves the other
      sections. -/
theorem Acc1.cursorLow {ns : List String} {n : Nat} (c e : String) (p d : Nat)
    (K KU : Nat → List (String × U256)) (D : Nat → DSet) (body post : Nat → List ACode)
    (herase : ∀ i, (stmtsBeq (emitL (body i)) (emitL (body 0)) &&
      stmtsBeq (emitL (post i)) (emitL (post 0))) = true)
    (hc : c ∈ ns) (he : e ∉ ns) (hf : C.L.varFree e = true) (hov : p + d * n < 2 ^ 256)
    (hd : 0 < d) (hK : ∀ j, look (K j) c = some (BitVec.ofNat 256 (p + d * j)))
    (hKn : ∀ j, (∀ q ∈ K j, q.1 ∈ ns) ∧ ∀ q ∈ KU j, q.1 ∈ ns)
    (hbody : ∀ j < n, ∃ xs, Acc C fs
      (lb (e :: ns) ((e, BitVec.ofNat 256 (p + d * n)) :: K j) (D j)) (body j)
      (lb (xs ++ e :: ns) ((e, BitVec.ofNat 256 (p + d * n)) :: KU j) (D (j + 1))))
    (hpost : ∀ j < n, Acc C fs
      (lb (e :: ns) ((e, BitVec.ofNat 256 (p + d * n)) :: KU j) (D (j + 1))) (post j)
      (lb (e :: ns) ((e, BitVec.ofNat 256 (p + d * n)) :: K (j + 1)) (D (j + 1)))) :
    Acc1 C fs (lb ns (K 0) (D 0))
      (.forN n [.letE e (.op2 .add (.var c) (.lit (d * n)))] (.op2 .lt (.var c) (.var e)) post
        body) (lb ns (K n) (D n)) := by
  have hce : e ≠ c := fun hh => he (hh ▸ hc)
  have hexit : ∀ (xs : List String) (K0 : List (String × U256)) (D0 : DSet),
      (∀ q ∈ K0, q.1 ∈ ns) → ∃ T', exitTo (e :: ns)
        (lb (xs ++ e :: ns) ((e, BitVec.ofNat 256 (p + d * n)) :: K0) D0) = .ok T' ∧
        SLe C.L (lb (e :: ns) ((e, BitVec.ofNat 256 (p + d * n)) :: K0) D0) T' :=
    fun xs K0 D0 hk => ⟨_, exitTo_cons (xs := xs) rfl, rfl, kle_scopeK (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hk q hq)), DLe.refl _ _, FLe.of_bot rfl rfl⟩
  have hlt : ∀ j ≤ n, (AExpr.op2 .lt (.var c) (.var e)).ok C.L
        (lb (e :: ns) ((e, BitVec.ofNat 256 (p + d * n)) :: K j) (D j)) = true ∧
      (AExpr.op2 .lt (.var c) (.var e)).stat ((e, BitVec.ofNat 256 (p + d * n)) :: K j) =
        some (b2w (decide (j < n))) := by
    intro j hj
    have h1 : p + d * j < 2 ^ 256 := by have := Nat.mul_le_mul_left d hj; omega
    exact ⟨by simp [AExpr.ok, hc], by
      simp [AExpr.stat, look_cons, hce, hK, lt_eval_ofNat _ _ h1 hov, Nat.mul_lt_mul_left hd]⟩
  refine Acc1.weaken (Acc1.forN
    (fun j => lb (e :: ns) ((e, BitVec.ofNat 256 (p + d * n)) :: K j) (D j))
    (fun j => lb (e :: ns) ((e, BitVec.ofNat 256 (p + d * n)) :: KU j) (D (j + 1))) herase ?_
    (fun j hj => ⟨(hlt j (by omega)).1, _, (hlt j (by omega)).2, by simp [hj, b2w]⟩)
    ⟨(hlt n (by omega)).1, by rw [(hlt n (by omega)).2]; simp [b2w]⟩ (fun j hj => ?_)
    (fun j hj => ?_) (exitTo_cons (xs := [e]) rfl)) ?_
  · refine Acc.cons (Acc1.letE_low (by simp [AExpr.ok, hc]) he hf ?_) (Acc.nil (SLe.refl _ _))
    simp only [AExpr.stat, hK, Op2.eval, Nat.mul_zero, Nat.add_zero, BitVec.ofNat_add_ofNat]
    exact kle_front rfl
  · obtain ⟨xs, hb⟩ := hbody j hj
    obtain ⟨T', h1, h2⟩ := hexit xs (KU j) (D (j + 1)) (hKn j).2
    exact Acc1.weaken (Acc1.block hb h1) h2
  · obtain ⟨T', h1, h2⟩ := hexit [] (K (j + 1)) (D (j + 1)) (hKn (j + 1)).1
    exact Acc1.weaken (Acc1.block (hpost j hj) h1) h2
  · refine ⟨rfl, fun y v hy => ?_, DLe.refl _ _, FLe.of_bot rfl rfl⟩
    have hy' := kle_scopeK (hKn n).1 _ _ hy
    rw [look_scopeK] at hy' ⊢
    split at hy'
    · next hmem =>
      rw [ite_eq_left hmem, look_cons, ite_eq_right (fun hh : e = y => he (hh ▸ hmem))]; exact hy'
    · cases hy'

end Midfall.Proofs.Coverage
