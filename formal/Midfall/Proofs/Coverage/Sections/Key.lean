import Midfall.Gen.Plan.Key
import Midfall.Ir.Blocks.AbiShape
import Midfall.Proofs.Lowering.Assemble
import Midfall.Proofs.Payload
import Midfall.Proofs.Coverage.Flags
import Midfall.Proofs.Coverage.Sections.Common

/-!
# Midfall.Proofs.Coverage.Sections.Key: the key section is accepted

## Purpose
The triple of the first section of `verifyProof`'s main block: the check of the key's address, the
load of its payload, and the checks on the key's header and on the calldata (field `key` of
`SectionsOk`). It is the section after which the payload (`vk`) and the words that outlive a block
(`data`) are meaningful, so it is where the cut `cutS baseNames false true` is made. Layer:
coverage (SPEC §3, §11).

## Main definitions
* `headerWordsOf P`: the seven header words the section compares, as pairs (word, value).
* `KeyFacts L m P`: what the section needs of its record, the layout and the memory map.

## Main statements
* `key_ok`: **the key section, from `r` known to the first cut.**
* `KeyFacts.of_plan`: the facts hold for the records of a plan, in a layout whose read-only region
  is the payload of the plan's key contract.

## Proof strategy
1. The load makes every word of `vk` meaningful and touches nothing else (`Acc1.codeCopy`), and at
   entry every word of `data` is (`entryD_has`), so after it the slots are above `persD`.
2. Every later statement is a guard or `success := and(success, …)`: it keeps one bound (`keyT`),
   which knows `r` only and says nothing of flags (`Acc.same`).
3. The reads of the header are read-only reads: the check compares the payload with the value in the
   record, so the payload's words must be the record's (`KeyFacts.head`).
4. The section makes no call, so it ends clean (`Acc.clean`).

For the facts: the payload is the words of `Plan.keyWords`, 32 bytes each
(`Midfall.Proofs.Payload`), and the header is its start.

## Assumptions
`m.ok = true`, `KeyFacts`, and that the layout mode's base is not above the map's lowest scratch.

## Not covered
The positions of the calldata (`VkLoadPlan.AbiOk`): the check of the code does not see them, the
test of the records does (`Midfall.Proofs.Coverage.Sections.Records`).

## References
`Midfall/Ir/Blocks/VkLoad.lean`; `Midfall/Gen/Plan/Key.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

/-! ### The facts -/

/-- **The header words the section compares**, each as the word's position in the payload and the
    value the record has for it (`Midfall.Ir.vkHeaderPC`). -/
def headerWordsOf (P : VkLoadPlan) : List (Nat × Nat) :=
  [(1, P.numInstances), (2, P.k), (7, P.hasAcc), (8, P.accOffset), (9, P.accLimbs),
   (10, P.accBits), (11, P.certHash)]

/-- **What the key section needs** of its record `P`, of the layout `L` and of the memory map
    `m`. -/
structure KeyFacts (L : Layout) (m : MainMap) (P : VkLoadPlan) : Prop where
  /-- `VK_MPTR` is the payload's region (`Plan.keyLoad`, `rfl`). -/
  vk : P.vkA = m.vk
  /-- The payload fills the region (`LayoutPlan.challengeMptr`, `rfl`). -/
  words : m.vk + 32 * P.words = m.dataBase
  /-- The header is in the payload (`vkHeaderWords` is 32). -/
  header : 12 ≤ P.words
  /-- The key contract's payload has that many bytes (`KeyPlan.of`, with `stageParts.payload`). -/
  pay : ∀ ro, L.rom = some ro → ro.bytes.length = 32 * P.words
  /-- The payload's header words are the record's (`Plan.headerWords` and `Plan.keyLoad` have the
      same numbers): the check reads them at generation. -/
  head : ∀ ro, L.rom = some ro → ∀ q ∈ headerWordsOf P,
    ro.wordAt (32 * q.1) = BitVec.ofNat 256 q.2
  /-- A fixed table has fewer than `2^32` words (it fits in memory): so the words killed at entry
      for the tables are words of memory. -/
  tabs : ∀ t ∈ L.tabs, t.2.length < 2 ^ 32

/-! ### Statements that keep a bound -/

/-- **A list of statements each of which keeps the bound `T` keeps it.** -/
theorem Acc.same {C : Ctx} {fs : Option (List String)} {T : SState} : ∀ {cs : List ACode},
    (∀ x ∈ cs, Acc1 C fs T x T) → Acc C fs T cs T
  | [], _ => Acc.nil (SLe.refl _ _)
  | _ :: _, h => Acc.cons (h _ List.mem_cons_self)
      (Acc.same fun y hy => h y (List.mem_cons_of_mem _ hy))

variable {C : Ctx} {m : MainMap}

/-- **At entry a slot is meaningful if its bytes miss the window, the payload and every fixed
    table**: `entryD_has` with the tables' own addresses, for slots above them. -/
theorem entryD_has_of {L : Layout} (h : IsMain L m) (lo hi : Nat) (r : RegionName) (i : Nat)
    (hw : L.addr r i + 32 ≤ lo ∨ hi ≤ L.addr r i)
    (hv : L.addr r i + 32 ≤ m.vk ∨ m.dataBase ≤ L.addr r i)
    (ht : ∀ t ∈ L.tabs, L.addr r i + 32 ≤ L.addr t.1 0 ∨ L.addr t.1 t.2.length ≤ L.addr r i) :
    (L.entryD lo hi).has L r i = true := by
  obtain ⟨pay, hp⟩ := h.rom
  have key : ∀ (ts : List (RegionName × List Nat)) (D : DSet), (∀ t ∈ ts, t ∈ L.tabs) →
      D.has L r i = true →
      (ts.foldl (fun D t => D.kill (L.addr t.1 0) (L.addr t.1 t.2.length)) D).has L r i = true := by
    intro ts
    induction ts with
    | nil => exact fun _ _ hD => hD
    | cons t ts ih =>
        intro D hts hD
        refine ih _ (fun u hu => hts u (List.mem_cons_of_mem _ hu)) ?_
        rw [DSet.has_kill_iff]
        exact ⟨hD, Or.inr (ht t (hts t List.mem_cons_self))⟩
  unfold Layout.entryD
  refine key _ _ (fun _ ht => ht) ?_
  simp only [hp, DSet.has_kill_iff, DSet.has_all, true_and]
  simp only [Layout.addr, h.vk] at hw hv ⊢
  omega

/-- **After the load the slots are above `persD`**: the payload was just written, and `data` is
    meaningful at entry. -/
theorem persD_le_load (h : IsMain C.L m) (hm : m.ok = true) (mode : LayoutMode)
    (hlow : lowBase mode ≤ m.low) (ht : ∀ t ∈ C.L.tabs, t.2.length < 2 ^ 32) :
    DLe C.L (persD C.L false)
      ((C.L.entryD 0x80 (lowBase mode)).write C.L .vk 0 (C.L.region .vk).words) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hm
  intro q j hq
  rw [DSet.has_write_iff]
  rcases persD_elim false hq with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨hs, _⟩ | ha
  · right
    rw [h.dat] at hj
    refine ⟨entryD_has h _ _ _ _ ?_ ?_ ?_, ?_⟩ <;> simp only [Layout.addr, h.dat, h.vk] at hj ⊢ <;>
      omega
  · exact Or.inl ⟨rfl, by omega⟩
  · cases hs
  · right
    have hb := C.L.bounded .vk
    have hb' := hb
    rw [h.vk] at hb'
    dsimp only at hb'
    refine ⟨entryD_has_of h _ _ _ _ (Or.inr (by omega)) (Or.inr (by omega)) fun t htm => Or.inr ?_,
      ?_⟩
    · have h1 := C.L.bounded t.1
      have h2 := ht t htm
      simp only [Layout.addr] at ha ⊢; omega
    · simp only [Layout.addr] at ha; omega

/-- The bound that every statement after the load keeps: the names of the cut, `r` known, the slots
    `D`; nothing about flags. -/
def keyT (D : DSet) : SState :=
  { ns := baseNames, K := [("r", BitVec.ofNat 256 frMod)], D := D, clean := false, flags := [] }

/-- `success := e` keeps the bound, for an `e` that passes the expression check. -/
theorem key_assign (h : IsMain C.L m) (D : DSet) {e : AExpr} (he : e.ok C.L (keyT D) = true) :
    Acc1 C none (keyT D) (.assign "success" e) (keyT D) :=
  Acc1.assign_low he (by simp [keyT, baseNames]) (h.varFree (by decide))
    (KLe.kset_fresh _ (by simp [look_cons]))

/-- A guard with a condition not known at generation keeps the bound. -/
theorem key_guard (D : DSet) {c : AExpr} (hc : c.ok C.L (keyT D) = true)
    (hs : c.stat (keyT D).K = none) : Acc1 C none (keyT D) (.ifNZ c [.revert0]) (keyT D) :=
  Acc1.of_check ⟨_, check_guard_unknown hc hs, rfl, SLe.skipS _ _ _⟩

/-- **A header comparison is accepted**: word `q.1` of the payload is meaningful after the load, and
    it has the value the record says. -/
theorem key_header (h : IsMain C.L m) (P : VkLoadPlan)
    (hP : KeyFacts C.L m P) (D : DSet) (hD : ∀ i < P.words, D.has C.L .vk i = true)
    {q : Nat × Nat} (hq : q ∈ headerWordsOf P) :
    Acc1 C none (keyT D) (headerEqP P q.1 q.2) (keyT D) := by
  refine key_assign h D ?_
  obtain ⟨pay, hro⟩ := h.rom
  have hi : q.1 < 12 := by
    simp only [headerWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hw := hP.words
  have hv := hP.vk
  have h12 := hP.header
  have hb := C.L.bounded .vk
  have hhead := hP.head _ hro q hq
  simp only [h.vk] at hb
  have hn : (P.vkA + 32 * q.1) % 2 ^ 256 = m.vk + 32 * q.1 := by omega
  have hk : AExpr.stat (keyT D).K (al (P.vkA + 32 * q.1)) =
      some (BitVec.ofNat 256 (P.vkA + 32 * q.1)) := rfl
  have hrom : romOk C.L D (BitVec.ofNat 256 (P.vkA + 32 * q.1)) .word q.2 = true := by
    simp only [romOk, hro, h.vk, BitVec.toNat_ofNat, hn, RomOp.len, RomOp.apply,
      Nat.add_sub_cancel_left, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨by decide, by omega⟩, by omega⟩, ?_⟩, ?_⟩, hhead⟩ <;> exact hD _ (by omega)
  simp only [AExpr.ok, hk]
  simp [hrom, keyT, baseNames]

/-- **S3. The key section**: from `r` known to the first cut. Reading guide:
    * Statement: from every state above `preKeyS`, the check accepts the section's block and ends
      above the cut: the payload and `data` are meaningful, `r` is known, no call is untested.
    * Hypotheses: the layout is a main block's (`h`, `hm`); `hlow`, solc's window ends at or below
      the lowest scratch; `KeyFacts`: the payload has the record's length and header.
    * It does not say: anything about the calldata positions, which the check cannot see. -/
theorem key_ok (h : IsMain C.L m) (hm : m.ok = true) (mode : LayoutMode)
    (hlow : lowBase mode ≤ m.low) (P : VkLoadPlan) (hP : KeyFacts C.L m P) :
    Acc C none (preKeyS C.L mode) [(vkLoadPC P).toACode] (cutS C.L baseNames false true) := by
  -- Strategy: (1) the load, from the entry slots `D0` to `D1`; (2) the other statements keep the
  -- bound `keyT D1`; (3) leave the block, and get the clean cut back (`Acc.clean`).
  obtain ⟨pay, hro⟩ := h.rom
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, -⟩ := (MainMap.ok_iff m).mp hm
  have hwd : (C.L.region .vk).words = P.words := by
    have := hP.words
    rw [h.vk]; dsimp only; omega
  let D0 := C.L.entryD 0x80 (lowBase mode)
  let D1 := D0.write C.L .vk 0 P.words
  have hD1 : ∀ i < P.words, D1.has C.L .vk i = true := fun i hi => by
    rw [DSet.has_write_iff]; exact Or.inl ⟨rfl, by omega⟩
  have hvk : ("vk" : String) ∈ baseNames := by simp [baseNames]
  have hcopy : Acc1 C none (keyT D0) (.codeCopy (av "vk") (al P.vkA) P.words) (keyT D1) := by
    have := Acc1.codeCopy (C := C) (fs := none) (S := keyT D0) (a := av "vk") (dst := al P.vkA) hro
      (by simp [AExpr.ok, keyT, hvk]) rfl rfl
      (by simp [AExpr.stat, Layout.addr, h.vk, hP.vk]) (by rw [hwd]; exact hP.pay _ hro)
      (by
        rw [Layout.isTab, List.any_eq_false]
        intro t ht he
        obtain ⟨s, hs, e⟩ := h.tabs t ht
        have h8 := evalTab_mem hs
        rw [← e, of_decide_eq_true he] at h8
        simp at h8)
    rwa [hwd] at this
  have hguard : Acc1 C none (keyT D1) requireSuccessP (keyT D1) :=
    key_guard D1 (by simp [AExpr.ok, keyT, baseNames]) (by simp [AExpr.stat, keyT, look_cons])
  have hhead := fun q hq => key_header h P hP D1 hD1 (q := q) hq
  simp only [headerWordsOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hhead
  have body : Acc C none (keyT D0) (toACodeL (vkKeyPC P.vkA P.words P.codehash) ++
      toACodeL (vkHeaderPC P) ++ toACodeL (vkAbiPC P)) (keyT D1) := by
    rw [vkKeyPC_toACode, vkHeaderPC_toACode, vkAbiPC_toACode, List.append_assoc]
    refine Acc.append (Acc.cons (key_guard D0 (by simp [AExpr.ok, keyT, baseNames])
      (by simp [AExpr.stat])) (Acc.cons hcopy (Acc.nil (SLe.refl _ _)))) ?_
    refine Acc.same fun x hx => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨h1, h2, h7, h8, h9, h10, h11⟩ := hhead
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact hguard
    · exact key_assign h D1 (by simp [AExpr.ok, keyT, baseNames])
    · exact key_assign h D1 (by simp [AExpr.ok, keyT, baseNames])
    · exact key_assign h D1 (by simp [AExpr.ok, keyT, baseNames])
    · exact hguard
  have hexit : exitTo (keyT D0).ns (keyT D1) = .ok (keyT D1) := by
    simp [exitTo, keyT, baseNames]
  have block := Acc1.block body hexit
  have low := (Acc.cons block (Acc.nil (T := keyT (persD C.L false)) ⟨rfl, KLe.refl _,
    by have := persD_le_load h hm mode hlow hP.tabs; rwa [hwd] at this, FLe.refl _⟩))
  rw [vkLoadPC_toACode]
  exact low.clean (by
    rw [vkKeyPC_toACode, vkHeaderPC_toACode, vkAbiPC_toACode]
    simp [noFlagL, ACode.noFlag, headerEqP, requireSuccessP])

/-! ### The facts hold for a plan -/

/-- **A fixed table of a plan fits in memory**: its words are addresses of evaluations that the
    opening stages, and the memory map has room for the longest table. -/
theorem tabs_small (p : Plan) (ht : p.layout.traceMptr < 2 ^ 32) :
    ∀ t ∈ p.opening.tabs, t.2.length < 2 ^ 32 := by
  intro t h
  have h1 : t.2.length ≤ p.layout.qEvalSourceWords :=
    (le_foldl_max _ 0).2 _ (List.mem_map_of_mem h)
  have h2 : p.layout.quotientTmp + 32 * p.layout.qEvalSourceWords ≤ p.layout.traceMptr :=
    (Lowering.roundUp_max (by iterate 16 apply List.mem_cons_of_mem
                              exact List.mem_cons_self)).1
  omega

/-- **The facts of the key section hold for a plan.** Hypotheses:
    * `hK`: `K` is the plan's key contract, with the quotient's part `c`; `hrom`: the layout's
      read-only region is its payload (`stageParts.payload`).
    * `hk`: the plan's `k` is the key's (`ProtocolPlan.ofKey`, `rfl`).
    * `ht`, `htop`: the tables are the opening's, and memory ends below `2^32`. -/
theorem KeyFacts.of_plan (p : Plan) (c : QuotientCode) (codehash : Nat) {K : KeyPlan} {L : Layout}
    (hK : p.keyPlan c = .ok K) (hrom : L.rom = some ⟨.vk, "vk", (K.runtime.drop 1).toArray⟩)
    (hk : p.protocol.k = p.input.vk.domain.k) (ht : L.tabs = p.opening.tabs)
    (htop : p.layout.traceMptr < 2 ^ 32) :
    KeyFacts L p.layout.mainMap (p.keyLoad codehash c.certHash) := by
  obtain ⟨hw, hs, -⟩ := keyPlan_words hK
  have h32 : 32 ≤ p.layout.payloadWords := by
    show 32 ≤ vkHeaderWords + _ + _ + _ + _
    simp only [vkHeaderWords]; omega
  refine ⟨rfl, rfl, (by omega : 12 ≤ p.layout.payloadWords), fun ro hro => ?_,
    fun ro hro q hq => ?_, ht ▸ tabs_small p htop⟩
  · rw [hrom] at hro; cases hro
    rw [Rom.bytes, List.toList_toArray, List.drop_one, payload_length hK]; rfl
  · rw [hrom] at hro; cases hro
    have hv : ∀ i < 12, (Rom.mk .vk "vk" (K.runtime.drop 1).toArray).wordAt (32 * i) =
        BitVec.ofNat 256 ((p.headerWords c.certHash).getD i 0) := by
      intro i hi
      have hl : i < (p.headerWords c.certHash).length := by
        simp only [Plan.headerWords, List.length_append, List.length_cons]; omega
      rw [Rom.wordAt_eq, Rom.bytes, List.toList_toArray,
        runtime_wordAt K (by rw [hw, List.size_toArray]; omega), hw]
      congr 1
      simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Plan.keyWords,
        List.getElem?_append_left, hl]
    simp only [headerWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hv _ (by simp)]
    · rfl
    · show _ = BitVec.ofNat 256 p.protocol.k
      rw [hk]; rfl
    all_goals rfl

end Midfall.Proofs.Coverage
