import Midfall.Proofs.Coverage.Sections.Quotient.Wf

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.LookupScratch: tables on the stack, counted loops

## Purpose
The lookup body keeps three tables in the interpreter's stack region and fills one of them from its
last word down. The states of `Frame.lean` know one prefix of the region; this file has states that
know any ranges of it, the loads and stores of a table's words, and one rule for the three kinds of
loop. Layer: coverage (SPEC §3).

## Main definitions
* `Cov ws i`: the word `i` is in one of the ranges `ws`.
* `Ds`: the meaningful slots after the ranges `ws` of the stack region are written.

## Main statements
* `has_ds`: what is meaningful in `Ds`.
* `ds_le`, `ds_store`: more words, one more word.
* `count_ok`: **the rule for a loop with a counter that takes any known values.**
* `tab_load`: a word of a table, at `add(t, shl(5, i))`, can be read. `word_store`: a word of the
  stack region can be written, at any known address.

## Proof strategy
In `Ds` nothing but its own words meets the stack region, because the interpreter's bound kills the
region first; so writes into the region lose nothing, whatever their order. The loop rule is
`Acc1.forN` with the counter's value at each iteration as in `Acc1.cloop`.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
What the code computes: only that the check accepts it (acceptance, not meaning).

## References
`Midfall/Ir/Blocks/Quotient/Lookup.lean` (`lkAt`, `productsPC`); Rust `quotient.rs:1652-1699`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient Midfall.Proofs.Lowering

/-! ### Ranges of the stack region -/

/-- The word `i` is in one of the ranges `ws`, each given by its first word and its length. -/
def Cov (ws : List (Nat × Nat)) (i : Nat) : Prop := ∃ w ∈ ws, w.1 ≤ i ∧ i < w.1 + w.2

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {F : Fns} {S0 : SState}
  {ns : List String} {K : List (String × U256)} {m : MainMap} {ws ws' : List (Nat × Nat)}

variable (L cfg prog) in
/-- **The meaningful slots with the ranges `ws` of the stack region written**: those of the
    interpreter's bound with an empty stack, then the ranges, the first of the list last. -/
def Ds (S0 : SState) : List (Nat × Nat) → DSet
  | [] => Dh L cfg prog S0 0
  | w :: ws => (Ds S0 ws).write L "stack" w.1 w.2

/-- A slot that is meaningful with an empty stack does not meet the stack region. -/
theorem dh_off (h : Fit L cfg prog) {r : RegionName} {i : Nat}
    (hh : (Dh L cfg prog S0 0).has L r i = true) : cfg.nstack = 0 ∨
      (L.region r).base + 32 * i + 32 ≤ (L.region "stack").base ∨
      (L.region "stack").base + 32 * cfg.nstack ≤ (L.region r).base + 32 * i := by
  simp only [Dh, DSet.has_write_iff, DSet.has_kill_iff] at hh
  rw [h.stack] at hh ⊢
  simp only at hh ⊢
  omega

/-- **What is meaningful in `Ds`**: the words of the ranges, and what was meaningful before. -/
theorem has_ds (h : Fit L cfg prog) {r : RegionName} {i : Nat} :
    ∀ {ws : List (Nat × Nat)}, (∀ w ∈ ws, w.1 + w.2 ≤ cfg.nstack) →
    ((Ds L cfg prog S0 ws).has L r i = true ↔
      (r = "stack" ∧ Cov ws i) ∨ (Dh L cfg prog S0 0).has L r i = true)
  | [], _ => by simp [Ds, Cov]
  | w :: ws, hw => by
      have hw0 := hw w List.mem_cons_self
      rw [Ds, DSet.has_write_iff, has_ds h fun v hv => hw v (List.mem_cons_of_mem _ hv)]
      simp only [Cov, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩ | h1, -⟩)
        · exact .inl ⟨h1, .inl h2⟩
        · exact .inl ⟨h1, .inr h2⟩
        · exact .inr h1
      · rintro (⟨rfl, h2 | h2⟩ | h1)
        · exact .inl ⟨rfl, h2⟩
        · by_cases hin : w.1 ≤ i ∧ i < w.1 + w.2
          · exact .inl ⟨rfl, hin⟩
          · exact .inr ⟨.inl ⟨rfl, h2⟩, by omega⟩
        · exact .inr ⟨.inr h1, by have := dh_off h h1; omega⟩

/-- **More words**: if every word of `ws` is one of `ws'`. -/
theorem ds_le (h : Fit L cfg prog) (hw : ∀ w ∈ ws, w.1 + w.2 ≤ cfg.nstack)
    (hw' : ∀ w ∈ ws', w.1 + w.2 ≤ cfg.nstack) (hc : ∀ i, Cov ws i → Cov ws' i) :
    DLe L (Ds L cfg prog S0 ws) (Ds L cfg prog S0 ws') := by
  intro r i hh
  rw [has_ds h hw] at hh
  rw [has_ds h hw']
  exact hh.imp_left fun h => ⟨h.1, hc i h.2⟩

/-- **One more word**: `ws'` has the words of `ws` and the word `i` that is written. -/
theorem ds_store (h : Fit L cfg prog) {i : Nat} (hw : ∀ w ∈ ws, w.1 + w.2 ≤ cfg.nstack)
    (hw' : ∀ w ∈ ws', w.1 + w.2 ≤ cfg.nstack) (hi : i < cfg.nstack)
    (hc : ∀ j, Cov ws' j → j = i ∨ Cov ws j) :
    DLe L (Ds L cfg prog S0 ws') ((Ds L cfg prog S0 ws).write L "stack" i 1) :=
  ds_le (ws' := (i, 1) :: ws) h hw' (fun w hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hi
    · exact hw w hm) fun j hj => by
      rcases hc j hj with rfl | ⟨w, hm, hj⟩
      · exact ⟨_, List.mem_cons_self, Nat.le_refl _, Nat.lt_succ_self _⟩
      · exact ⟨w, List.mem_cons_of_mem _ hm, hj⟩

/-- The prefix of `Dh` is one range. -/
theorem ds_dh (h : Fit L cfg prog) {d : Nat} (hd : d ≤ cfg.nstack) :
    DLe L (Ds L cfg prog S0 [(0, d)]) (Dh L cfg prog S0 d) := by
  intro r i hh
  rw [has_ds h (by simpa using hd)] at hh
  rcases hh with ⟨rfl, w, hw, h1⟩ | hh
  · obtain rfl := List.mem_singleton.mp hw
    exact hasQ_stack S0 d i (by simpa using h1.2)
  · exact dle_le h S0 0 d (Nat.zero_le _) hd r i hh

/-- Forgetting every range. -/
theorem dh_ds (h : Fit L cfg prog) (hw : ∀ w ∈ ws, w.1 + w.2 ≤ cfg.nstack) :
    DLe L (Dh L cfg prog S0 0) (Ds L cfg prog S0 ws) :=
  fun _ _ hh => (has_ds h hw).mpr (.inr hh)

/-! ### A counted loop -/

/-- **The rule for a loop with a counter.** The counter `i` is a new name whose value is `v j`
    before iteration `j`: `h0`, the first value; `hp`, the next one; `hc`, the condition is known,
    and holds for the `n` iterations. The body of iteration `j` (`hb`) keeps the names and known
    values and makes the slots `D (j + 1)` meaningful from `D j`; its text is that of iteration 0
    (`he`). -/
theorem count_ok {C : Ctx} {fs : Option (List String)} {n : Nat} {i : String} {v : Nat → Nat}
    {ie ce pe : AExpr} {body : Nat → List ACode} (D : Nat → DSet) (hS : Around ns K)
    (hi : i ∉ ns) (hf : C.L.varFree i = true)
    (h0 : ie.ok C.L (lb ns K (D 0)) = true ∧ ie.stat K = some (BitVec.ofNat 256 (v 0)))
    (hc : ∀ j ≤ n, ce.ok C.L (lb (i :: ns) ((i, BitVec.ofNat 256 (v j)) :: K) (D j)) = true ∧
      ce.stat ((i, BitVec.ofNat 256 (v j)) :: K) = some (b2w (decide (j < n))))
    (hp : ∀ j < n, pe.ok C.L (lb (i :: ns) ((i, BitVec.ofNat 256 (v j)) :: K) (D (j + 1))) = true ∧
      pe.stat ((i, BitVec.ofNat 256 (v j)) :: K) = some (BitVec.ofNat 256 (v (j + 1))))
    (he : ∀ j, emitL (body j) = emitL (body 0))
    (hb : ∀ j < n, Acc1 C fs (lb (i :: ns) ((i, BitVec.ofNat 256 (v j)) :: K) (D j))
      (.block (body j)) (lb (i :: ns) ((i, BitVec.ofNat 256 (v j)) :: K) (D (j + 1)))) :
    Acc1 C fs (lb ns K (D 0)) (.forN n [.letE i ie] ce (fun _ => [.assign i pe]) body)
      (lb ns K (D n)) := by
  -- Strategy: `Acc1.forN`; the head bound knows the counter; the end drops it.
  have hS' : ∀ w, Around (i :: ns) ((i, w) :: K) := hS.known hi
  refine Acc1.weaken (Acc1.forN
    (fun j => lb (i :: ns) ((i, BitVec.ofNat 256 (v j)) :: K) (D j))
    (fun j => lb (i :: ns) ((i, BitVec.ofNat 256 (v j)) :: K) (D (j + 1))) ?_ ?_ ?_ ?_ hb ?_
    (exitTo_cons (xs := [i]) rfl)) ?_
  · intro j
    rw [he j]
    simp only [stmtsBeq_refl, Bool.and_self]
  · exact Acc.cons (Acc1.letE_known h0.1 h0.2 hi hf) (Acc.nil (SLe.refl _ _))
  · intro j hj
    obtain ⟨h1, h2⟩ := hc j (Nat.le_of_lt hj)
    exact ⟨h1, _, h2, by simp [hj, b2w]⟩
  · obtain ⟨h1, h2⟩ := hc n (Nat.le_refl n)
    exact ⟨h1, by simpa [b2w] using h2⟩
  · intro j hj
    obtain ⟨h1, h2⟩ := hp j hj
    refine Acc1.block_to [] (Acc.cons (Acc1.assign_known h1 h2 List.mem_cons_self hf)
      (Acc.nil (SLe.refl _ _))) rfl rfl rfl rfl (fun p hp => ?_) (DLe.refl _ _)
    refine ⟨((hS' _).keys p hp).1, ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [look_cons]
    · have hne : ¬ i = p.1 := fun e => hi (e ▸ (hS.keys p hp).1)
      simp only [look_cons, hne, ite_false]
      exact (hS.keys p hp).2
  · refine ⟨rfl, fun x w hx => ?_, DLe.refl _ _, .of_bot rfl rfl⟩
    have hx' : x ∈ ns := (hS.keys _ (look_mem hx)).1
    have hxi : i ≠ x := fun e => hi (e ▸ hx')
    simp only [look_scopeK, hx', ite_true, look_cons, hxi, ite_false]
    exact hx

/-! ### The words of a table -/

/-- The address of a table's word, `add(t, shl(5, i))`, is known when the table's address and the
    index are. -/
theorem lkAt_stat {t i : String} {A j : Nat} (ht : look K t = some (BitVec.ofNat 256 A))
    (hi : look K i = some (BitVec.ofNat 256 j)) :
    (lkAt t i).toAExpr.stat K = some (BitVec.ofNat 256 (A + 32 * j)) := by
  simp only [lkAt, PExpr.toAExpr, AExpr.stat, ht, hi, Op2.eval,
    toNat_ofNat_small (show 5 < 2 ^ 32 by decide), bv_shl, bv_add]
  rw [show j * 2 ^ 5 = 32 * j by omega]

/-- It is an accepted expression. -/
theorem lkAt_ok (hS : Around ns K) {t i : String} {a b : U256} {D : DSet}
    (ht : look K t = some a) (hi : look K i = some b) :
    (lkAt t i).toAExpr.ok L (lb ns K D) = true := by
  simp only [lkAt, PExpr.toAExpr, AExpr.ok, decide_eq_true (hS.keys _ (look_mem ht)).1,
    decide_eq_true (hS.keys _ (look_mem hi)).1, Bool.and_self]

/-- **A table's word can be read**: `t` is the address of word `B` of the stack region, `i` is the
    index `j` in the table, and the word `B + j` was written. -/
theorem tab_load (h : Fit L cfg prog) (hm : MapFits cfg prog m) (hS : Around ns K) {t i : String}
    {B j n : Nat} (ht : look K t = some (BitVec.ofNat 256 (m.stack + 32 * B)))
    (hi : look K i = some (BitVec.ofNat 256 j)) (hn : n = B + j)
    (hw : ∀ w ∈ ws, w.1 + w.2 ≤ cfg.nstack) (hc : Cov ws n) :
    (AExpr.load (lkAt t i).toAExpr "stack" n).ok L (lb ns K (Ds L cfg prog S0 ws)) = true := by
  have hD : (Ds L cfg prog S0 ws).has L "stack" n = true := (has_ds h hw).mpr (.inl ⟨rfl, hc⟩)
  have hs : n < (L.region "stack").words := by
    obtain ⟨w, hm, h1⟩ := hc
    rw [h.stack]; exact Nat.lt_of_lt_of_le h1.2 (hw w hm)
  have ha : m.stack + 32 * B + 32 * j = L.addr "stack" n := by
    rw [Layout.addr, h.stack, hm.stack, hn]
    show _ = cfg.stackAddr (qlen prog) + 32 * (B + j)
    omega
  simp only [AExpr.ok, lkAt_ok hS ht hi, lkAt_stat ht hi, slotOk, ha, hD, hs, decide_true,
    Bool.and_self]

/-- **A word of the stack region can be written**, at an address `a` that is known. -/
theorem word_store (h : Fit L cfg prog) (hm : MapFits cfg prog m) {a e : AExpr} {n : Nat}
    (ha : a.ok L (lb ns K (Ds L cfg prog S0 ws)) = true)
    (hs : a.stat K = some (BitVec.ofNat 256 (m.stack + 32 * n)))
    (he : e.ok L (lb ns K (Ds L cfg prog S0 ws)) = true)
    (hw : ∀ w ∈ ws, w.1 + w.2 ≤ cfg.nstack) (hw' : ∀ w ∈ ws', w.1 + w.2 ≤ cfg.nstack)
    (hn : n < cfg.nstack) (hc : ∀ j, Cov ws' j → j = n ∨ Cov ws j) :
    Acc1 (qC L F) none (lb ns K (Ds L cfg prog S0 ws)) (.store a "stack" n e)
      (lb ns K (Ds L cfg prog S0 ws')) :=
  Acc1.store_to ha (by rw [hs, Layout.addr, h.stack, hm.stack]) he
    (by rw [h.stack]; exact hn) h.isRom.2.2.2.2 (ds_store h hw hw' hn hc)

end

end Midfall.Proofs.Coverage.Qvm
