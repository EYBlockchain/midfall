import Midfall.Proofs.Coverage.Blocks.Quotient.Native
import Midfall.Proofs.Coverage.Sections.Lin
import Midfall.Ir.Blocks.Quotient.Steps

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Frame: generated code next to the interpreter

## Purpose
The quotient block has generated lines before, inside and after the interpreter's loop. They all
start in the same kind of state: nothing is spilled, the data words, the powers and the buckets are
meaningful, and the interpreter's stack is free scratch. This file describes that state, and proves
the triples of the statements that all the generated lines share. Layer: coverage (SPEC §3).

## Main definitions
* `GS`: the state of generated code: the names, the known values, and `d` scratch words written.
* `Around`: what the names and the known values around generated code satisfy.
* `MapFits`: the main block's memory map has the regions where the interpreter's configuration has
  them.
* `DataAt`: an address is that of a data word.

## Main statements
* `data_ok`, `stack_ok`, `spow_ok`, `numer_ok`, `sel_ok`: the loads are accepted.
* `Acc1.store_to`: a store of any accepted expression. `stack_put`: into the next scratch word.
* `Acc1.assign_keep`: an assignment to a name without a known value.
* `advance_ok`, `mainFold_ok`, `selFold_ok`: **the folds keep the state.**

## Proof strategy
The slots are those of the bound `Dh` of the interpreter's loop (`Setup.lean`), with the prefix
`stack[0, d)` written. A store to the accumulator or to a bucket keeps them (`dle_rewrite`), a store
to `stack[d]` adds a word (`dle_spill`). Values that code computes are not known to the check, so a
triple only has to say which names are in scope.

## Assumptions
`Fit` and `QPre` (`Setup.lean`): the layout has the interpreter's memory, and the block starts with
the data words, the powers and the buckets meaningful.

## Not covered
The lines themselves: `Steps.lean`, `Perm.lean`, `Lookup.lean`.

## References
`Midfall/Ir/Blocks/Quotient/Steps.lean` (the folds); Rust `src/lowering/quotient.rs` 957-1054,
1277-1286.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

/-! ### The state -/

section
variable (L : Layout) (cfg : QCfg) (prog : List QInstr)

/-- **The state of generated code**: the names `ns`, the known values `K`, and of the memory what
    the interpreter's loop keeps, with the first `d` words of its stack written as scratch. -/
abbrev GS (S0 : SState) (ns : List String) (K : List (String × U256)) (d : Nat) : SState :=
  lb ns K (Dh L cfg prog S0 d)

/-- **The names and the known values around generated code**: the modulus `r`, the challenge `y` and
    the key's address `vk` are bound, and every known value is that of a name in scope. -/
structure Around (ns : List String) (K : List (String × U256)) : Prop where
  /-- The modulus. -/
  hr : "r" ∈ ns
  /-- The batching challenge. -/
  hy : "y" ∈ ns
  /-- The key's address variable. -/
  hvk : "vk" ∈ ns
  /-- The known values. -/
  keys : ∀ p ∈ K, p.1 ∈ ns ∧ look K p.1 = some p.2

/-- **The memory map has the regions where the interpreter has them** (the planner's test
    `checkMap`). -/
structure MapFits (m : MainMap) : Prop where
  /-- The data words. -/
  dat : m.dataBase = cfg.dataAddr (qlen prog)
  /-- The buckets. -/
  sel : m.sel = cfg.selAddr (qlen prog)
  /-- The accumulator. -/
  numer : m.numer = cfg.numerAddr (qlen prog)
  /-- The powers. -/
  spow : m.spow = cfg.spowAddr (qlen prog)
  /-- The scratch. -/
  stack : m.stack = cfg.stackAddr (qlen prog)

/-- **`p` is the address of a data word**: of a word of the region, and not between two words. -/
def DataAt (p : Nat) : Prop :=
  dataIx (cfg.dataAddr (qlen prog)) p < cfg.ndata ∧
    cfg.dataAddr (qlen prog) + 32 * dataIx (cfg.dataAddr (qlen prog)) p = p

instance (p : Nat) : Decidable (DataAt cfg prog p) := by unfold DataAt; infer_instance

end

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {F : Fns} {S0 : SState}
  {ns : List String} {K : List (String × U256)} {d : Nat} {m : MainMap}

/-- One more name, whose value is not known. -/
theorem Around.cons (h : Around ns K) (x : String) : Around (x :: ns) K :=
  ⟨List.mem_cons_of_mem _ h.hr, List.mem_cons_of_mem _ h.hy, List.mem_cons_of_mem _ h.hvk,
    fun p hp => ⟨List.mem_cons_of_mem _ (h.keys p hp).1, (h.keys p hp).2⟩⟩

/-- More names, whose values are not known. -/
theorem Around.append (h : Around ns K) : ∀ xs : List String, Around (xs ++ ns) K
  | [] => h
  | x :: xs => (h.append xs).cons x

/-- A name that is not in scope has no known value. -/
theorem Around.look_none (h : Around ns K) {x : String} (hx : x ∉ ns) : look K x = none := by
  cases e : look K x with
  | none => rfl
  | some v => exact absurd (h.keys _ (look_mem e)).1 hx

/-- **One more name with a known value.** -/
theorem Around.known (h : Around ns K) {x : String} (hx : x ∉ ns) (v : U256) :
    Around (x :: ns) ((x, v) :: K) := by
  refine ⟨List.mem_cons_of_mem _ h.hr, List.mem_cons_of_mem _ h.hy, List.mem_cons_of_mem _ h.hvk,
    fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨List.mem_cons_self, by simp [look_cons]⟩
  · obtain ⟨h1, h2⟩ := h.keys p hp
    exact ⟨List.mem_cons_of_mem _ h1, by
      rw [look_cons, ite_eq_right fun e : x = p.1 => hx (e ▸ h1)]; exact h2⟩

/-! ### Loads -/

/-- **A load from a literal address is accepted** when the address is that of the word and the word
    is meaningful. -/
theorem load_lit_ok {T : SState} {r : RegionName} {i a : Nat} (ha : a = L.addr r i)
    (hs : i < (L.region r).words) (hD : T.D.has L r i = true) :
    (AExpr.load (.lit a) r i).ok L T = true := by
  simp [AExpr.ok, AExpr.stat, slotOk, ha, hs, hD]

/-- A data word can be read. -/
theorem data_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog m) {p : Nat}
    (hp : DataAt cfg prog p) :
    (AExpr.load (.lit p) "data" (dataIx m.dataBase p)).ok L (GS L cfg prog S0 ns K d) = true := by
  rw [hm.dat]
  exact load_lit_ok (by rw [Layout.addr, h.dat]; exact hp.2.symm) (by rw [h.dat]; exact hp.1)
    (hasQ_data h hP d _ hp.1)

/-- A scratch word that was written can be read. -/
theorem stack_ok (h : Fit L cfg prog) (hm : MapFits cfg prog m) {i a : Nat} (hi : i < d)
    (hd : d ≤ cfg.nstack) (ha : a = m.stack + 32 * i) :
    (AExpr.load (.lit a) "stack" i).ok L (GS L cfg prog S0 ns K d) = true :=
  load_lit_ok (by rw [Layout.addr, h.stack, ha, hm.stack])
    (by rw [h.stack]; exact Nat.lt_of_lt_of_le hi hd)
    (hasQ_stack S0 d i hi)

/-- The accumulator can be read. -/
theorem numer_ok (h : Fit L cfg prog) (hm : MapFits cfg prog m) :
    (AExpr.load (.lit m.numer) "numer" 0).ok L (GS L cfg prog S0 ns K d) = true :=
  load_lit_ok (by rw [Layout.addr, h.numer, hm.numer]; rfl) (by rw [h.numer]; exact Nat.one_pos)
    (hasQ_numer h S0 d)

/-! ### Stores -/

/-- **A store of any accepted expression**, at an address the check knows, into a region that code
    may write; `D'` is any set of slots that the write keeps or makes. -/
theorem Acc1.store_to {C : Ctx} {fs : Option (List String)} {D D' : DSet} {r : RegionName}
    {i : Nat} {a e : AExpr} (ha : a.ok C.L (lb ns K D) = true)
    (hs : a.stat K = some (BitVec.ofNat 256 (C.L.addr r i))) (he : e.ok C.L (lb ns K D) = true)
    (hw : i < (C.L.region r).words) (hro : C.L.isRom r = false)
    (hD : DLe C.L D' (D.write C.L r i 1)) :
    Acc1 C fs (lb ns K D) (.store a r i e) (lb ns K D') :=
  Acc1.of_check ⟨⟨some { lb ns K D with D := D.write C.L r i 1 }, none⟩,
    by simp [ACode.check, ha, he, hs, slotOk, hw, hro], rfl,
    ⟨rfl, fun _ _ hx => hx, hD, .of_bot rfl rfl⟩⟩

/-- **`x := e`** for a name whose value is not known before nor after. -/
theorem Acc1.assign_keep {C : Ctx} {fs : Option (List String)} {D : DSet} {x : String} {e : AExpr}
    (he : e.ok C.L (lb ns K D) = true) (hx : x ∈ ns) (hk : look K x = none)
    (hv : C.L.varFree x = true) : Acc1 C fs (lb ns K D) (.assign x e) (lb ns K D) :=
  Acc1.assign_low he hx hv (KLe.kset_fresh _ hk)

/-- A store into the accumulator keeps the state. -/
theorem numer_store (h : Fit L cfg prog) (hm : MapFits cfg prog m) {e : AExpr}
    (he : e.ok L (GS L cfg prog S0 ns K d) = true) :
    Acc1 (qC L F) none (GS L cfg prog S0 ns K d) (.store (.lit m.numer) "numer" 0 e)
      (GS L cfg prog S0 ns K d) :=
  Acc1.store_to rfl (by rw [AExpr.stat, Layout.addr, h.numer, hm.numer]; rfl) he
    (by rw [h.numer]; exact Nat.one_pos) h.isRom.2.2.1 (dle_rewrite h S0 d _ _ (.inr ⟨rfl, rfl⟩))

/-- A store into the next scratch word makes it meaningful. -/
theorem stack_store (h : Fit L cfg prog) (hm : MapFits cfg prog m) {e : AExpr} {a : Nat}
    (he : e.ok L (GS L cfg prog S0 ns K d) = true) (hd : d < cfg.nstack)
    (ha : a = m.stack + 32 * d) :
    Acc1 (qC L F) none (GS L cfg prog S0 ns K d) (.store (.lit a) "stack" d e)
      (GS L cfg prog S0 ns K (d + 1)) :=
  Acc1.store_to rfl (by rw [AExpr.stat, Layout.addr, h.stack, ha, hm.stack]) he
    (by rw [h.stack]; exact hd) h.isRom.2.2.2.2 (dle_spill h S0 d)

/-- **A store into the next scratch word makes it meaningful**, at an address `a` that is known. -/
theorem stack_put (h : Fit L cfg prog) (hm : MapFits cfg prog m) {a e : AExpr}
    (ha : a.ok L (GS L cfg prog S0 ns K d) = true)
    (hs : a.stat K = some (BitVec.ofNat 256 (m.stack + 32 * d)))
    (he : e.ok L (GS L cfg prog S0 ns K d) = true) (hd : d < cfg.nstack) :
    Acc1 (qC L F) none (GS L cfg prog S0 ns K d) (.store a "stack" d e)
      (GS L cfg prog S0 ns K (d + 1)) :=
  Acc1.store_to ha (by rw [hs, Layout.addr, h.stack, hm.stack]) he
    (by rw [h.stack]; exact hd) h.isRom.2.2.2.2 (dle_spill h S0 d)

/-- Forgetting scratch words. -/
theorem gs_le (h : Fit L cfg prog) {d' : Nat} (hd' : d' ≤ d) (hd : d ≤ cfg.nstack) :
    SLe L (GS L cfg prog S0 ns K d') (GS L cfg prog S0 ns K d) :=
  ⟨rfl, fun _ _ hx => hx, dle_le h S0 d' d hd' hd, .of_bot rfl rfl⟩

/-- A power can be read at the address `spow + 32 t`. -/
theorem spow_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog m) {t : Nat}
    (h1 : 1 ≤ t) (ht : t < cfg.npow) :
    (AExpr.load (.op2 .add (.lit m.spow) (.lit (32 * t))) "spow" t).ok L
      (GS L cfg prog S0 ns K d) = true := by
  have hD : (GS L cfg prog S0 ns K d).D.has L "spow" t = true := hasQ_spow h hP d t h1 ht
  have hw : t < (L.region "spow").words := by rw [h.spow]; exact ht
  have ha : m.spow + 32 * t = L.addr "spow" t := by rw [Layout.addr, h.spow, hm.spow]
  simp only [AExpr.ok, stat_add, slotOk, ha, hD, hw, decide_true, Bool.and_self]

/-- A bucket can be read through a variable that holds its address. -/
theorem sel_ok (h : Fit L cfg prog) (hm : MapFits cfg prog m) {x : String} {t : Nat}
    (ht : t < cfg.nsel) (hx : x ∈ ns) (hK : look K x = some (BitVec.ofNat 256 (m.sel + 32 * t))) :
    (AExpr.load (.var x) "sel" t).ok L (GS L cfg prog S0 ns K d) = true := by
  have hD : (GS L cfg prog S0 ns K d).D.has L "sel" t = true := hasQ_sel h S0 d t ht
  have hw : t < (L.region "sel").words := by rw [h.sel]; exact ht
  have ha : m.sel + 32 * t = L.addr "sel" t := by rw [Layout.addr, h.sel, hm.sel]
  simp only [AExpr.ok, AExpr.stat, hK, slotOk, ha, hD, hw, hx, decide_true, Bool.and_self]

/-- A store into a bucket, through a variable that holds its address, keeps the state. -/
theorem sel_store (h : Fit L cfg prog) (hm : MapFits cfg prog m) {e : AExpr} {x : String} {t : Nat}
    (ht : t < cfg.nsel) (hx : x ∈ ns) (hK : look K x = some (BitVec.ofNat 256 (m.sel + 32 * t)))
    (he : e.ok L (GS L cfg prog S0 ns K d) = true) :
    Acc1 (qC L F) none (GS L cfg prog S0 ns K d) (.store (.var x) "sel" t e)
      (GS L cfg prog S0 ns K d) :=
  Acc1.store_to (by simpa [AExpr.ok] using hx) (by rw [AExpr.stat, hK, Layout.addr, h.sel, hm.sel])
    he (by rw [h.sel]; exact ht) h.isRom.2.1 (dle_rewrite h S0 d _ _ (.inl ⟨rfl, ht⟩))

/-! ### Declarations -/

/-- **`let x := e`** for a fresh name whose value is not kept. -/
theorem Acc1.letE_new {C : Ctx} {fs : Option (List String)} {D : DSet} {x : String} {e : AExpr}
    (hS : Around ns K) (he : e.ok C.L (lb ns K D) = true) (hx : x ∉ ns)
    (hv : C.L.varFree x = true) : Acc1 C fs (lb ns K D) (.letE x e) (lb (x :: ns) K D) :=
  Acc1.letE_low he hx hv (KLe.kset_fresh _ (hS.look_none hx))

/-- A name that is not in scope is not the key's address variable. -/
theorem Around.free (h : Fit L cfg prog) (hS : Around ns K) {x : String} (hx : x ∉ ns) :
    L.varFree x = true := h.varFree fun e => hx (e ▸ hS.hvk)

/-- **Leaving a block**: the names it declared are dropped, and the state around it is as before.
    The body may have written more scratch. -/
theorem Acc1.block_gs (h : Fit L cfg prog) (hS : Around ns K) {xs : List String}
    {K' : List (String × U256)} {d' : Nat} {b : List ACode} (hd : d' ≤ cfg.nstack) (hdd : d ≤ d')
    (hK : ∀ p ∈ K, look K' p.1 = some p.2)
    (hb : Acc (qC L F) none (GS L cfg prog S0 ns K d) b (GS L cfg prog S0 (xs ++ ns) K' d')) :
    Acc1 (qC L F) none (GS L cfg prog S0 ns K d) (.block b) (GS L cfg prog S0 ns K d) :=
  Acc1.block_to xs hb rfl rfl rfl rfl (fun p hp => ⟨(hS.keys p hp).1, hK p hp⟩)
    (dle_le h S0 d d' hdd hd)

/-! ### The folds -/

/-- **One position of the `y` batch**: `A := A · y`. -/
theorem advance_ok (h : Fit L cfg prog) (hm : MapFits cfg prog m) (hS : Around ns K) :
    Acc1 (qC L F) none (GS L cfg prog S0 ns K d) (advancePC m).toACode
      (GS L cfg prog S0 ns K d) := by
  refine numer_store h hm ?_
  have := numer_ok (S0 := S0) (ns := ns) (K := K) (d := d) h hm
  simp only [PExpr.toAExpr, AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
  exact ⟨⟨this, hS.hy⟩, hS.hr⟩

/-- **The fold into the accumulator**: `A := A · y`, `A := A + v`, for any accepted `v`. -/
theorem mainFold_ok (h : Fit L cfg prog) (hm : MapFits cfg prog m) (hS : Around ns K) {v : PExpr}
    (hv : v.toAExpr.ok L (GS L cfg prog S0 ns K d) = true) :
    Acc (qC L F) none (GS L cfg prog S0 ns K d) (toACodeL (mainFoldPC m v))
      (GS L cfg prog S0 ns K d) := by
  refine Acc.cons (advance_ok h hm hS) (Acc.cons (numer_store h hm ?_) (Acc.nil (SLe.refl _ _)))
  have := numer_ok (S0 := S0) (ns := ns) (K := K) (d := d) h hm
  simp only [PExpr.toAExpr, AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
  exact ⟨⟨this, hv⟩, hS.hr⟩

/-- **The fold into bucket `idx`**: `A := A · y`, `B := B · y^gap + stack[0]`. The two names it
    declares must be free. -/
theorem selFold_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog m)
    (hS : Around ns K) {idx gap : Nat} (hi : idx < cfg.nsel) (hg : gap ≠ 0 → gap < cfg.npow)
    (h1 : 1 ≤ d) (hd : d ≤ cfg.nstack) (hp : "q_selector_ptr" ∉ ns) (ha : "q_selector_acc" ∉ ns) :
    Acc (qC L F) none (GS L cfg prog S0 ns K d) (toACodeL (selFoldPC m idx gap))
      (GS L cfg prog S0 ns K d) := by
  -- Strategy: the block declares the bucket's address, which is known, and its value, which is
  -- not; the optional product keeps the state; the store is `sel_store`.
  have S1 := hS.known hp (BitVec.ofNat 256 (m.sel + 32 * idx))
  have hx : "q_selector_acc" ∉ "q_selector_ptr" :: ns := by simp [ha]
  have S2 := S1.cons "q_selector_acc"
  have hl : look (("q_selector_ptr", BitVec.ofNat 256 (m.sel + 32 * idx)) :: K) "q_selector_ptr" =
      some (BitVec.ofNat 256 (m.sel + 32 * idx)) := by simp [look_cons]
  refine Acc.cons (advance_ok h hm hS) (Acc.cons ?_ (Acc.nil (SLe.refl _ _)))
  refine Acc1.block_gs h hS (xs := ["q_selector_acc", "q_selector_ptr"])
    (K' := ("q_selector_ptr", BitVec.ofNat 256 (m.sel + 32 * idx)) :: K) hd (Nat.le_refl d)
    (fun p hpK => ?_) ?_
  · rw [look_cons, ite_eq_right fun e : "q_selector_ptr" = p.1 => hp (e ▸ (hS.keys p hpK).1)]
    exact (hS.keys p hpK).2
  rw [toACodeL_append, toACodeL_append]
  refine Acc.append (Acc.append (Acc.cons (Acc1.letE_known rfl (stat_add _ _ _) hp (hS.free h hp))
    (Acc.cons (Acc1.letE_new S1 (sel_ok h hm hi List.mem_cons_self hl) hx (S1.free h hx))
      (Acc.nil (SLe.refl _ _)))) (T2 := GS L cfg prog S0 _ _ d) ?_)
    (Acc.cons (sel_store h hm hi (by simp) hl ?_) (Acc.nil (SLe.refl _ _)))
  · by_cases h0 : gap = 0
    · rw [ite_eq_left h0]; exact Acc.nil (SLe.refl _ _)
    rw [ite_eq_right h0]
    refine Acc.cons (Acc1.assign_low ?_ (by simp) (S1.free h hx)
      (KLe.kset_fresh _ (S1.look_none hx))) (Acc.nil (SLe.refl _ _))
    have := spow_ok (ns := "q_selector_acc" :: "q_selector_ptr" :: ns)
      (K := ("q_selector_ptr", BitVec.ofNat 256 (m.sel + 32 * idx)) :: K) (d := d) h hP hm
      (by omega) (hg h0)
    simp only [PExpr.toAExpr, AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    exact ⟨⟨by simp, this⟩, S2.hr⟩
  · have := stack_ok (S0 := S0) (ns := "q_selector_acc" :: "q_selector_ptr" :: ns)
      (K := ("q_selector_ptr", BitVec.ofNat 256 (m.sel + 32 * idx)) :: K) h hm h1 hd rfl
    simp only [PExpr.toAExpr, scratchPX, AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    exact ⟨⟨by simp, this⟩, S2.hr⟩

end

end Midfall.Proofs.Coverage.Qvm
