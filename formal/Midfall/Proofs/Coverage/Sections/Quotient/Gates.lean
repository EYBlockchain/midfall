import Midfall.Proofs.Coverage.Sections.Quotient.Steps

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Gates: the gates' code next to the interpreter

## Purpose
The interpreter's block has generated gates: those before the loop, and those that an instruction
of the program names. A gate is a list of steps, a store of its value in the scratch, and a fold,
into the accumulator or into a selector's bucket. This file proves that the check accepts such a
gate. It also puts the interpreter's memory in the form that the families' triples ask for. Layer:
coverage (SPEC §3).

## Main definitions
* `MapFits`: the main block's memory map has the regions where the interpreter's configuration has
  them.
* `IdentWf`: what a gate's record must satisfy.

## Main statements
* `Env.of_fit`: **the interpreter's memory is an environment of the families' code** (`Env`).
* `spow_ok`, `sel_ok`, `sel_store`: a power and a bucket can be read, a bucket can be written.
* `selFold_ok`: the fold into a bucket keeps the state.
* `ident_ok`: **a gate and its fold are accepted**, and keep the state. `idents_ok`: several.

## Proof strategy
The slots of the interpreter's bound `Dh` (`Setup.lean`) are those of the families' code for the
start slots `Xq`: the key's payload and the buckets are written. A store into a bucket keeps them
(`dle_rewrite`).

## Assumptions
`Fit` and `QPre` (`Setup.lean`): the layout has the interpreter's memory, and the block starts with
the data words, the powers and the buckets meaningful. That the planner's gates satisfy `IdentWf`:
`Plan.lean`.

## Not covered
What the code computes: only that the check accepts it (acceptance, not meaning). The gates of the
direct quotient, which are other code.

## References
`Midfall/Ir/Blocks/Quotient/Steps.lean`; Rust `src/lowering/quotient.rs` 932-1054.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

section
variable (cfg : QCfg) (prog : List QInstr) (hs : List PFn)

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

/-- **What an identity must satisfy**: its steps, its result is one of their names, and its bucket
    and its gap exist. -/
structure IdentWf (i : QIdent) : Prop where
  /-- The steps. -/
  steps : StepsWf (room cfg prog) hs [] i.steps
  /-- The result. -/
  res : i.res ∈ i.steps.map QStep.dst
  /-- The bucket, and the power for the gap. -/
  target : ∀ idx gap, i.target = .sel idx gap → idx < cfg.nsel ∧ (gap ≠ 0 → gap < cfg.npow)

end

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {F : Fns} {S0 : SState}
  {fs : Option (List String)} {ns : List String} {K : List (String × U256)} {d : Nat} {m : MainMap}
  {hs : List PFn}

/-- **The interpreter's memory is an environment of the families' code**, with the interpreter's
    way to add up. -/
theorem Env.of_fit (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog m) :
    Env L m (room cfg prog) (Xq L cfg prog S0) .horner := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  have hs := h.small
  refine ⟨hm.dat.symm, hm.stack.symm, ?_, h.varFree, by rw [h.dat, hm.dat]; rfl,
    by rw [h.numer, hm.numer], by rw [h.stack, hm.stack]; rfl, ?_, ?_,
    ⟨h.isRom.2.2.1, h.isRom.2.2.2.2⟩, fun i hi => ?_, fun n hn => by cases hn⟩
  · rw [hm.stack]; exact hs
  · rw [hm.dat, hm.numer]; simp only [room]; omega
  · rw [hm.numer, hm.stack]; omega
  · rw [Xq, DSet.has_write_iff, DSet.has_write_iff, h.sel, h.vk, h.dat]
    simp only [room] at hi ⊢
    exact .inr ⟨.inr ⟨hP.hdata i hi, by omega⟩, by omega⟩

/-- A power can be read at the address `spow + 32 t`. -/
theorem spow_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog m) {t : Nat}
    (h1 : 1 ≤ t) (ht : t < cfg.npow) :
    (AExpr.load (.op2 .add (.lit m.spow) (.lit (32 * t))) "spow" t).ok L
      (lb ns K (Dh L cfg prog S0 d)) = true :=
  load_at rfl (stat_add _ _ _) (by rw [Layout.addr, h.spow, hm.spow]) (by rw [h.spow]; exact ht)
    (hasQ_spow h hP d t h1 ht)

/-- A bucket can be read through a variable that holds its address. -/
theorem sel_ok (h : Fit L cfg prog) (hm : MapFits cfg prog m) {x : String} {t : Nat}
    (ht : t < cfg.nsel) (hx : x ∈ ns) (hK : look K x = some (BitVec.ofNat 256 (m.sel + 32 * t))) :
    (AExpr.load (.var x) "sel" t).ok L (lb ns K (Dh L cfg prog S0 d)) = true :=
  load_at (ok_var hx) (stat_var hK) (by rw [Layout.addr, h.sel, hm.sel]) (by rw [h.sel]; exact ht)
    (hasQ_sel h S0 d t ht)

/-- A store into a bucket, through a variable that holds its address, keeps the state. -/
theorem sel_store (h : Fit L cfg prog) (hm : MapFits cfg prog m) {e : AExpr} {x : String} {t : Nat}
    (ht : t < cfg.nsel) (hx : x ∈ ns) (hK : look K x = some (BitVec.ofNat 256 (m.sel + 32 * t)))
    (he : e.ok L (lb ns K (Dh L cfg prog S0 d)) = true) :
    Acc1 (qC L F) fs (lb ns K (Dh L cfg prog S0 d)) (.store (.var x) "sel" t e)
      (lb ns K (Dh L cfg prog S0 d)) :=
  Acc1.store_to (by simpa [AExpr.ok] using hx) (by rw [AExpr.stat, hK, Layout.addr, h.sel, hm.sel])
    he (by rw [h.sel]; exact ht) h.isRom.2.1 (dle_rewrite h S0 d _ _ (.inl ⟨rfl, ht⟩))

/-- **The fold into bucket `idx`**: `A := A · y`, `B := B · y^gap + stack[0]`. The two names it
    declares must be free. -/
theorem selFold_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog m)
    (hS : Around .horner ns K) {idx gap : Nat} (hi : idx < cfg.nsel) (hg : gap ≠ 0 → gap < cfg.npow)
    (h1 : 1 ≤ d) (hd : d ≤ cfg.nstack) (hp : "q_selector_ptr" ∉ ns) (ha : "q_selector_acc" ∉ ns) :
    Acc (qC L F) fs (lb ns K (Dh L cfg prog S0 d)) (toACodeL (selFoldPC m idx gap))
      (lb ns K (Dh L cfg prog S0 d)) := by
  -- Strategy: the block declares the bucket's address, which is known, and its value, which is
  -- not; the optional product keeps the state; the store is `sel_store`.
  have E := Env.of_fit h hP hm
  have S1 := hS.known hp (BitVec.ofNat 256 (m.sel + 32 * idx))
  have hx : "q_selector_acc" ∉ "q_selector_ptr" :: ns := by simp [ha]
  have S2 := S1.cons "q_selector_acc"
  have hl : look (("q_selector_ptr", BitVec.ofNat 256 (m.sel + 32 * idx)) :: K) "q_selector_ptr" =
      some (BitVec.ofNat 256 (m.sel + 32 * idx)) := by simp [look_cons]
  refine Acc.cons (advance_ok E hS) (Acc.cons ?_ (Acc.nil (SLe.refl _ _)))
  refine Acc1.block_gs E hS (xs := ["q_selector_acc", "q_selector_ptr"])
    (K' := ("q_selector_ptr", BitVec.ofNat 256 (m.sel + 32 * idx)) :: K) hd (Nat.le_refl d)
    (fun p hpK => ?_) ?_
  · rw [look_cons, ite_eq_right fun e : "q_selector_ptr" = p.1 => hp (e ▸ (hS.keys p hpK).1)]
    exact (hS.keys p hpK).2
  rw [toACodeL_append, toACodeL_append]
  refine Acc.append (Acc.append (Acc.cons (Acc1.letE_known rfl (stat_add _ _ _) hp
    (E.free (by decide)))
    (Acc.cons (Acc1.letE_new S1 (sel_ok h hm hi List.mem_cons_self hl) hx (E.free (by decide)))
      (Acc.nil (SLe.refl _ _)))) (T2 := lb _ _ (Dh L cfg prog S0 d)) ?_)
    (Acc.cons (sel_store h hm hi (by simp) hl ?_) (Acc.nil (SLe.refl _ _)))
  · by_cases h0 : gap = 0
    · rw [ite_eq_left h0]; exact Acc.nil (SLe.refl _ _)
    rw [ite_eq_right h0]
    refine Acc.cons (Acc1.assign_low ?_ (by simp) (E.free (by decide))
      (KLe.kset_fresh _ (S1.look_none hx))) (Acc.nil (SLe.refl _ _))
    have := spow_ok (ns := "q_selector_acc" :: "q_selector_ptr" :: ns)
      (K := ("q_selector_ptr", BitVec.ofNat 256 (m.sel + 32 * idx)) :: K) (d := d) h hP hm
      (by omega) (hg h0)
    simp only [PExpr.toAExpr, AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    exact ⟨⟨by simp, this⟩, S2.hr⟩
  · have := stack_ok (ns := "q_selector_acc" :: "q_selector_ptr" :: ns)
      (K := ("q_selector_ptr", BitVec.ofNat 256 (m.sel + 32 * idx)) :: K) E h1 hd rfl
    simp only [PExpr.toAExpr, scratchPX, AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    exact ⟨⟨by simp, this⟩, S2.hr⟩

/-! ### An identity -/

/-- **An identity and its fold are accepted**, and keep the state: the names it declares are dropped
    at the end of its block, and the scratch word it writes is not relied on. -/
theorem ident_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog m)
    (hS : Around .horner ns K) (hF : ∀ f ∈ hs, F.lookup f.name = some (PFn.sig f).2)
    (hno : ∀ x ∈ ns, stepName x = false) (hst : 0 < cfg.nstack)
    (hp : "q_selector_ptr" ∉ ns) (ha : "q_selector_acc" ∉ ns) {i : QIdent}
    (hi : IdentWf cfg prog hs i) :
    Acc (qC L F) fs (lb ns K (Dh L cfg prog S0 0)) (toACodeL (identPC m i))
      (lb ns K (Dh L cfg prog S0 0)) := by
  -- Strategy: the block writes `stack[0]`, so the state after it has one scratch word; the fold
  -- reads it, and then it is forgotten.
  have E := Env.of_fit h hP hm
  have hev : Acc1 (qC L F) fs (lb ns K (Dh L cfg prog S0 0)) (identEvalPC m i).toACode
      (lb ns K (Dh L cfg prog S0 1)) := by
    refine Acc1.block_to (T' := lb ((i.steps.map QStep.dst).reverse ++ ns) K (Dh L cfg prog S0 1))
      (i.steps.map QStep.dst).reverse ?_ rfl rfl rfl rfl (hS.keys) (DLe.refl _ _)
    rw [toACodeL_append]
    exact Acc.append (steps_ok E (.of_horner hF) hno (Nat.zero_le _) i.steps [] hS hi.steps)
      (Acc.cons (stack_store E (by simpa [PExpr.toAExpr, AExpr.ok] using Or.inl hi.res) hst rfl)
        (Acc.nil (SLe.refl _ _)))
  refine Acc.weaken ?_ (gs_le E (Nat.zero_le 1) hst)
  refine Acc.cons hev ?_
  cases ht : i.target with
  | main => exact mainFold_ok E hS (stack_ok E Nat.one_pos hst rfl)
  | sel idx gap =>
    have := hi.target idx gap ht
    exact selFold_ok h hP hm hS this.1 this.2 (Nat.le_refl 1) hst hp ha

/-- Several identities, one after the other. -/
theorem idents_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog m)
    (hS : Around .horner ns K) (hF : ∀ f ∈ hs, F.lookup f.name = some (PFn.sig f).2)
    (hno : ∀ x ∈ ns, stepName x = false) (hst : 0 < cfg.nstack)
    (hp : "q_selector_ptr" ∉ ns) (ha : "q_selector_acc" ∉ ns) :
    ∀ is : List QIdent, (∀ i ∈ is, IdentWf cfg prog hs i) →
      Acc (qC L F) fs (lb ns K (Dh L cfg prog S0 0)) (toACodeL (is.flatMap (identPC m)))
        (lb ns K (Dh L cfg prog S0 0))
  | [], _ => Acc.nil (SLe.refl _ _)
  | i :: is, hi => by
      rw [List.flatMap_cons, toACodeL_append]
      exact Acc.append (ident_ok h hP hm hS hF hno hst hp ha (hi i List.mem_cons_self))
        (idents_ok h hP hm hS hF hno hst hp ha is fun j hj => hi j (List.mem_cons_of_mem _ hj))

end

end Midfall.Proofs.Coverage.Qvm
