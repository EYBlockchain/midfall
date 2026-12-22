import Midfall.Ir.Blocks.Linearization
import Midfall.Proofs.Coverage.Flags
import Midfall.Proofs.Coverage.Frame
import Midfall.Proofs.Coverage.Helpers
import Midfall.Proofs.Coverage.Sections.Common

/-!
# Midfall.Proofs.Coverage.Sections.Lin: the linearization section is accepted

## Purpose
The triple of the linearization block between its two cuts, for every plan: the field `lin` of
`SectionsOk`. It is also the worked example for the other sections: a block with its own names,
a counted loop whose number of iterations is the plan's, loads and stores in `data`, and the
return to a clean cut. Layer: coverage (SPEC §3, §11).

## Main definitions
* `LinFacts m P`: what the section needs of its record and of the memory map.

## Main statements
* `Acc1.keep_r_of`: a statement without flag calls that does not assign `r` keeps the value of `r`
  and a clean flag state. For the quotient's sections.
* `lin_ok`: **the linearization keeps the cut with the selector sums.**

## Proof strategy
1. Work with bounds that say nothing of flags (`lb`), and get the clean cut back at the end from
   `Acc.clean`: the block makes no call.
2. One rule per statement (`Acc1.letE_low`, `Acc1.assign_low`, `Acc1.forN`, `Acc1.of_check` for
   the two stores). The bound keeps the known values of `r`, `k` and `idx` only: the loop's
   condition needs them and nothing else is read statically.
3. The slots stay above `persD` by `persD_write`.

## Assumptions
`m.ok = true` and `LinFacts`.

## Not covered
The meaning of the block (`Midfall.Proofs.Algebra`).

## References
`Midfall/Ir/Blocks/Linearization.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

/-- **What the linearization needs** of its record `P` and of the memory map `m`. -/
structure LinFacts (m : MainMap) (P : LinPlan) : Prop where
  /-- The record's base is that of `data` (`Plan.lin`: `challengeMptr`, by `rfl`). -/
  base : P.dataBase = m.dataBase
  /-- `X_MPTR` is a word of `data` (`LayoutPlan.slot .x`). -/
  x : m.dataBase ≤ P.xMptr ∧ (P.xMptr - m.dataBase) % 32 = 0 ∧ P.xMptr + 32 ≤ m.sel
  /-- `QUOTIENT_MPTR` and the word after it are words of `data` (`LayoutPlan.slot .quotient`). -/
  q : m.dataBase ≤ P.quotMptr ∧ (P.quotMptr - m.dataBase) % 32 = 0 ∧ P.quotMptr + 64 ≤ m.sel
  /-- The number of squarings is a word (`k` is the domain's size exponent). -/
  k : P.k < 2 ^ 256

/-- A bound that says nothing of flags. -/
abbrev lb (ns : List String) (K : List (String × U256)) (D : DSet) : SState :=
  ⟨ns, K, D, false, []⟩

/-! ### The value of `r` after a statement -/

/-- **A statement without flag calls that does not assign `r` keeps the value of `r` and a clean
    flag state.** So its triple may be proved without the two. -/
theorem Acc1.keep_r_of {C : Ctx} {ns : List String} {D D' : DSet} {v : U256} {x : ACode}
    (q1 : x.noFlag = true) (q2 : "r" ∉ x.assigns) (hr : "r" ∈ ns)
    (h : Acc1 C none (lb ns [] D) x (lb ns [] D')) :
    Acc1 C none ⟨ns, [("r", v)], D, true, []⟩ x ⟨ns, [("r", v)], D', true, []⟩ := by
  -- Strategy: the triple gives the result; its end state is clean by `check_clean` and knows `r` by
  -- `check_frame`.
  intro S hS
  have hc : S.clean = true := hS.fl.clean rfl
  obtain ⟨R, h1, h2, h3⟩ := h S ⟨hS.ns, fun _ _ h => by simp at h, hS.D, .of_bot rfl rfl⟩
  refine ⟨R, h1, h2, ?_⟩
  have hcl := (check_clean C _ none S R q1 hc h1).1
  have hfr := check_frame C _ none S R h1
  cases hn : R.nx with
  | none => trivial
  | some T =>
    rw [hn] at h3
    have hT : SLe C.L (lb ns [] D') T := h3
    refine ⟨hT.ns, fun y w hy => ?_, hT.D, .inl (hcl T hn)⟩
    have hy' : "r" = y ∧ v = w := by
      by_cases e : "r" = y
      · subst e; simpa [look_cons] using hy
      · simp [look, e] at hy
    obtain ⟨rfl, rfl⟩ := hy'
    rw [(hfr T hn).2 "r" q2 (by rw [hS.ns]; exact hr)]
    exact hS.K _ _ (by simp [look_cons])

/-! ### The linearization -/

/-- Leaving a scope keeps the known values of names in it. -/
theorem kle_scopeK {ns : List String} {K : List (String × U256)} (h : ∀ p ∈ K, p.1 ∈ ns) :
    KLe K (scopeK ns K) := by
  intro y v hy
  rw [look_scopeK, ite_eq_left]
  · exact hy
  · unfold look at hy
    cases hf : K.find? (fun p => decide (p.1 = y)) with
    | none => simp [hf] at hy
    | some p =>
        have h1 := List.find?_some hf
        have h2 := List.mem_of_find?_eq_some hf
        simp only [decide_eq_true_eq] at h1
        exact h1 ▸ h p h2

/-- The names the block declares, innermost first, above the scope `ns`. -/
def linNames (ns : List String) : List String :=
  "x_pow_2i_minus1" :: "x_pow_2i" :: "k" :: "x" :: ns

/-- The bound at the head of iteration `j` of the squaring loop. -/
def linT (L : Layout) (ns : List String) (k j : Nat) : SState :=
  lb ("idx" :: linNames ns) [("idx", BitVec.ofNat 256 j), ("k", BitVec.ofNat 256 k),
    ("r", BitVec.ofNat 256 frMod)] (persD L true)

variable {C : Ctx} {m : MainMap}

/-- **The squaring loop**, from the bound after the four declarations back to it. -/
theorem lin_loop (h : IsMain C.L m) (k : Nat) (hk : k < 2 ^ 256) (ns : List String)
    (hns : ∀ x ∈ ns, x ∈ allNames) (hr : "r" ∈ ns) :
    Acc1 C none (lb (linNames ns) [("k", BitVec.ofNat 256 k), ("r", BitVec.ofNat 256 frMod)]
        (persD C.L true))
      (.forN k [.letE "idx" (.lit 0)] (.op2 .lt (.var "idx") (.var "k"))
        (fun _ => [.assign "idx" (.op2 .add (.var "idx") (.lit 1))])
        (fun _ =>
          [.assign "x_pow_2i_minus1" (.op3 .mulmod (.op3 .mulmod (.var "x_pow_2i_minus1")
            (.var "x_pow_2i_minus1") (.var "r")) (.var "x") (.var "r")),
           .assign "x_pow_2i" (.op3 .mulmod (.var "x_pow_2i") (.var "x_pow_2i") (.var "r"))]))
      (lb (linNames ns) [("k", BitVec.ofNat 256 k), ("r", BitVec.ofNat 256 frMod)]
        (persD C.L true)) := by
  have hf : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hfresh : "idx" ∉ linNames ns := by
    simp only [linNames, List.mem_cons, not_or]
    refine ⟨by decide, by decide, by decide, by decide, fun hx => ?_⟩
    exact absurd (hns _ hx) (by decide)
  -- leaving a block of the loop from the bound `linT j` gives a state above `linT j`
  have hexit : ∀ j, ∃ T', exitTo (linT C.L ns k j).ns (linT C.L ns k j) = .ok T' ∧
      SLe C.L (linT C.L ns k j) T' := fun j =>
    ⟨_, exitTo_mk _ _ _ _ _, ⟨rfl, kle_scopeK (ns := "idx" :: linNames ns) (K := [("idx",
      BitVec.ofNat 256 j), ("k", BitVec.ofNat 256 k), ("r", BitVec.ofNat 256 frMod)])
      (by simp [linNames, hr]), DLe.refl _ _, FLe.of_bot rfl rfl⟩⟩
  refine Acc1.weaken (Acc1.forN (linT C.L ns k) (linT C.L ns k) (fun _ => ?_) ?_ (fun j hj => ?_)
    ?_ (fun j _ => ?_) (fun j _ => ?_) (exitTo_cons (xs := ["idx"]) rfl)) ?_
  · simp [stmtsBeq_refl]
  · exact Acc.cons (Acc1.letE_low rfl hfresh (hf _ (by decide)) (kle_front rfl))
      (Acc.nil (SLe.refl _ _))
  · refine ⟨by simp [AExpr.ok, linT, linNames], BitVec.ofNat 256 1, ?_, by decide⟩
    have hu : (BitVec.ofNat 256 j).ult (BitVec.ofNat 256 k) = true := by
      rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hk]
      exact decide_eq_true hj
    simp [AExpr.stat, linT, look_cons, Op2.eval, hu, b2w]
  · refine ⟨by simp [AExpr.ok, linT, linNames], ?_⟩
    simp [AExpr.stat, linT, look_cons, Op2.eval, BitVec.ult, b2w]
  · obtain ⟨T', he, hle⟩ := hexit j
    refine Acc1.weaken (Acc1.block (T := linT C.L ns k j) ?_ he) hle
    refine Acc.cons (Acc1.assign_low (by simp [AExpr.ok, linT, linNames, hr])
      (by simp [linT, linNames]) (hf _ (by decide)) (KLe.kset_fresh _ (by simp [linT, look_cons])))
      (Acc.cons (Acc1.assign_low (by simp [AExpr.ok, linT, linNames, hr])
        (by simp [linT, linNames]) (hf _ (by decide))
        (KLe.kset_fresh _ (by simp [linT, look_cons]))) (Acc.nil (SLe.refl _ _)))
  · obtain ⟨T', he, hle⟩ := hexit (j + 1)
    refine Acc1.weaken (Acc1.block (T := linT C.L ns k (j + 1)) ?_ ?_) hle
    · refine Acc.cons (Acc1.assign_low (by simp [AExpr.ok, linT, linNames])
        (by simp [linT, linNames]) (hf _ (by decide)) ?_) (Acc.nil (SLe.refl _ _))
      intro y v hy
      rw [look_kset]
      simp only [linT, look_cons] at hy ⊢
      split
      · next e =>
        simp only [e, ite_true] at hy
        simp [AExpr.stat, look_cons, Op2.eval, BitVec.ofNat_add_ofNat, ← hy]
      · next e => simpa [e] using hy
    · exact he
  · refine ⟨rfl, fun y v hy => ?_, DLe.refl _ _, FLe.of_bot rfl rfl⟩
    rw [look_scopeK]
    simp only [look_cons, look_nil] at hy
    split at hy
    · next e => subst e; simpa [linT, look_cons, linNames] using hy
    · split at hy
      · next e => subst e; simpa [linT, look_cons, linNames, hr] using hy
      · cases hy

/-- **`mstore` of a variable** into `r[i]`, at an address statically that of the slot: the slot
    becomes meaningful. As `Acc1.store_lit`, for a value that is a variable. -/
theorem Acc1.store_var {fs : Option (List String)} {T : SState} {r : RegionName} {i : Nat}
    {a : AExpr} {x : String} (hao : a.ok C.L T = true)
    (ha : a.stat T.K = some (BitVec.ofNat 256 (C.L.addr r i))) (hs : slotOk C.L r i = true)
    (hro : C.L.isRom r = false) (hx : x ∈ T.ns) :
    Acc1 C fs T (.store a r i (.var x)) (stPost C.L r i T) :=
  Acc1.of_check ⟨⟨some { T with D := T.D.write C.L r i 1 }, none⟩,
    by simp [ACode.check, AExpr.ok, hao, hs, ha, hro, hx], rfl, SLe.refl _ _⟩

/-- **S8. The linearization keeps the cut with the selector sums.** Reading guide:
    * Statement: from every state above the cut `cutS C.L ns true true`, the check accepts the
      linearization block and ends above the same cut.
    * Hypotheses: the layout is a main block's (`h`, `hm`); `LinFacts` (the two slots are words
      of `data`); the scope has only names of the main block (`hns`), `r` among them (`hr`).
    * It does not say: anything about the values (`Midfall.Proofs.Algebra`). -/
theorem lin_ok (h : IsMain C.L m) (hm : m.ok = true) (P : LinPlan) (hP : LinFacts m P)
    (ns : List String) (hns : ∀ x ∈ ns, x ∈ allNames) (hr : "r" ∈ ns) :
    Acc C none (cutS C.L ns true true) [(linearizationPC P).toACode] (cutS C.L ns true true) := by
  -- Strategy: see the module docstring. (1) the facts about the two slots; (2) the body, one
  -- rule per statement; (3) the block's exit and the clean upgrade.
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hm
  obtain ⟨hx1, hx2, hx3⟩ := hP.x
  obtain ⟨hq1, hq2, hq3⟩ := hP.q
  have hdat := h.dat
  have hf : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hnew : ∀ z, z ∉ allNames → z ∉ ns := fun z hz hx => hz (hns z hx)
  -- (1)
  have hax : P.xMptr = C.L.addr "data" (dataIx P.dataBase P.xMptr) := by
    simp only [Layout.addr, hdat, dataIx, hP.base]; omega
  have hsx : dataIx P.dataBase P.xMptr < (C.L.region "data").words := by
    simp only [hdat, dataIx, hP.base]; omega
  have haq : P.quotMptr = C.L.addr "data" (dataIx P.dataBase P.quotMptr) := by
    simp only [Layout.addr, hdat, dataIx, hP.base]; omega
  have haq1 : P.quotMptr + 32 = C.L.addr "data" (dataIx P.dataBase P.quotMptr + 1) := by
    simp only [Layout.addr, hdat, dataIx, hP.base]; omega
  have hsq : dataIx P.dataBase P.quotMptr + 1 < (C.L.region "data").words := by
    simp only [hdat, dataIx, hP.base]; omega
  have hro : C.L.isRom "data" = false := h.isRom (by decide)
  have hcode : (linearizationPC P).toACode = ACode.block
      [.letE "x" (.load (.lit P.xMptr) "data" (dataIx P.dataBase P.xMptr)),
       .letE "k" (.lit P.k), .letE "x_pow_2i" (.var "x"), .letE "x_pow_2i_minus1" (.lit 1),
       .forN P.k [.letE "idx" (.lit 0)] (.op2 .lt (.var "idx") (.var "k"))
         (fun _ => [.assign "idx" (.op2 .add (.var "idx") (.lit 1))])
         (fun _ =>
           [.assign "x_pow_2i_minus1" (.op3 .mulmod (.op3 .mulmod (.var "x_pow_2i_minus1")
             (.var "x_pow_2i_minus1") (.var "r")) (.var "x") (.var "r")),
            .assign "x_pow_2i" (.op3 .mulmod (.var "x_pow_2i") (.var "x_pow_2i") (.var "r"))]),
       .letE "x_split" (.var "x_pow_2i_minus1"),
       .letE "one_minus_x_n" (.op3 .addmod (.lit 1) (.op2 .sub (.var "r") (.var "x_pow_2i"))
         (.var "r")),
       .store (.lit P.quotMptr) "data" (dataIx P.dataBase P.quotMptr) (.var "x_split"),
       .store (.op2 .add (.lit P.quotMptr) (.lit 0x20)) "data"
         (dataIx P.dataBase P.quotMptr + 1) (.var "one_minus_x_n")] := rfl
  -- (2)
  have body : Acc1 C none (lb ns [("r", BitVec.ofNat 256 frMod)] (persD C.L true))
      (linearizationPC P).toACode (lb ns [("r", BitVec.ofNat 256 frMod)] (persD C.L true)) := by
    rw [hcode]
    refine Acc1.weaken (Acc1.block (T := lb ("one_minus_x_n" :: "x_split" :: linNames ns)
      [("k", BitVec.ofNat 256 P.k), ("r", BitVec.ofNat 256 frMod)]
      (((persD C.L true).write C.L "data" (dataIx P.dataBase P.quotMptr) 1).write C.L "data"
        (dataIx P.dataBase P.quotMptr + 1) 1)) ?_
      (exitTo_cons (xs := ["one_minus_x_n", "x_split", "x_pow_2i_minus1", "x_pow_2i", "k", "x"])
        rfl)) ?_
    · refine Acc.cons (Acc1.letE_low (K' := [("r", BitVec.ofNat 256 frMod)])
        (by simp [AExpr.ok, AExpr.stat, ← hax, slotOk, hsx, persD_data h hm true hsx])
        (hnew _ (by decide)) (hf _ (by decide)) (KLe.kset_fresh _ rfl)) ?_
      refine Acc.cons (Acc1.letE_low rfl (by simp [hnew "k" (by decide)]) (hf _ (by decide))
        (kle_front rfl)) ?_
      refine Acc.cons (Acc1.letE_low (K' := [("k", BitVec.ofNat 256 P.k),
        ("r", BitVec.ofNat 256 frMod)]) (by simp [AExpr.ok])
        (by simp [hnew "x_pow_2i" (by decide)]) (hf _ (by decide))
        (KLe.kset_fresh _ (by simp [look_cons]))) ?_
      refine Acc.cons (Acc1.letE_low (K' := [("k", BitVec.ofNat 256 P.k),
        ("r", BitVec.ofNat 256 frMod)]) rfl
        (by simp [hnew "x_pow_2i_minus1" (by decide)]) (hf _ (by decide))
        (KLe.kset_fresh _ (by simp [look_cons]))) ?_
      refine Acc.cons (lin_loop h P.k hP.k ns hns hr) ?_
      refine Acc.cons (Acc1.letE_low (K' := [("k", BitVec.ofNat 256 P.k),
        ("r", BitVec.ofNat 256 frMod)]) (by simp [AExpr.ok, linNames])
        (by simp [linNames, hnew "x_split" (by decide)]) (hf _ (by decide))
        (KLe.kset_fresh _ (by simp [look_cons]))) ?_
      refine Acc.cons (Acc1.letE_low (K' := [("k", BitVec.ofNat 256 P.k),
        ("r", BitVec.ofNat 256 frMod)]) (by simp [AExpr.ok, linNames, hr])
        (by simp [linNames, hnew "one_minus_x_n" (by decide)]) (hf _ (by decide))
        (KLe.kset_fresh _ (by simp [look_cons]))) ?_
      refine Acc.cons (Acc1.store_var rfl (by simp [AExpr.stat, ← haq])
        (by simp [slotOk]; omega) hro (by simp)) ?_
      refine Acc.cons (Acc1.store_var rfl
        (by simp [AExpr.stat, Op2.eval, BitVec.ofNat_add_ofNat, ← haq1])
        (by simp [slotOk, hsq]) hro (by simp [stPost])) (Acc.nil (SLe.refl _ _))
    · refine ⟨rfl, fun y v hy => ?_, ?_, FLe.of_bot rfl rfl⟩
      · rw [look_scopeK]
        simp only [look_cons, look_nil] at hy
        split at hy
        · next e => subst e; simpa [look_cons, hr] using hy
        · cases hy
      · exact persD_write h hm (persD_write h hm (DLe.refl _ _) _ _ _
          (Or.inl ⟨rfl, by omega⟩)) _ _ _ (Or.inl ⟨rfl, by omega⟩)
  -- (3)
  exact (Acc.cons body (Acc.nil (SLe.refl _ _))).clean
    (by rw [hcode]; simp [noFlagL, ACode.noFlag])

end Midfall.Proofs.Coverage
