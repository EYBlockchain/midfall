import Midfall.Ir.Blocks.Linearization
import Midfall.Proofs.Coverage.Flags
import Midfall.Proofs.Coverage.Frame
import Midfall.Proofs.Coverage.Helpers
import Midfall.Proofs.Coverage.Sections.Common
import Midfall.Proofs.Coverage.Sections.Steps

/-!
# Midfall.Proofs.Coverage.Sections.Lin: the linearization section is accepted

## Purpose
The triple of the linearization block between its two cuts, for every plan: the field `lin` of
`SectionsOk`. It is also the worked example for the other sections: a block with its own names,
a counted loop whose number of iterations is the plan's, loads and stores in `data`, and the
return to a clean cut. Its proof `lin_ok` is written as the other sections' proofs are: one step
tactic of `Midfall.Proofs.Coverage.Sections.Steps` per statement, with comments that say what
each step does. Layer: coverage (SPEC §3, §11).

## Main definitions
* `LinFacts m P`: what the section needs of its record and of the memory map.
* `linNames ns`, `linT L ns k j`: the scope of the block before its loop; the bound at the head of
  iteration `j` of the loop.

## Main statements
* `Acc1.keep_r_of`: a statement without flag calls that does not assign `r` keeps the value of `r`
  and a clean flag state. For the quotient's sections.
* `lin_loop`: the squaring loop `linLoopA k` keeps the bound before it.
* `lin_ok`: **the linearization keeps the cut with the selector sums.**

## Proof strategy
1. Work with bounds that say nothing of flags (`lb`), and get the clean cut back at the end from
   `Acc.clean`: the block makes no call.
2. Rewrite the block with `linearizationPC_toACode`, then take one step per statement: `sletU`
   for a `let` whose value the bound forgets, `slet` for the one it keeps (`k`, which the loop's
   condition reads), `step lin_loop` for the loop, `sstore` for the two stores. The tactics close
   the side conditions from facts put in the context first: the block's names are new, every name
   but `vk` is free, and the addresses of `X_MPTR` and `QUOTIENT_MPTR` are those of words of
   `data`.
3. The loop (`lin_loop`) is one `Acc1.forN`: its bound keeps the known values of `r`, `k` and
   `idx` only, since the condition needs them and nothing else is read statically.
4. The slots stay above `persD` by `persD_write`.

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
  { ns := ns, K := K, D := D, clean := false, flags := [] }

/-! ### The value of `r` after a statement -/

/-- **A statement without flag calls that does not assign `r` keeps the value of `r` and a clean
    flag state.** So its triple may be proved without the two. -/
theorem Acc1.keep_r_of {C : Ctx} {ns : List String} {D D' : DSet} {v : U256} {x : ACode}
    (q1 : x.noFlag = true) (q2 : "r" ∉ x.assigns) (hr : "r" ∈ ns)
    (h : Acc1 C none (lb ns [] D) x (lb ns [] D')) :
    Acc1 C none { ns := ns, K := [("r", v)], D := D, clean := true, flags := [] } x
      { ns := ns, K := [("r", v)], D := D', clean := true, flags := [] } := by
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
      (linLoopA k)
      (lb (linNames ns) [("k", BitVec.ofNat 256 k), ("r", BitVec.ofNat 256 frMod)]
        (persD C.L true)) := by
  -- Strategy: `Acc1.forN` with the bound `linT j` at the head of iteration `j`; the body and the
  -- post block are two and one `Acc1.assign_low`; the condition is known from `idx` and `k`.
  unfold linLoopA linSquareA linStepA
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

/-- **S8. The linearization keeps the cut with the selector sums.** Reading guide:
    * Statement: from every state above the cut `cutS C.L ns true true`, the check accepts the
      linearization block and ends above the same cut.
    * Hypotheses: the layout is a main block's (`h`, `hm`); `LinFacts` (the two slots are words
      of `data`); the scope has only names of the main block (`hns`), `r` among them (`hr`).
    * It does not say: anything about the values (`Midfall.Proofs.Algebra`). -/
theorem lin_ok (h : IsMain C.L m) (hm : m.ok = true) (P : LinPlan) (hP : LinFacts m P)
    (ns : List String) (hns : ∀ x ∈ ns, x ∈ allNames) (hr : "r" ∈ ns) :
    Acc C none (cutS C.L ns true true) [(linearizationPC P).toACode] (cutS C.L ns true true) := by
  -- Strategy: see the module docstring. (1) the facts the step tactics read from the context;
  -- (2) the body, one step per statement; (3) the clean cut back, as the block makes no call.
  -- (1) The memory map's facts, for `omega`.
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hm
  obtain ⟨hx1, hx2, hx3⟩ := hP.x
  obtain ⟨hq1, hq2, hq3⟩ := hP.q
  -- `var_ok` reads: every name but `vk` is free.
  have hf : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  -- `mem_ns` reads: the block's six names are not in the scope around it.
  have hnew : ∀ z, z ∉ allNames → z ∉ ns := fun z hz hx => hz (hns z hx)
  have n1 : "x" ∉ ns := hnew _ (by decide)
  have n2 : "k" ∉ ns := hnew _ (by decide)
  have n3 : "x_pow_2i" ∉ ns := hnew _ (by decide)
  have n4 : "x_pow_2i_minus1" ∉ ns := hnew _ (by decide)
  have n5 : "x_split" ∉ ns := hnew _ (by decide)
  have n6 : "one_minus_x_n" ∉ ns := hnew _ (by decide)
  -- `ev` and `omega` read: `X_MPTR` and `QUOTIENT_MPTR` are the addresses of words of `data`, and
  -- the word after `QUOTIENT_MPTR` is one too.
  have hax : (C.L.region .data).base + 32 * dataIx P.dataBase P.xMptr = P.xMptr := by
    simp only [h.dat, dataIx, hP.base]; omega
  have hsx : dataIx P.dataBase P.xMptr < (C.L.region .data).words := by
    simp only [h.dat, dataIx, hP.base]; omega
  have haq : (C.L.region .data).base + 32 * dataIx P.dataBase P.quotMptr = P.quotMptr := by
    simp only [h.dat, dataIx, hP.base]; omega
  have hsq : dataIx P.dataBase P.quotMptr + 1 < (C.L.region .data).words := by
    simp only [h.dat, dataIx, hP.base]; omega
  -- `sstore` takes the slot bound after the store: a word of `data` written keeps `persD`.
  have hD : ∀ i, i < (C.L.region .data).words →
      DLe C.L (persD C.L true) ((persD C.L true).write C.L .data i 1) := fun _ hi =>
    persD_write h hm (DLe.refl _ _) _ _ _ (Or.inl ⟨rfl, by omega⟩)
  -- The loop's triple, with the names of the block written out for `mem_ns`.
  have hl := lin_loop h P.k hP.k ns hns hr
  unfold linNames at hl
  -- (2) The block, from the cut without its flag facts back to it.
  have body : Acc1 C none (lb ns [("r", BitVec.ofNat 256 frMod)] (persD C.L true))
      (linearizationPC P).toACode (lb ns [("r", BitVec.ofNat 256 frMod)] (persD C.L true)) := by
    rw [linearizationPC_toACode]
    -- The block declares six names; at its end they go, and of the known values only `r`'s stays.
    apply Acc1.blockS ["one_minus_x_n", "x_split", "x_pow_2i_minus1", "x_pow_2i", "k", "x"]
    · sletU                     -- `let x := mload(X_MPTR)`: a slot of `persD`, its value unknown
      slet P.k                  -- `let k := <k>`: known, for the condition of the loop
      sletU                     -- `let x_pow_2i := x`
      sletU                     -- `let x_pow_2i_minus1 := 1`: the bound forgets the value
      step hl                   -- the loop: back to the same bound (`lin_loop`)
      sletU                     -- `let x_split := x_pow_2i_minus1`
      sletU                     -- `let one_minus_x_n := addmod(1, sub(r, x_pow_2i), r)`
      sstore (hD _ (by omega))  -- `mstore(QUOTIENT_MPTR, x_split)`
      sstore (hD _ (by omega))  -- `mstore(add(QUOTIENT_MPTR, 0x20), one_minus_x_n)`
      exact Acc.nil (SLe.refl _ _)
    · kle [hr]                  -- after the block, `r` has its value still
    · simp                      -- and no flag is asked for
  -- (3) No statement of the block calls, so the clean flag state of the cut stays.
  exact (Acc.cons body (Acc.nil (SLe.refl _ _))).clean (by
    rw [linearizationPC_toACode]
    simp [noFlagL, ACode.noFlag, linLoopA, linSquareA, linStepA])

end Midfall.Proofs.Coverage
