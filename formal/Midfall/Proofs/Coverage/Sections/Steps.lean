import Midfall.Proofs.Coverage.Sections.Rules

/-!
# Midfall.Proofs.Coverage.Sections.Steps: the inversion's scratch, and one tactic per statement

## Purpose
The proof that a block is accepted is a list of steps, one for each statement. This file has the
tactics for these steps: each applies one rule of `Midfall.Proofs.Coverage.Sections.Rules` to the
first statement and closes the side conditions, which are all of a few kinds (a name is in scope, an
expression has a known value, a slot is meaningful). It also has the slot bound `invD` of the blocks
that use the inversion's scratch, which the tactics read. Layer: coverage (SPEC §3, §11).

## Main definitions
* `invD L w`: the slots of `persD`, and the first `w` words of the inversion's scratch.
* Tactics for side conditions: `mem_ns`, `var_ok`, `num`, `ev`, `slot`, `aok`, `kle`.
* Tactics for statements: `slet`, `sletU`, `sset`, `ssetU`, `sstore`, `scall`, and `step r` for any
  triple `r`.

## Main statements
* `invZone`: where the scratch lies.
* `invD_data`, `invD_vk`, `invD_inv`, `invD_elim`, `invD_mono`: reading `invD`.
* `invD_write`, `invD_write_data`, `persD_write_data`: what a write keeps.

## Proof strategy
`invD` is `persD` with one more range written, so each fact is the closed form of a write
(`DSet.has_write_iff`) and linear arithmetic. The tactics are macros: they try the few ways to close
a goal, in an order in which none can loop.

## Assumptions
The names in a goal are written out, or are covered by a hypothesis in the context: `var_ok` needs
`∀ y, y ≠ "vk" → L.varFree y = true`, `slot` the facts `IsMain L m` and `m.ok = true`.

## References
`docs/COVERAGE.md` §3; `Midfall/Proofs/Coverage/Sections/Slots.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-! ### The scratch of the inversion -/

section
variable {L : Layout} {m : MainMap}

/-- **The slots of `persD`, and the first `w` words of the inversion's scratch.** The slot bound of
    the Lagrange section and of the accumulator's check. -/
def invD (L : Layout) (w : Nat) : DSet := (persD L false).write L "inv" 0 w

/-- The scratch starts where `data` ends. -/
theorem invZone (h : IsMain L m) (hm : m.ok = true) :
    (L.region "vk").base + 32 * (L.region "vk").words ≤ (L.region "data").base ∧
    (L.region "data").base + 32 * (L.region "data").words ≤ (L.region "inv").base ∧
    (L.region "inv").base = (L.region "sel").base ∧ 0x80 ≤ (L.region "inv").base ∧
    (L.region "inv").base + 32 * (L.region "inv").words < 2 ^ 32 := by
  obtain ⟨z1, z2⟩ := h.zone hm
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hm
  have e : (L.region "inv").base = (L.region "sel").base := by simp only [h.inv, h.sel]
  refine ⟨z1, by rw [e]; exact z2, e, by simp only [h.inv]; omega, L.bounded _⟩

/-- A word of `data` is meaningful in `invD`. -/
theorem invD_data (h : IsMain L m) (hm : m.ok = true) {w i : Nat}
    (hi : i < (L.region "data").words) : (invD L w).has L "data" i = true := by
  have := invZone h hm
  rw [invD, DSet.has_write_iff]
  exact Or.inr ⟨persD_data h hm false hi, by omega⟩

/-- A word of the payload is meaningful in `invD`. -/
theorem invD_vk (h : IsMain L m) (hm : m.ok = true) {w i : Nat}
    (hi : i < (L.region "vk").words) : (invD L w).has L "vk" i = true := by
  have := invZone h hm
  rw [invD, DSet.has_write_iff]
  exact Or.inr ⟨persD_vk h hm false hi, by omega⟩

/-- A written word of the scratch is meaningful in `invD`. -/
theorem invD_inv {w i : Nat} (hi : i < w) : (invD L w).has L "inv" i = true := by
  rw [invD, DSet.has_write_iff]
  exact Or.inl ⟨rfl, by omega, by omega⟩

/-- `invD` has the slots of `persD`. -/
theorem persD_invD (h : IsMain L m) (hm : m.ok = true) {w : Nat}
    (hw : w ≤ (L.region "inv").words) : DLe L (persD L false) (invD L w) := by
  have := invZone h hm
  refine persD_write h hm (DLe.refl _ _) _ _ _ (Or.inr (Or.inr (Or.inr ?_)))
  simp only [Layout.addr, Bool.false_eq_true, ite_false]
  omega

/-- A slot of `invD` is a written word of the scratch or a slot of `persD`. -/
theorem invD_elim {w : Nat} {r : RegionName} {i : Nat} (hh : (invD L w).has L r i = true) :
    (r = "inv" ∧ i < w) ∨ (persD L false).has L r i = true := by
  rw [invD, DSet.has_write_iff] at hh
  rcases hh with ⟨e, _, hi⟩ | ⟨hh, _⟩
  · exact Or.inl ⟨e, by omega⟩
  · exact Or.inr hh

/-- Fewer written words are a lower bound. -/
theorem invD_mono (h : IsMain L m) (hm : m.ok = true) {w w' : Nat} (hw : w ≤ w')
    (hw' : w' ≤ (L.region "inv").words) : DLe L (invD L w) (invD L w') := by
  intro r j hj
  rcases invD_elim hj with ⟨rfl, hj⟩ | hj
  · exact invD_inv (by omega)
  · exact persD_invD h hm hw' _ _ hj

/-- **Writing `k` words of the scratch from word `i ≤ w` on**: the first `w'` words are written. -/
theorem invD_write (h : IsMain L m) (hm : m.ok = true) {D : DSet} {w w' i k : Nat}
    (hD : DLe L (invD L w) D) (hw : w ≤ (L.region "inv").words) (hi : i ≤ w)
    (hw' : w' ≤ w ∨ w' ≤ i + k) (hk : i + k ≤ (L.region "inv").words) :
    DLe L (invD L w') (D.write L "inv" i k) := by
  intro r j hj
  have hz := invZone h hm
  rcases invD_elim hj with ⟨rfl, hj⟩ | hj
  · rw [DSet.has_write_iff]
    by_cases hin : i ≤ j ∧ j < i + k
    · exact Or.inl ⟨rfl, hin⟩
    · exact Or.inr ⟨hD _ _ (invD_inv (by omega)), by omega⟩
  · refine persD_write h hm ((persD_invD h hm hw).trans hD) "inv" i k
      (Or.inr (Or.inr (Or.inr ?_))) _ _ hj
    simp only [Layout.addr, Bool.false_eq_true, ite_false]
    omega

/-- **Writing words of `data`** keeps `invD`. -/
theorem invD_write_data (h : IsMain L m) (hm : m.ok = true) {D : DSet} {w i k : Nat}
    (hD : DLe L (invD L w) D) (hw : w ≤ (L.region "inv").words)
    (hk : i + k ≤ (L.region "data").words) : DLe L (invD L w) (D.write L "data" i k) := by
  intro r j hj
  have hz := invZone h hm
  rcases invD_elim hj with ⟨rfl, hw'⟩ | hj
  · rw [DSet.has_write_iff]
    exact Or.inr ⟨hD _ _ (invD_inv hw'), by omega⟩
  · exact persD_write h hm ((persD_invD h hm hw).trans hD) "data" i k (Or.inl ⟨rfl, hk⟩) _ _ hj

end

/-- **Writing words of `data`** keeps `persD` without the selector sums. -/
theorem persD_write_data {L : Layout} {m : MainMap} (h : IsMain L m) (hm : m.ok = true) {i k : Nat}
    (hk : i + k ≤ (L.region "data").words) :
    DLe L (persD L false) ((persD L false).write L "data" i k) :=
  persD_write h hm (DLe.refl _ _) "data" i k (Or.inl ⟨rfl, hk⟩)

/-! ### Tactics for the side conditions -/

/-- `mem_ns` closes `x ∈ …`, `x ∉ …` for scopes and flag lists written out with a tail, from the
    facts in the context. -/
macro "mem_ns" : tactic => `(tactic| (simp [*]; done))

/-- `var_ok` closes `C.L.varFree x = true` for a name written out, from the hypothesis that every
    name but `vk` is free. -/
macro "var_ok" : tactic =>
  `(tactic| exact (by assumption : ∀ y, y ≠ "vk" → Layout.varFree _ y = true) _ (by decide))

/-- `num` closes an equation between two words given by numbers. (`rfl` comes last: on numbers with
    variables it can exhaust the recursion depth, which `first` does not catch.) -/
macro "num" : tactic =>
  `(tactic| first
      | exact congrArg (BitVec.ofNat 256) (by omega)
      | exact (bv_sub (by omega)).trans (congrArg (BitVec.ofNat 256) (by omega))
      | rfl)

/-- `ev` closes `e.stat K = some (ofNat v)` for `K` written out: it evaluates the expression and
    compares the two numbers with `omega`. -/
macro "ev" : tactic =>
  `(tactic| (simp only [AExpr.stat, look_cons, String.reduceEq, ite_true, ite_false, Op2.eval,
      BitVec.ofNat_add_ofNat, Option.some.injEq, Layout.addr] <;> num))

/-- `slot` closes `D.has L r i = true` for the slot bounds of this file. -/
macro "slot" : tactic =>
  `(tactic| first
      | exact invD_data (by assumption) (by assumption) (by omega)
      | exact invD_inv (by omega)
      | exact invD_vk (by assumption) (by assumption) (by omega)
      | exact persD_data (by assumption) (by assumption) _ (by omega)
      | exact persD_vk (by assumption) (by assumption) _ (by omega))

/-- `aok` proves the expression check, for scopes, known values and slot bounds written out. The
    rules are first matched on the head of the expression only (`with_reducible`): to unfold the
    check on numbers with variables can exhaust the recursion depth, as in `num`. The last six
    lines are for an expression whose head is behind a definition. -/
macro "aok" : tactic =>
  `(tactic| repeat' first
      | with_reducible refine ok_op3 ?_ ?_ ?_
      | with_reducible refine ok_op2 ?_ ?_
      | with_reducible refine ok_op1 ?_
      | with_reducible refine ok_cd ?_
      | (with_reducible refine ok_var ?_
         mem_ns)
      | (with_reducible refine ok_load ?_ ?_ ?_ ?_
         rotate_left 1
         · ev
         · omega
         · slot)
      | exact rfl
      | refine ok_op3 ?_ ?_ ?_
      | refine ok_op2 ?_ ?_
      | refine ok_op1 ?_
      | refine ok_cd ?_
      | refine ok_var (by mem_ns)
      | refine ok_load ?_ (by ev) (by omega) (by slot))

/-- `kle [facts]` closes `KLe K' K` for lists written out: each entry of `K'` is looked up. -/
macro "kle" " [" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (refine KLe.of_forall ?_
             simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
               and_true]
             try simp only [look_scopeK, look_kset, look_cons, List.mem_cons, List.mem_append,
               List.cons_append, List.nil_append, String.reduceEq, true_or, or_true, or_false,
               false_or, ite_true, ite_false, Option.some.injEq, true_and, and_true, Layout.addr,
               $xs,*]
             try (repeat' refine And.intro ?_ ?_) <;> num))

/-! ### One tactic per statement

Each takes the first statement off the list, in a goal `Acc …` or `AccV …`, and leaves the rest. -/

/-- `step r` applies the triple `r` to the first statement of the list. -/
macro "step" r:term : tactic =>
  `(tactic| first | refine AccV.cons' $r ?_ | refine Acc.cons $r ?_)

/-- `slet v`: `let x := e`, where `e` is known to be the number `v`. -/
macro "slet" v:term:max : tactic =>
  `(tactic| (step (Acc1.letV $v ?_ ?_ ?_ ?_ ?_)
             · aok
             · ev
             · mem_ns
             · var_ok
             · mem_ns))

/-- `sletU`: `let x := e`, where `e` is not known. -/
macro "sletU" : tactic =>
  `(tactic| (step (Acc1.letU ?_ ?_ ?_ ?_ ?_)
             · aok
             · mem_ns
             · var_ok
             · mem_ns
             · simp [look_cons]))

/-- `sset v`: `x := e`, where `e` is known to be the number `v` and `x` is no flag. -/
macro "sset" v:term:max : tactic =>
  `(tactic| (step (Acc1.setV $v ?_ ?_ ?_ ?_ ?_)
             · aok
             · ev
             · mem_ns
             · var_ok
             · mem_ns))

/-- `ssetU`: `x := e`, where `e` is not known. -/
macro "ssetU" : tactic =>
  `(tactic| (step (Acc1.setU ?_ ?_ ?_ ?_ ?_)
             · aok
             · mem_ns
             · var_ok
             · first
                 | (simp [isFlagE]; done)
                 | (simp [*]; done)
             · simp [look_cons]))

/-- `sstore hD`: `mstore` of a word; `hD` says which slots are kept as the bound. -/
macro "sstore" hD:term:max : tactic =>
  `(tactic| (step (Acc1.storeS ?_ ?_ ?_ ?_ (IsMain.isRom (by assumption) (by decide)) $hD)
             · aok
             · aok
             · ev
             · omega))

/-- `scall hD`: a flag call; `hD` says which slots are kept as the bound. -/
macro "scall" hD:term:max : tactic =>
  `(tactic| (step (Acc1.callFlagS ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun j hj => ?_) (fun j hj => ?_)
               (IsMain.isRom (by assumption) (by decide)) $hD)
             · mem_ns
             · var_ok
             · simp [look_cons]
             · aok
             · aok
             · ev
             · ev
             · omega
             · omega
             · slot
             · slot))

end Midfall.Proofs.Coverage
