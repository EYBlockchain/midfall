import Midfall.Proofs.Algebra.Field.Word
import Midfall.Proofs.Algebra.Stages.QuotientAdds

/-!
# Midfall.Proofs.Algebra.Stages.QuotientSum: the two ways to add up the families' identities

## Purpose
The permutation argument, the lookups and the trash arguments ("the families") are printed by the
same emitters in the interpreter's block and in the direct quotient, except for the lines that add
an identity to the main sum (`familyFoldPC`):
* `Folding.horner`: `A := A · y + v`;
* `Folding.weighted m`: `A := A + y^(m-1-j) · v` for identity `j` of `m`, with the power from a
  table.

This file says what the main sum is in both cases (`SumAt`) and proves one law for both
(`familyFold_adds`). Every theorem on a family is stated with `SumAt` for any way to fold and proved
once. Layer: algebra (SPEC §10).

## Main definitions
* `SumAt F y n x σ`: **after `n` identities the main sum is `x`**, in the way `F` to keep it.
* `Fits F n`: `F` has room for `n` identities. `FoldScope F y V`: what the fold reads from the
  variables, beside `r`. `HelpOk F σ`: what the helper `q_pow5` reads from the store.
* `Folds`, `FoldsPiece`: `Adds` and `AddsPiece` (`QuotientAdds.lean`) for this sum.
* `numerW`, `stackPW`, `famW`: **the slots that a family changes**, `numer[0]` and the scratch
  memory.

## Main statements
* `familyFold_adds`: **the lines of the fold add one identity**, in both ways.
* `SumAt.scratch`: the scratch memory is not part of the sum.
* `foldBlock_adds`: a block that computes a value in the scratch memory and folds it.
* `mainFold_sem`: the store after the two lines `A := A · y`, `A := A + v`.

## Proof strategy
For `weighted m` the word `numer[0]` is `x · y^(m-n)` after `n` identities with the sum `x`: the sum
as it will be after `m` identities if all others are 0. Adding `y^(m-1-n) · v` makes it
`(x·y + v) · y^(m-(n+1))`.

## Assumptions
None.

## Not covered
The accumulators of the interpreter's block, of which `numer[0]` is one: `QuotientRel.lean`
(`FoldsPiece.onAccs`). The families themselves: `Stages/Quotient/`.

## References
`Midfall/Ir/Blocks/Quotient/Steps.lean` (`Folding`); PLAN §3, decision 107; ADR 0009.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Proofs.Algebra

/-! ### Slots -/

/-- The first `n` words of the stack region. -/
def stackPW (n : Nat) (k : Slot) : Prop := ∃ i < n, k = .mem "stack" i

/-- The main accumulator. -/
def numerW (k : Slot) : Prop := k = .mem "numer" 0

/-- **The slots that a family may change**: the main accumulator and the stack region, which is the
    scratch memory of the families' tables. No bucket (`sel`), no power of `y` (`spow`), no word of
    `data` or `msm`. -/
def famW (k : Slot) : Prop := numerW k ∨ ∃ i, k = .mem "stack" i

/-- The first words of the stack region are slots of a family. -/
theorem famW_stack {n : Nat} {k : Slot} (h : stackPW n k) : famW k :=
  .inr (h.imp fun _ h => h.2)

/-- No family writes the region `data`. -/
theorem famW_data (i : Nat) : ¬ famW (.mem "data" i) := by simp [famW, numerW]

/-! ### The sum -/

/-- **After `n` identities the main sum is `x`**, where a further identity `v` makes it `x·y + v`.

    In words: with `horner` the word `numer[0]` is the sum. With `weighted m` it is the sum times
    `y^(m-n)`, so after all `m` identities it is the sum; and the table of powers has `y^k` for
    `k < m`; and the word `msm[1]` has the modulus `r`, which the helper `q_pow5` of the direct
    quotient reads. -/
def SumAt (F : Folding) (y : Fr r) (n : Nat) (x : Fr r) (σ : Store) : Prop :=
  match F with
  | .horner => σ (.mem "numer" 0) = wd x
  | .weighted m => σ (.mem "numer" 0) = wd (x * y ^ (m - n)) ∧
      (∀ k < m, σ (.mem "spow" k) = wd (y ^ k)) ∧ σ (.mem "msm" 1) = rW

/-- **There is room for `n` identities**: with `weighted m`, `n` is at most `m`. -/
def Fits (F : Folding) (n : Nat) : Prop :=
  match F with
  | .horner => True
  | .weighted m => n ≤ m

/-- Fewer identities have room too. -/
theorem Fits.le {F : Folding} {n k : Nat} (h : Fits F n) (hk : k ≤ n) : Fits F k := by
  cases F with
  | horner => trivial
  | weighted m => exact Nat.le_trans hk h

/-- **What the fold reads from the variables**, beside `r`: with `horner` the challenge `y`. In the
    functions of the direct quotient `y` is no variable. -/
def FoldScope (F : Folding) (y : Fr r) (V : Vars) : Prop :=
  match F with
  | .horner => look V "y" = some (wd y)
  | .weighted _ => True

/-- The fold reads only the variable `y`. -/
theorem FoldScope.of_look {F : Folding} {y : Fr r} {V V' : Vars} (h : FoldScope F y V)
    (e : look V' "y" = look V "y") : FoldScope F y V' := by
  cases F with
  | horner => exact e.trans h
  | weighted m => trivial

/-- **What the helper `q_pow5` reads from the store**: in the direct quotient the modulus, at
    `msm[1]`; in the interpreter's block nothing. -/
def HelpOk (F : Folding) (σ : Store) : Prop :=
  match F with
  | .horner => True
  | .weighted _ => σ (.mem "msm" 1) = rW

/-- A store with a sum has what the helper reads. -/
theorem SumAt.helpOk {F : Folding} {y : Fr r} {n : Nat} {x : Fr r} {σ : Store}
    (h : SumAt F y n x σ) : HelpOk F σ := by
  cases F with
  | horner => trivial
  | weighted m => exact h.2.2

/-- Writes to the scratch memory keep what the helper reads. -/
theorem HelpOk.scratch {F : Folding} {σ σ' : Store} (h : HelpOk F σ)
    (hf : ∀ k, (∀ i, k ≠ .mem "stack" i) → σ' k = σ k) : HelpOk F σ' := by
  cases F with
  | horner => trivial
  | weighted m => exact (hf _ (by simp)).trans h

/-- **The sum survives every write to the scratch memory.** -/
theorem SumAt.scratch {F : Folding} {y : Fr r} {n : Nat} {x : Fr r} {σ σ' : Store}
    (h : SumAt F y n x σ) (hf : ∀ k, (∀ i, k ≠ .mem "stack" i) → σ' k = σ k) :
    SumAt F y n x σ' := by
  cases F with
  | horner => exact (hf _ (by simp)).trans h
  | weighted m =>
    exact ⟨(hf _ (by simp)).trans h.1, fun k hk => (hf _ (by simp)).trans (h.2.1 k hk),
      (hf _ (by simp)).trans h.2.2⟩

/-! ### The numbers -/

/-- **The number `k` of an identity in the code is right for its place `n`**: with `weighted m` the
    two are equal; with `horner` the code does not use the number. -/
def NumAt (F : Folding) (k n : Nat) : Prop :=
  match F with
  | .horner => True
  | .weighted _ => k = n

/-- An equal number is right. -/
theorem NumAt.of_eq {F : Folding} {k n : Nat} (h : k = n) : NumAt F k n := by
  cases F with
  | horner => trivial
  | weighted m => exact h

/-- A number is right for itself. -/
theorem NumAt.refl (F : Folding) (n : Nat) : NumAt F n n := .of_eq rfl

/-- Room for `j` identities from the place `n` on is room for `j` from the number `k` on, if `k` is
    right for `n`. -/
theorem Fits.at {F : Folding} {k n j : Nat} (h : Fits F (n + j)) (hk : NumAt F k n) :
    Fits F (k + j) := by
  cases F with
  | horner => trivial
  | weighted m => cases hk; exact h

/-- Outside of a loop the number at a site is the number written there. -/
@[simp] theorem ix_none (b : Nat) : (FoldSite.mk b none).ix = b := rfl

/-! ### The law -/

section Fold
variable (C : Ctx) (env : ExecEnv) (ω : Oracle)

/-- **The two lines `A := A · y`, `A := A + v`** (`mainFoldPC`), for the value `v` of any expression
    `e` that does not change when the accumulator does (`he`). Used by `familyFold_adds` and by
    `mainFold_adds` (`QuotientRel.lean`). -/
theorem mainFold_sem (M : MainMap) {e : PExpr} {y v x : Fr r} {V : Vars} {σ : Store}
    (hr : look V "r" = some rW) (hy : look V "y" = some (wd y)) (hx : σ (.mem "numer" 0) = wd x)
    (he : ∀ w, e.toAExpr.eval env V (σ.set (.mem "numer" 0) w) = wd v) :
    semL C env ω (toACodeL (mainFoldPC M e)) V σ =
      .next V ((σ.set (.mem "numer" 0) (wd (x * y))).set (.mem "numer" 0) (wd (x * y + v))) := by
  simp [mainFoldPC, advancePC, toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr,
    AExpr.eval, pmulmod, pm, pv, hr, hy, hx, he, wd_mul]
  congr 1
  rw [show (σ.set (.mem "numer" 0) (wd (x * y))) (.mem "numer" 0) = wd (x * y) by
    simp [Store.set], wd_add]

/-- **The lines of the fold add one identity**, in both ways to fold.

    In words: let the variable `v` have the value `e`, let the number at the site be `n`, let there
    be room for `n + 1` identities, and let the main sum be `x` after `n` identities. Then the lines
    end normally with the same variables, the main sum is `x·y + e` after `n + 1` identities, and
    only the word `numer[0]` has changed.

    Used by every theorem on an identity of a family. -/
theorem familyFold_adds (M : MainMap) {F : Folding} {s : FoldSite} {v : String} {y x e : Fr r}
    {n : Nat} {V : Vars} {σ : Store} (hr : look V "r" = some rW) (hy : FoldScope F y V)
    (hv : look V v = some (wd e)) (hs : NumAt F s.ix n) (hn : Fits F (n + 1))
    (hx : SumAt F y n x σ) :
    ∃ σ', semL C env ω (toACodeL (familyFoldPC M F s v)) V σ = .next V σ' ∧
      SumAt F y (n + 1) (x * y + e) σ' ∧ ∀ k, k ≠ .mem "numer" 0 → σ' k = σ k := by
  -- Strategy: `horner` is `mainFold_sem`. For `weighted m` the word read from the table is
  -- `y^(m-1-n)`, and `y^(m-n)` is this power times `y`.
  cases F with
  | horner =>
    refine ⟨_, mainFold_sem C env ω M (v := e) hr hy hx fun w => ?_, ?_, fun k hk => ?_⟩
    · simp [PExpr.toAExpr, AExpr.eval, hv]
    · simp only [SumAt, Store.set, ite_true]
    · simp [Store.set, hk]
  | weighted m =>
    obtain ⟨h1, h2, h3⟩ := hx
    replace hn : n + 1 ≤ m := hn
    replace hs : s.ix = n := hs
    have h4 : σ (.mem "spow" (m - 1 - s.ix)) = wd (y ^ (m - 1 - n)) := by
      rw [hs]; exact h2 _ (by omega)
    have h5 : x * y ^ (m - n) + y ^ (m - 1 - n) * e = (x * y + e) * y ^ (m - (n + 1)) := by
      rw [show m - n = m - 1 - n + 1 by omega, show m - (n + 1) = m - 1 - n by omega]; ring
    refine ⟨σ.set (.mem "numer" 0) (wd ((x * y + e) * y ^ (m - (n + 1)))), ?_, ⟨?_, fun k hk => ?_,
      ?_⟩, fun k hk => ?_⟩
    · simp [familyFoldPC, weightPX, toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr,
        AExpr.eval, pmulmod, pv, hr, hv, h1, h4, wd_mul, wd_add, h5]
    · simp [Store.set]
    · simpa [Store.set] using h2 k hk
    · simpa [Store.set] using h3
    · simp [Store.set, hk]

end Fold

/-! ### The forms of the statements on a family -/

/-- **A part of a family adds the values `vs`** to the main sum, as identities from number `n` on
    (`Adds`). -/
abbrev Folds (F : Folding) (y : Fr r) (W : Slot → Prop) (In Out : Store → Prop) (n : Nat)
    (vs : List (Fr r)) (I O : Vars → Prop) (m : Meaning) : Prop :=
  Adds (fun x v : Fr r => x * y + v) (SumAt F y) W In Out n vs I O m

/-- **A body of a family adds the values `vs`** to the main sum, as identities from number `n` on,
    keeps the variables, and changes only the main accumulator and the scratch memory. -/
abbrev FoldsPiece (F : Folding) (y : Fr r) (In : Store → Prop) (n : Nat) (vs : List (Fr r))
    (m : Meaning) : Prop :=
  AddsPiece (fun x v : Fr r => x * y + v) (SumAt F y) (FoldScope F y) famW In n vs m

/-- **The number of the first identity may be another one, if the code does not use it.** -/
theorem Folds.at {F : Folding} {y : Fr r} {W : Slot → Prop} {In Out : Store → Prop} {n k : Nat}
    {vs : List (Fr r)} {I O : Vars → Prop} {m : Meaning} (h : Folds F y W In Out k vs I O m)
    (hn : NumAt F k n) : Folds F y W In Out n vs I O m := by
  cases F with
  | horner => exact h
  | weighted m => cases hn; exact h

/-- **A part that adds no identity**: it writes the scratch memory only. -/
theorem Folds.of_run {F : Folding} {y : Fr r} {W : Slot → Prop} {In Out : Store → Prop} {n : Nat}
    {I O : Vars → Prop} {m : Meaning} (hW : ∀ k, W k → ∃ i, k = .mem "stack" i)
    (h : ∀ V σ, I V → In σ → HelpOk F σ →
      ∃ V' σ', m V σ = .next V' σ' ∧ O V' ∧ Out σ' ∧ ∀ k, ¬ W k → σ' k = σ k) :
    Folds F y W In Out n [] I O m := by
  intro x V σ hV hi ha
  obtain ⟨V', σ', e, h1, h2, h3⟩ := h V σ hV hi ha.helpOk
  exact ⟨V', σ', e, h1, h2, ha.scratch fun k hk => h3 k fun h => (hW k h).elim hk, h3⟩

/-- **A block that computes a value and folds it.** If the lines `pre` end with the value `e` in the
    variable `v`, leave `r` and `y` as they were, and change only the slots `W` of the scratch
    memory, then the block adds the identity `e` and forgets its variables.

    `h` has two more hypotheses for the lines: the inputs are in the store, and so is what the
    helper `q_pow5` reads.

    Used by `lkChunk_adds`, `lkEnds_adds` and `trashTerm_adds`. -/
theorem foldBlock_adds {F : Folding} {W : Slot → Prop} {In : Store → Prop} {y e : Fr r} {V1 : Vars}
    {s : FoldSite} (C : Ctx) (env : ExecEnv) (ω : Oracle) (M : MainMap) (pre : List PCode)
    (v : String) (hW : ∀ k, W k → ∃ i, k = .mem "stack" i) (hr : look V1 "r" = some rW)
    (hy : FoldScope F y V1) (hn : Fits F (s.ix + 1))
    (h : ∀ σ, In σ → HelpOk F σ → ∃ A σ',
      semL C env ω (toACodeL pre) V1 σ = .next (A ++ V1) σ' ∧
        look (A ++ V1) "r" = look V1 "r" ∧ look (A ++ V1) "y" = look V1 "y" ∧
        look (A ++ V1) v = some (wd e) ∧ ∀ k, ¬ W k → σ' k = σ k) :
    Folds F y (fun k => W k ∨ numerW k) In (fun _ => True) s.ix [e] (· = V1) (· = V1)
      (semL C env ω (toACodeL [.block (pre ++ familyFoldPC M F s v)])) := by
  rintro x _ σ rfl hi ha
  obtain ⟨A, σ₁, e1, h1, h2, hv, f1⟩ := h σ hi ha.helpOk
  obtain ⟨σ₂, e2, a2, f2⟩ := familyFold_adds C env ω M (h1.trans hr) (hy.of_look h2) hv (.refl ..)
    hn (ha.scratch fun k hk => f1 k fun h => (hW k h).elim hk)
  refine ⟨_, σ₂, ?_, rfl, trivial, a2, fun k hk => ?_⟩
  · simp only [toACodeL, PCode.toACode]
    rw [semL_single, ACode.sem, toACodeL_append, semL_append_next _ e1]
    refine (congrArg (blockRes _) e2).trans ?_
    simp [blockRes, restoreV]
  · exact (f2 k fun h => hk (.inr h)).trans (f1 k fun h => hk (.inl h))

end Midfall.Proofs.Algebra.Stages
