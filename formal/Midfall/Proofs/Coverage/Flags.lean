import Midfall.Proofs.Coverage.Triples

/-!
# Midfall.Proofs.Coverage.Flags: flag-free code keeps a clean state clean

## Purpose
The check accepts `return` only on a clean path (no failure untested). A block proved with the usual
lower bounds, which carry no flag information (`botF`), therefore cannot be followed by `return`.
This file proves the frame lemma for the `clean` field: code that makes no flag call (`noFlag`)
keeps a clean state clean, on both exits; and lifts it to triples (`Acc.clean`). With it a
composition proves its blocks from flag-free lower bounds and still ends in `return`. Layer:
coverage (SPEC §3, §11).

The frame holds for `clean`, not for the flags: a `let` of a flag expression changes the flags,
so a frame for both is false (SPEC §18.8). A loop that keeps a failure flag uses the cursor
rule's flag list instead (`Midfall.Proofs.Coverage.Acc1.forCursorPostF`).

## Main definitions
* `ClO`, `ClR`: every state an optional exit, or both exits of a result, hold is clean.
* `Cl1`, `ClL`: flag-free code keeps clean exits clean (a statement, a list).
* `clS S`: `S` made clean.

## Main statements
* `check_clean`, `checkL_clean`: **flag frame**: flag-free code checked from a clean state has
  only clean exits.
* `Acc.clean`, `Acc1.clean`: **the clean upgrade of a triple**: flag-free code accepted from a
  lower bound `S` is accepted from `S` made clean, and ends clean.
* `noFlagL_of_forall`, `noFlagL_append`, `noFlagL_rangeMap`, `noFlagL_flatMap`: `noFlag` of the
  lists builders produce.

## Proof strategy
Structural recursion on the code, as `check_mono`, following the check's cases; joins of clean
exits are clean (`ClO.of_joinO`), leaving a block keeps them (`ClR.of_exitBlock`), and the loop
part by induction on the iterations (`loopChk_clean`). At a call, `callClean` keeps the caller's
`clean` when the instance is flag-free.

## Assumptions
None.

## References
SPEC §18.7 ("A triple could not promise that no failure is pending"), §18.8; PLAN §3 decisions 44
and 46. Proved in the slice (SPEC §18.8) and moved here.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-- Every state an optional exit holds is clean. -/
def ClO (o : Option SState) : Prop := ∀ S, o = some S → S.clean = true

/-- Both exits of a check result are clean. -/
def ClR (R : CRes) : Prop := ClO R.nx ∧ ClO R.lv

/-- No exit is clean vacuously. -/
theorem ClO.none : ClO none := fun _ h => by cases h

/-- A clean state. -/
theorem ClO.some {S : SState} (h : S.clean = true) : ClO (some S) := fun _ e => by cases e; exact h

/-- Leaving a block keeps clean exits clean. -/
theorem ClR.of_exitBlock {ns : List String} {R R' : CRes} (hR : ClR R)
    (h : exitBlock ns R = .ok R') : ClR R' := by
  -- Strategy: unfold `exitBlock` and `exitTo`; the restricted state keeps `clean`.
  unfold Midfall.Ir.exitBlock at h
  split at h
  · cases h; exact ⟨ClO.none, hR.2⟩
  · rename_i S' hS
    unfold Except.map at h
    split at h
    · cases h
    · rename_i v hv
      cases h
      unfold exitTo at hv
      split at hv
      · cases hv; exact ⟨ClO.some (hR.1 S' hS), hR.2⟩
      · cases hv

/-- Joining clean exits gives a clean exit. -/
theorem ClO.of_joinO {L : Layout} {a b o : Option SState} (ha : ClO a) (hb : ClO b)
    (h : joinO L a b = .ok o) : ClO o := by
  -- Strategy: unfold `joinO` and `joinS`; the join is clean when both sides are.
  unfold Midfall.Ir.joinO at h
  split at h
  · cases h; exact hb
  · cases h; exact ha
  · rename_i x y
    unfold Except.map at h
    split at h
    · cases h
    · rename_i v hv
      cases h
      unfold joinS at hv
      split at hv
      · cases hv; exact ClO.some (by simp [ha x rfl, hb y rfl])
      · cases hv

/-- The loop part of the check keeps clean exits clean when each iteration's body and post block
    do (from a clean head). -/
theorem loopChk_clean (L : Layout) (c : AExpr) (chkB chkP : Nat → SState → Except CErr CRes)
    (m : Nat) (hB : ∀ i T R, i < m → T.clean = true → chkB i T = .ok R → ClR R)
    (hP : ∀ i T R, i < m → T.clean = true → chkP i T = .ok R → ClR R) :
    ∀ k i S acc R, i + k ≤ m → S.clean = true → ClO acc →
      loopChk L c chkB chkP k i S acc = .ok R → ClR R := by
  -- Strategy: induction on the iterations left, following `loopChk`'s cases.
  intro k
  induction k with
  | zero =>
      intro i S acc R _ hS ha h
      simp only [loopChk] at h
      split at h
      · cases h; exact ⟨ClO.some hS, ha⟩
      · exact absurd (atE_ok h) fail_ne
  | succ k ih =>
      intro i S acc R hi hS ha h
      simp only [loopChk] at h
      split at h
      · split at h
        · split at h
          · obtain ⟨Rb, h1, h⟩ := bindE_ok h
            have hb := hB i S Rb (by omega) hS (atE_ok h1)
            obtain ⟨acc', h2, h⟩ := bindE_ok h
            have ha' := ClO.of_joinO ha hb.2 h2
            split at h
            · cases h; exact ⟨ClO.none, ha'⟩
            · rename_i Sb hSb
              obtain ⟨Rp, h3, h⟩ := bindE_ok h
              have hp := hP i Sb Rp (by omega) (hb.1 Sb hSb) (atE_ok h3)
              split at h
              · exact absurd (atE_ok h) fail_ne
              · split at h
                · cases h; exact ⟨ClO.none, ha'⟩
                · rename_i Sp hSp
                  exact ih (i + 1) Sp acc' R (by omega) (hp.1 Sp hSp) ha' h
          · exact absurd (atE_ok h) fail_ne
        · exact absurd (atE_ok h) fail_ne
      · exact absurd (atE_ok h) fail_ne

/-- Flag-free code keeps clean exits clean (one statement). -/
def Cl1 (C : Ctx) (x : ACode) : Prop :=
  ∀ fs S R, x.noFlag = true → S.clean = true → x.check C fs S = .ok R → ClR R

/-- Flag-free code keeps clean exits clean (a list, from any index). -/
def ClL (C : Ctx) (cs : List ACode) : Prop :=
  ∀ fs S k R, noFlagL cs = true → S.clean = true → checkL C fs S k cs = .ok R → ClR R

mutual
/-- **Flag frame, one statement**: code that makes no flag call (`noFlag`, which includes the
    instance of every helper call), checked from a clean state, has only clean exits.

    Hypotheses (inside `Cl1`): `noFlag` (a flag call ends unclean); the start state is clean.

    What it does not say: anything about the flags themselves (a `let` of a flag expression
    changes them).

    Proof: structural recursion as `check_ext`. Used by `Acc.clean`, `Acc1.clean`. -/
theorem check_clean (C : Ctx) : (x : ACode) → Cl1 C x
  -- Strategy: one case per statement, following the check. (1) Statements without sub-code end
  -- clean or have no normal exit. (2) Flag calls are excluded by `noFlag`.
  -- (3) Blocks and `if`: the body starts clean (`bodyS`, `skipS` keep `clean`), the
  -- exit by `ClR.of_exitBlock`, the join by `ClO.of_joinO`. (4) Loops by `loopChk_clean`.
  -- (5) Helper calls: `callClean` keeps the caller's `clean` when the instance is flag-free.
  | .letE _ _ | .assign _ _ => fun _ S R _ hS h => by
      simp only [ACode.check] at h
      split at h
      · cases h; exact ⟨ClO.some hS, ClO.none⟩
      · split at h <;> (try split at h) <;> cases h
  | .let0 _ => fun _ S R _ hS h => by
      simp only [ACode.check] at h
      split at h
      · cases h; exact ⟨ClO.some hS, ClO.none⟩
      · cases h
  | .store .. | .copyCd .. | .copyM .. | .callRevert .. => fun _ S R _ hS h => by
      simp only [ACode.check] at h
      iterate 4 all_goals (try split at h)
      all_goals (cases h; try exact ⟨ClO.some hS, ClO.none⟩)
  | .revert0 | .ret .. => fun _ _ R _ hS h => by
      simp only [ACode.check] at h
      iterate 2 all_goals (try split at h)
      all_goals (cases h; try exact ⟨ClO.none, ClO.none⟩)
  | .leave => fun fs S R _ hS h => by
      simp only [ACode.check] at h
      split at h
      · cases h
      · split at h
        · cases h; exact ⟨ClO.none, ClO.some hS⟩
        · cases h
  | .callFlag .. => fun _ _ _ hn _ _ => by simp [ACode.noFlag] at hn
  | .codeCopy .. | .pop .. => fun _ S R _ hS h => by
      simp only [ACode.check] at h
      iterate 2 all_goals (try split at h)
      all_goals (cases h; try exact ⟨ClO.some hS, ClO.none⟩)
  | .switch e n key arm => fun fs S R hn hS h => by
      simp only [ACode.noFlag, List.all_eq_true, List.mem_range] at hn
      simp only [ACode.check] at h
      split at h
      · exact absurd h fail_ne
      · split at h
        · rename_i v _
          obtain ⟨R1, h1, h⟩ := bindE_ok h
          exact ClR.of_exitBlock (checkL_clean C _ fs S 0 R1
            (hn _ (by have := selSw_le n key v; omega)) hS h1) h
        · exact absurd h fail_ne
  | .block b => fun fs S R hn hS h => by
      simp only [ACode.check] at h
      obtain ⟨R1, h1, h⟩ := bindE_ok h
      exact ClR.of_exitBlock (checkL_clean C b fs S 0 R1 (by simpa [ACode.noFlag] using hn) hS h1) h
  | .ifNZ c b => fun fs S R hn hS h => by
      have hb : noFlagL b = true := by simpa [ACode.noFlag] using hn
      have hbS : (bodyS S c).clean = true := by unfold bodyS; split <;> simp [hS]
      have hsS : (skipS S c).clean = true := by unfold skipS; split <;> simp [hS]
      simp only [ACode.check] at h
      split at h
      · exact absurd h fail_ne
      · split at h
        · split at h
          · obtain ⟨R1, h1, h⟩ := bindE_ok h
            exact ClR.of_exitBlock (checkL_clean C b fs _ 0 R1 hb hbS h1) h
          · cases h; exact ⟨ClO.some hsS, ClO.none⟩
        · obtain ⟨R1, h1, h⟩ := bindE_ok h
          obtain ⟨R2, h2, h⟩ := bindE_ok h
          have h2' := ClR.of_exitBlock (checkL_clean C b fs _ 0 R1 hb hbS h1) h2
          obtain ⟨nx, h3, h⟩ := bindE_ok h
          cases h
          exact ⟨ClO.of_joinO (ClO.some hsS) h2'.1 h3, h2'.2⟩
  | .forN n init c post body => fun fs S R hn hS h => by
      simp only [ACode.noFlag, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hn
      simp only [ACode.check] at h
      split at h
      · exact absurd h fail_ne
      · obtain ⟨Ri, h1, h⟩ := bindE_ok h
        have hi := checkL_clean C init fs S 0 Ri hn.1 hS h1
        split at h
        · exact absurd h fail_ne
        · split at h
          · cases h; exact ⟨ClO.none, ClO.none⟩
          · rename_i Si hSi
            obtain ⟨Rl, h2, h⟩ := bindE_ok h
            refine ClR.of_exitBlock (loopChk_clean C.L c _ _ n (fun i T R hi hT hb => ?_)
              (fun i T R hi hT hb => ?_) n 0 Si none Rl (by omega) (hi.1 Si hSi) ClO.none h2) h
            · obtain ⟨R1, h1, hb⟩ := bindE_ok hb
              exact ClR.of_exitBlock (checkL_clean C (body i) fs T 0 R1
                (hn.2 i hi).1 hT h1) hb
            · obtain ⟨R1, h1, hb⟩ := bindE_ok hb
              exact ClR.of_exitBlock (checkL_clean C (post i) fs T 0 R1
                (hn.2 i hi).2 hT h1) hb
  | .call decl rets f args inst => fun fs S R hn hS h => by
      have hi : noFlagL inst = true := by simpa [ACode.noFlag] using hn
      have hc : ∀ Sr, callClean inst S Sr = true := fun Sr => by simp [callClean, hi, hS]
      simp only [ACode.check] at h
      split at h
      · cases h
      iterate 3 (split at h; · cases h)
      obtain ⟨Rf, -, h⟩ := bindE_ok h
      obtain ⟨Rf', -, h⟩ := bindE_ok h
      obtain ⟨o, -, h⟩ := bindE_ok h
      iterate 4 all_goals (try split at h)
      all_goals (cases h; try exact ⟨ClO.none, ClO.none⟩)
      all_goals exact ⟨ClO.some (hc _), ClO.none⟩
  | .withCall decl x hv e f args inst => fun fs S R _ hS h => by
      simp only [ACode.check] at h
      iterate 7 (split at h; · cases h)
      cases decl <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> split at h
      all_goals first
        | (cases h; exact ⟨ClO.some hS, ClO.none⟩)
        | cases h
/-- **Flag frame, a list.** -/
theorem checkL_clean (C : Ctx) : (cs : List ACode) → ClL C cs
  -- Strategy: the head by `check_clean`, the rest by recursion from its clean exit; the leave
  -- exits joined by `ClO.of_joinO`.
  | [] => fun _ S _ R _ hS h => by cases h; exact ⟨ClO.some hS, ClO.none⟩
  | x :: cs => fun fs S k R hn hS h => by
      simp only [noFlagL, Bool.and_eq_true] at hn
      simp only [checkL] at h
      obtain ⟨R1, h1, h⟩ := bindE_ok h
      have h1' := check_clean C x fs S R1 hn.1 hS (atE_ok h1)
      split at h
      · cases h; exact ⟨ClO.none, h1'.2⟩
      · rename_i S1 hS1
        obtain ⟨R2, h2, h⟩ := bindE_ok h
        have h2' := checkL_clean C cs fs S1 (k + 1) R2 hn.2 (h1'.1 S1 hS1) h2
        obtain ⟨lv, h3, h⟩ := bindE_ok h
        cases h
        exact ⟨h2'.1, ClO.of_joinO h1'.2 h2'.2 h3⟩
end

/-- A clean state: `S` with no untested failure. -/
abbrev clS (S : SState) : SState := { S with clean := true }

/-- **The clean upgrade of a triple** (lists): flag-free code accepted from the lower bound `S`
    is accepted from `S` made clean, and ends above `T` made clean.

    Hypotheses: `h`, the triple from `S` (usually proved with flag-free bounds); `hn`, the code is
    flag-free.

    What it does not say: anything about the flags of the end state; the upgrade is for code
    with no flag call (a loop that keeps a failure flag uses `Acc1.forCursorPostF`).

    This is what lets blocks proved with flag-free lower bounds be followed by `return`, which
    the check accepts only on a clean path. Used by the slice's composition
    (`Midfall.Examples.slP_triple`). -/
theorem Acc.clean {C : Ctx} {fs : Option (List String)} {S T : SState} {cs : List ACode}
    (h : Acc C fs S cs T) (hn : noFlagL cs = true) : Acc C fs (clS S) cs (clS T) := by
  -- Strategy: a state above `clS S` is clean and above `S`; the triple gives the check's result,
  -- and `checkL_clean` makes its normal exit clean, hence above `clS T`.
  intro S' hS'
  have hc : S'.clean = true := hS'.fl.clean rfl
  obtain ⟨R, h1, h2, h3⟩ := h S' ⟨hS'.ns, hS'.K, hS'.D, Or.inl hc⟩
  refine ⟨R, h1, h2, ?_⟩
  have hcl := (checkL_clean C cs fs S' 0 R hn hc h1).1
  revert h3 hcl
  cases R.nx with
  | none => intro _ _; trivial
  | some X => intro h3 hcl; exact ⟨h3.ns, h3.K, h3.D, Or.inl (hcl X rfl)⟩

/-- **The clean upgrade of a triple** (one statement), as `Acc.clean`. -/
theorem Acc1.clean {C : Ctx} {fs : Option (List String)} {S T : SState} {x : ACode}
    (h : Acc1 C fs S x T) (hn : x.noFlag = true) : Acc1 C fs (clS S) x (clS T) := by
  -- Strategy: as `Acc.clean`, with `check_clean`.
  intro S' hS'
  have hc : S'.clean = true := hS'.fl.clean rfl
  obtain ⟨R, h1, h2, h3⟩ := h S' ⟨hS'.ns, hS'.K, hS'.D, Or.inl hc⟩
  refine ⟨R, h1, h2, ?_⟩
  have hcl := (check_clean C x fs S' R hn hc h1).1
  revert h3 hcl
  cases R.nx with
  | none => intro _ _; trivial
  | some X => intro h3 hcl; exact ⟨h3.ns, h3.K, h3.D, Or.inl (hcl X rfl)⟩

/-! ### `noFlag` of the lists builders produce -/

/-- A list whose every statement is flag-free is flag-free. Used by the per-builder `noFlag`
    facts. -/
theorem noFlagL_of_forall : ∀ (cs : List ACode), (∀ c ∈ cs, c.noFlag = true) → noFlagL cs = true
  | [], _ => rfl
  | c :: cs, h => by
      simp only [noFlagL, h c List.mem_cons_self,
        noFlagL_of_forall cs (fun d hd => h d (List.mem_cons_of_mem _ hd)), Bool.and_self]

/-- `noFlag` of a concatenation. -/
theorem noFlagL_append : ∀ (a b : List ACode), noFlagL (a ++ b) = (noFlagL a && noFlagL b)
  | [], _ => by simp [noFlagL]
  | c :: a, b => by simp only [List.cons_append, noFlagL, noFlagL_append a b, Bool.and_assoc]

/-- An unrolled block of flag-free statements is flag-free. -/
theorem noFlagL_rangeMap (g : Nat → ACode) (hg : ∀ k, (g k).noFlag = true) (m : Nat) :
    noFlagL ((List.range m).map g) = true :=
  noFlagL_of_forall _ fun c hc => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc; exact hg k

/-- An unrolled block of flag-free groups is flag-free. -/
theorem noFlagL_flatMap (g : Nat → List ACode) (hg : ∀ k, noFlagL (g k) = true) :
    ∀ m, noFlagL ((List.range m).flatMap g) = true
  | 0 => rfl
  | m + 1 => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, noFlagL_append,
        noFlagL_flatMap g hg m, hg m]; rfl

end Midfall.Proofs.Coverage
