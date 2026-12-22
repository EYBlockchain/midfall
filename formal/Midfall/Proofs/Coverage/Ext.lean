import Midfall.Proofs.Coverage.Triples

/-!
# Midfall.Proofs.Coverage.Ext: a larger helper table keeps every acceptance

## Purpose
A block's triple is proved in the smallest helper table that has its helpers (PLAN §3, decision
44): the check of a call site looks its helper up in the table, and nothing else of the table
matters. This file carries such a triple to any table in which the same helpers resolve to the
same entries, so a composition proves nothing again about the blocks it joins. Layer: coverage
(SPEC §3, §11).

## Main definitions
* `FSub F F'`: every helper of `F` resolves to the same entry in `F'`.
* `Ext1`, `ExtL`: "the check's success survives the larger table", for a statement and a list.

## Main statements
* `check_ext`, `checkL_ext`: **a larger helper table keeps every acceptance**, with the same
  result.
* `Acc1.ext`, `Acc.ext`: the same for triples.
* `FSub.single`, `FSub.of_forall`: table inclusions from lookups.

## Proof strategy
Structural recursion on the code, as `check_mono` (`Midfall.Proofs.Coverage.Mono`): the check
reads the table only at a call, where the lookup is the same in the larger table; the loop part
of the check by induction on the iterations (`loopChk_ext`).

## Assumptions
None.

## References
SPEC §18.7 ("triples carried from a small helper table to a larger one"); PLAN §3 decision 44.
Proved in the slice (SPEC §18.8) and moved here.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-- **Table inclusion**: every helper of `F` resolves to the same entry in `F'`. -/
def FSub (F F' : Fns) : Prop := ∀ f sig, F.lookup f = some sig → F'.lookup f = some sig

/-- The check of `x` succeeds in `C` with result `R`, and then also in `C` with the helper table
    replaced by `F'` (one statement). -/
def Ext1 (C : Ctx) (F' : Fns) (x : ACode) : Prop :=
  ∀ fs S R, x.check C fs S = .ok R → x.check ⟨C.L, F'⟩ fs S = .ok R

/-- The same for a list, from any index. -/
def ExtL (C : Ctx) (F' : Fns) (cs : List ACode) : Prop :=
  ∀ fs S k R, checkL C fs S k cs = .ok R → checkL ⟨C.L, F'⟩ fs S k cs = .ok R

/-- Transport of a success through `atE`. Used by `loopChk_ext` and `check_ext`. -/
theorem atE_ext {α : Type} {k : Nat} {x x' : Except CErr α} {a : α}
    (hx : ∀ b, x = .ok b → x' = .ok b) (h : atE k x = .ok a) : atE k x' = .ok a := by
  rw [hx a (atE_ok h)]; rfl

/-- The loop part of the check succeeds with the same result when the checks of the body and the
    post block succeed whenever the old ones did. Used by `check_ext` for `forN`. -/
theorem loopChk_ext (L : Layout) (c : AExpr)
    (chkB chkP chkB' chkP' : Nat → SState → Except CErr CRes)
    (hB : ∀ i T R, chkB i T = .ok R → chkB' i T = .ok R)
    (hP : ∀ i T R, chkP i T = .ok R → chkP' i T = .ok R) :
    ∀ k i S acc R, loopChk L c chkB chkP k i S acc = .ok R →
      loopChk L c chkB' chkP' k i S acc = .ok R := by
  -- Strategy: induction on the iterations left, following `loopChk`'s cases: (1) no iteration
  -- left: the same result; (2) one more: the condition is the same, the body's and the post
  -- block's checks are rewritten by `hB` and `hP` where they succeed, the rest by induction.
  intro k
  induction k with
  | zero => intro i S acc R h; exact h -- (1)
  | succ k ih => -- (2)
      intro i S acc R h
      simp only [loopChk] at h ⊢
      split at h
      · rename_i hc
        rw [ite_eq_left hc]
        split at h
        · rename_i v hv
          (try rw [hv]); (try dsimp only at h ⊢)
          split at h
          · rename_i h0
            rw [ite_eq_left h0]
            obtain ⟨Rb, h1, h⟩ := bindE_ok h
            rw [atE_ext (hB i S) h1, bindE_ok_eq]
            obtain ⟨acc', h2, h⟩ := bindE_ok h
            rw [h2, bindE_ok_eq]
            split at h
            · rename_i hn; (try rw [hn]); exact h
            · rename_i Sb hn
              (try rw [hn]); (try dsimp only at h ⊢)
              obtain ⟨Rp, h3, h⟩ := bindE_ok h
              rw [atE_ext (hP i Sb) h3, bindE_ok_eq]
              split at h
              · exact absurd (atE_ok h) fail_ne
              · rename_i hlv
                simp only [hlv]
                split at h
                · rename_i hn'; (try rw [hn']); exact h
                · rename_i Sp hn'; (try rw [hn']); exact ih _ _ _ _ h
          · exact absurd (atE_ok h) fail_ne
        · exact absurd (atE_ok h) fail_ne
      · exact absurd (atE_ok h) fail_ne

mutual
/-- **A larger helper table keeps every acceptance** (one statement): if every helper of `C`
    resolves to the same entry in `F'`, the check accepts `x` in `C` with the table `F'`, with the
    same result.

    Hypothesis: `hF`, the inclusion. Without it a call could find a different body in `F'`.

    What it does not say: the converse (a smaller table may reject a call).

    Proof: structural recursion as `check_mono`; at a call, the lookup is the same.

    Used by `Acc1.ext`, `Acc.ext`. -/
theorem check_ext (C : Ctx) (F' : Fns) (hF : FSub C.F F') : (x : ACode) → Ext1 C F' x
  -- Strategy: one case per statement, following the check. (1) Statements without sub-code do
  -- not read the table. (2) Blocks, `if`: the body by `checkL_ext`. (3) Loops: `init` by
  -- `checkL_ext`, the iterations by `loopChk_ext`. (4) Helper calls: the lookup is the same in
  -- `F'` (`hF`), the instance by `checkL_ext`.
  | .letE _ _ | .let0 _ | .assign _ _ | .store .. | .copyCd .. | .copyM .. | .revert0 | .leave
  | .callRevert .. | .callFlag .. | .ret .. | .codeCopy .. | .pop .. => fun _ _ _ h => h
  | .switch e n key arm => fun fs S R h => by
      simp only [ACode.check] at h ⊢
      split at h
      · exact absurd h fail_ne
      · rename_i hc
        rw [ite_eq_right hc]
        split at h
        · rename_i v hv
          obtain ⟨R1, h1, h⟩ := bindE_ok h
          rw [checkL_ext C F' hF _ fs S 0 R1 h1, bindE_ok_eq]; exact h
        · exact absurd h fail_ne
  | .block b => fun fs S R h => by
      simp only [ACode.check] at h ⊢
      obtain ⟨R1, h1, h⟩ := bindE_ok h
      rw [checkL_ext C F' hF b fs S 0 R1 h1, bindE_ok_eq]; exact h
  | .ifNZ c b => fun fs S R h => by
      simp only [ACode.check] at h ⊢
      split at h
      · exact absurd h fail_ne
      · rename_i hc
        rw [ite_eq_right hc]
        split at h
        · rename_i v hv
          (try rw [hv]); (try dsimp only at h ⊢)
          split at h
          · rename_i h0
            rw [ite_eq_left h0]
            obtain ⟨R1, h1, h⟩ := bindE_ok h
            rw [checkL_ext C F' hF b fs _ 0 R1 h1, bindE_ok_eq]; exact h
          · rename_i h0; rw [ite_eq_right h0]; exact h
        · rename_i hv
          (try rw [hv]); (try dsimp only at h ⊢)
          obtain ⟨R1, h1, h⟩ := bindE_ok h
          rw [checkL_ext C F' hF b fs _ 0 R1 h1, bindE_ok_eq]; exact h
  | .forN n init c post body => fun fs S R h => by
      simp only [ACode.check] at h ⊢
      split at h
      · exact absurd h fail_ne
      · rename_i he
        simp only [he]
        obtain ⟨Ri, h1, h⟩ := bindE_ok h
        rw [checkL_ext C F' hF init fs S 0 Ri h1, bindE_ok_eq]
        split at h
        · exact absurd h fail_ne
        · rename_i hlv
          simp only [hlv]
          split at h
          · rename_i hn; (try rw [hn]); exact h
          · rename_i Si hn
            (try rw [hn]); (try dsimp only at h ⊢)
            obtain ⟨Rl, h2, h⟩ := bindE_ok h
            rw [loopChk_ext C.L c _ _ _ _
              (fun i T R hb => by
                obtain ⟨R1, h1, hb⟩ := bindE_ok hb
                show bindE (checkL ⟨C.L, F'⟩ fs T 0 (body i)) _ = _
                rw [checkL_ext C F' hF (body i) fs T 0 R1 h1, bindE_ok_eq]; exact hb)
              (fun i T R hb => by
                obtain ⟨R1, h1, hb⟩ := bindE_ok hb
                show bindE (checkL ⟨C.L, F'⟩ fs T 0 (post i)) _ = _
                rw [checkL_ext C F' hF (post i) fs T 0 R1 h1, bindE_ok_eq]; exact hb)
              n 0 Si none Rl h2, bindE_ok_eq]
            exact h
  | .call decl rets f args inst => fun fs S R h => by
      simp only [ACode.check] at h ⊢
      split at h
      · exact absurd h fail_ne
      · rename_i sig hs
        rw [hF f sig hs]
        dsimp only at h ⊢
        split at h
        · exact absurd h fail_ne
        · rename_i ha
          simp only [ha]
          split at h
          · exact absurd h fail_ne
          · rename_i hp
            simp only [hp]
            split at h
            · exact absurd h fail_ne
            · rename_i hb
              simp only [hb]
              obtain ⟨Rf, h1, h⟩ := bindE_ok h
              rw [atE_ext (fun b hb => checkL_ext C F' hF inst _ _ 0 b hb) h1, bindE_ok_eq]
              exact h
  | .withCall decl x hv e f args inst => fun fs S R h => by
      -- The table is used only to look up `f`.
      simp only [ACode.check] at h ⊢
      split at h
      · exact absurd h fail_ne
      · rename_i sig hs
        rw [hF f sig hs]
        exact h
/-- **A larger helper table keeps every acceptance** (a list, from any index). Used by
    `check_ext` and `Acc.ext`. -/
theorem checkL_ext (C : Ctx) (F' : Fns) (hF : FSub C.F F') : (cs : List ACode) → ExtL C F' cs
  -- Strategy: the head by `check_ext`, the rest by recursion.
  | [] => fun _ _ _ _ h => h
  | x :: cs => fun fs S k R h => by
      simp only [checkL] at h ⊢
      obtain ⟨R1, h1, h⟩ := bindE_ok h
      rw [atE_ext (fun b hb => check_ext C F' hF x fs S b hb) h1, bindE_ok_eq]
      split at h
      · rename_i hn; (try rw [hn]); exact h
      · rename_i S1 hn
        (try rw [hn]); (try dsimp only at h ⊢)
        obtain ⟨R2, h2, h⟩ := bindE_ok h
        rw [checkL_ext C F' hF cs fs S1 (k + 1) R2 h2, bindE_ok_eq]; exact h
end

/-- **Triples survive a larger helper table** (one statement): a triple proved in `C` holds in
    `C` with any table `F'` that includes `C`'s.

    Hypothesis: `hF`, the inclusion.

    Used to carry each block's triple, proved in its smallest table, to a composition's table
    (`Midfall.Examples.slP_triple`). -/
theorem Acc1.ext {C : Ctx} {F' : Fns} (hF : FSub C.F F') {fs : Option (List String)}
    {S T : SState} {x : ACode} (h : Acc1 C fs S x T) : Acc1 ⟨C.L, F'⟩ fs S x T :=
  fun S' hS => let ⟨R, h1, h2, h3⟩ := h S' hS; ⟨R, check_ext C F' hF x fs S' R h1, h2, h3⟩

/-- **Triples survive a larger helper table** (a list). As `Acc1.ext`. -/
theorem Acc.ext {C : Ctx} {F' : Fns} (hF : FSub C.F F') {fs : Option (List String)}
    {S T : SState} {cs : List ACode} (h : Acc C fs S cs T) : Acc ⟨C.L, F'⟩ fs S cs T :=
  fun S' hS => let ⟨R, h1, h2, h3⟩ := h S' hS; ⟨R, checkL_ext C F' hF cs fs S' 0 R h1, h2, h3⟩

/-- A one-entry table is included in any table where its name resolves to its entry. -/
theorem FSub.single {a : String × FnSig} {F' : Fns} (h : F'.lookup a.1 = some a.2) :
    FSub [a] F' := by
  intro f sig hf
  simp only [List.lookup] at hf
  split at hf
  · rename_i he; cases hf; rw [beq_iff_eq.mp he]; exact h
  · cases hf

/-- A table whose every entry resolves, in `F'`, to itself is included in `F'`. -/
theorem FSub.of_forall {F F' : Fns} (h : ∀ a ∈ F, F'.lookup a.1 = some a.2) : FSub F F' := by
  induction F with
  | nil => intro f sig hf; cases hf
  | cons a F ih =>
      intro f sig hf
      simp only [List.lookup] at hf
      split at hf
      · rename_i he; cases hf; rw [beq_iff_eq.mp he]; exact h a (by simp)
      · exact ih (fun b hb => h b (by simp [hb])) f sig hf

end Midfall.Proofs.Coverage
