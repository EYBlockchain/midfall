import Midfall.Proofs.Coverage.Blocks.Quotient.Ma7Bytes

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.Fold: acceptance of `fold_selector`

## Purpose
The check accepts the `fold_selector` arm (template 1147–1180, deployed lines 2446–2475) for every
instruction `Qvm.wf` admits. The arm consumes the live top: it multiplies the main accumulator by
`y`, multiplies selector bucket `idx` by the power word `gap` unless `gap` is `0`, and adds the top
to the bucket. The text has no guard: a live top, an empty spill stack and operands in range
are conditions of `wfStep`.

## Main definitions
None: the arm is `foldSelectorPC` (`Midfall/Ir/Blocks/Quotient/Arms.lean`).

## Main statements
* `fold_ok`: the iteration of a `fold_selector`.

## Proof strategy
One evaluation of the check at the bound, split on `gap = 0`. The two writes are to words of the
bound's own regions, so the bound survives (`dle_numer_sel`); the reads after the first write use
`dle_rewrite`.

## Assumptions
`QPre`: the buckets and the powers from the first on are meaningful at the block's start (the
two loops before the interpreter that write them, template 113–136, are not in the block).

## References
`Setup.lean`, `Arms.lean` (`qcheck`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {nb : NK → List PCode} {F : Fns}
  {ops : List Nat}
  {S0 : SState} {a : QAbs}

/-- **The `fold_selector` iteration is accepted.** -/
theorem fold_ok {x g : Nat} (A : At L cfg prog ops a (.foldSelector x g)) (hP : QPre L cfg S0) :
    IterOk L cfg prog nb F ops S0 a (.foldSelector x g) := by
  -- Strategy: the operand read and its two fields, the three slots, then one evaluation.
  refine iter_arm A hP ["q_sel_acc", "q_target_ptr", "q_eval", "q_sel_gap", "q_sel_idx",
    "q_selector_payload"] ?_
  have h := A.fit
  have hoff : a.off + 4 ≤ qlen prog := A.off
  have hb : ∀ t, t < 4 → pbyte cfg prog (a.off + t) = _ := A.bytes
  have hw := A.wf
  simp only [wfStep, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨ht, -⟩, hx⟩, hx8⟩, hg⟩, hg16⟩ := hw
  have hq := top3_ok h S0 a.depth (a.off + 1) x g (by omega) hx8 hg16 (hb 1 (by decide))
    (hb 2 (by decide)) (hb 3 (by decide))
  obtain ⟨h16, h17⟩ := pay_fields x g hx8 hg16
  have hn := hasQ_numer h S0 a.depth
  have hle := dle_rewrite h S0 a.depth "numer" 0 (Or.inr ⟨rfl, rfl⟩)
  have hs := hle _ _ (hasQ_sel h S0 a.depth x hx)
  have hp := fun h1 => hle _ _ (hasQ_spow h hP a.depth g h1 (hg.resolve_left (by omega)))
  have hfin := dle_numer_sel h S0 a.depth x hx
  have fr := hP.fr
  have hL := A.fit.side
  have hr := hP.hr
  have rn := h.numer
  have rs := h.sel
  have rp := h.spow
  have g0 : (BitVec.ofNat 256 g = 0#256) ↔ g = 0 := bv_eq (b := 0) (Nat.lt_trans hg16 (by decide))
    (by decide)
  have hsh : ∀ c : Nat, BitVec.ofNat 256 c <<< 5 = BitVec.ofNat 256 (32 * c) := fun c => by
    rw [bv_shl, show c * 2 ^ 5 = 32 * c by omega]
  clear hb A
  by_cases hz : g = 0
  · -- (`g` stays symbolic: the kernel would unfold `x * 65536 + 0` as a unary number)
    have hz' := g0.mpr hz
    clear hz g0 hp hg
    qcheck
    refine qle ?_ hfin
    simp [look_cons, Nat.add_assoc]
  · have hp := hp (by omega)
    replace hg := hg.resolve_left hz
    qcheck
    refine qle ?_ hfin
    simp [look_cons, Nat.add_assoc]

end

end Midfall.Proofs.Coverage.Qvm
