import Midfall.Proofs.Coverage.Qvm.Ma7Bytes

/-!
# Midfall.Proofs.Coverage.Qvm.Fold: acceptance of `fold_selector`

## Purpose
The check accepts the `fold_selector` arm (template 1148–1181, deployed lines 2446–2476) for every
instruction `Qvm.wf` admits. The arm consumes the live top: it multiplies the main accumulator by
`y`, multiplies selector bucket `idx` by the power word `gap` unless `gap` is `0`, and adds the top
to the bucket. The pin's text has no guard: a live top, an empty spill stack and operands in range
are conditions of `wfStep`.

## Main definitions
None: the arm is `armFold` of `Builder.lean`.

## Main statements
* `fold_ok`: the iteration of a `fold_selector`.

## Proof strategy
One evaluation of the check at the bound, split on `gap = 0`. The two writes are to words of the
bound's own regions, so the bound survives (`dle_numer_sel`); the reads after the first write use
`dle_rewrite`.

## Assumptions
`QPre`: the buckets and the powers from the first on are meaningful at the block's start (the
prologue's two loops, template 112–129, are not modelled).

## References
`Builder.lean` (`armFold`), `Setup.lean`, `Arms.lean` (`qcheck`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul

section
variable {cfg : QCfg} {prog : List QInstr} {nb : NK → List ACode}

/-- **The two fields of the operand word** (template 1156–1157): the bucket and the power. -/
theorem pay_fields (x g : Nat) (hx : x < 256) (hg : g < 65536) :
    BitVec.ofNat 256 (x * 65536 + g) >>> 16 = BitVec.ofNat 256 x ∧
      BitVec.ofNat 256 (x * 65536 + g) &&& 65535#256 = BitVec.ofNat 256 g := by
  have h1 := bv_shr16 (v := x * 65536 + g) (by omega)
  have h2 := bv_and16 (v := x * 65536 + g) (by omega)
  rw [show (x * 65536 + g) / 65536 = x by omega] at h1
  rw [show (x * 65536 + g) % 65536 = g by omega] at h2
  exact ⟨by simpa [Op2.eval] using h1, by simpa [Op2.eval] using h2⟩

/-- **The `fold_selector` iteration is accepted.** -/
theorem fold_ok (h : Fit cfg prog) (S0 : SState) (hP : QPre cfg prog S0) (a : QAbs)
    (x g : Nat) (hw : wfStep cfg (qlen prog) a (.foldSelector x g) = true)
    (hoff : a.off + 4 ≤ qlen prog)
    (hb : ∀ t, t < 4 → pbyte cfg prog (a.off + t) =
      byteFrom (QInstr.encode (.foldSelector x g)) t) :
    Acc1 (qC cfg prog) none (QBound cfg prog S0 a)
      (.block (iterBody cfg (qlen prog) (cfg.romBytes prog) nb a (.foldSelector x g)))
      (QBound cfg prog S0 (stepAbs a (.foldSelector x g))) := by
  -- Strategy: the operand read and its two fields, the three slots, then one evaluation.
  have hf := fetch_ok h S0 a (.foldSelector x g) hoff hb
  simp only [QInstr.op] at hf
  simp only [wfStep, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨ht, -⟩, hx⟩, hx8⟩, hg⟩, hg16⟩ := hw
  have hq := top3_ok h S0 a.depth (a.off + 1) x g (by omega) hx8 hg16 (hb 1 (by decide))
    (hb 2 (by decide)) (hb 3 (by decide))
  rw [← Nat.add_assoc] at hq
  obtain ⟨h16, h17⟩ := pay_fields x g hx8 hg16
  have hn := hasQ_numer h S0 a.depth
  have hle := dle_rewrite h S0 a.depth "numer" 0 (Or.inr ⟨rfl, rfl⟩)
  have hs := hle _ _ (hasQ_sel h S0 a.depth x hx)
  have hp := fun h1 => hle _ _ (hasQ_spow h hP a.depth g h1 hg)
  have hfin := dle_numer_sel h S0 a.depth x hx
  have fr := hP.fr
  have hr := hP.hr
  have rn := qreg_numer h
  have rs := qreg_sel h
  have rp := qreg_spow h
  have g0 : (BitVec.ofNat 256 g = 0#256) ↔ g = 0 := bv_eq (b := 0) (Nat.lt_trans hg16 (by decide))
    (by decide)
  have hsh : ∀ c : Nat, BitVec.ofNat 256 c <<< 5 = BitVec.ofNat 256 (32 * c) := fun c => by
    rw [bv_shl, show c * 2 ^ 5 = 32 * c by omega]
  clear hb
  refine Acc1.of_check (OMono.empty _) ?_
  by_cases hz : g = 0
  · -- (`g` stays symbolic: the kernel would unfold `x * 65536 + 0` as a unary number)
    have hz' := g0.mpr hz
    clear hz g0 hp
    qcheck
    refine qle ?_ hfin
    simp [look_cons, Nat.add_assoc]
  · have hp := hp (by omega)
    qcheck
    refine qle ?_ hfin
    simp [look_cons, Nat.add_assoc]

end

end Midfall.Proofs.Coverage.Qvm
