import Midfall.Proofs.Coverage.Sections.Common

/-!
# Midfall.Proofs.Coverage.Sections.Small: the three sections without a plan

## Purpose
The triples of the layout guard, of `r` and `success`, and of the return, for every layout of a
main block: the three fields `guard`, `rs` and `fin` of `SectionsOk`. They are also the smallest
complete examples of a section proof. Layer: coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `guard_ok`, `rs_ok`, `fin_ok`.

## Proof strategy
Each is a straight line of one or two statements: evaluate the check on the bound
(`Acc.of_check`), with the slot facts of `Common` for the two slots read or written.

## Assumptions
`m.ok = true`; for the return, `RETURN_MPTR` is the low base (`hlow`).

## References
`Midfall/Ir/Blocks/Shell.lean`, `Final.lean`, `Accumulator.lean` (`rAndSuccessPC`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

variable {C : Ctx} {m : MainMap}

/-- **`r` and `success`**: from the entry state to the bound before the key section. -/
theorem rs_ok (h : IsMain C.L m) (mode : LayoutMode) :
    Acc C none (entryS C.L mode) (toACodeL rAndSuccessPC) (preKeyS C.L mode) := by
  have hr := h.varFree (y := "r") (by decide)
  have hs := h.varFree (y := "success") (by decide)
  show Acc C none (entryS C.L mode) [.letE "r" (.lit frMod), .letE "success" (.lit 1)] _
  refine Acc.cons (Acc1.of_check ⟨_, check_letE_ok rfl (by simp [entryS]) hr, rfl, SLe.refl _ _⟩)
    (Acc.cons (Acc1.of_check ⟨_, check_letE_ok rfl (by simp [entryS]) hs, rfl, SLe.refl _ _⟩)
      (Acc.nil ?_))
  · refine ⟨rfl, fun x v hx => ?_, DLe.refl _ _, Or.inl rfl⟩
    by_cases hxr : x = "r"
    · subst hxr
      have hv : BitVec.ofNat 256 frMod = v := by simpa [preKeyS, look] using hx
      rw [← hv]; rfl
    · have hx' : ¬ "r" = x := fun e => hxr e.symm
      simp [preKeyS, look, hx'] at hx

/-- **The return**: `out[0]` is written and returned on a clean path. `hlow`: `RETURN_MPTR` is
    the base of the scratch below the payload. -/
theorem fin_ok (h : IsMain C.L m) (hm : m.ok = true) {rA : Nat} (hlow : rA = m.low)
    {S T : SState} (hc : S.clean = true) : Acc C none S (toACodeL (finalPC rA)) T := by
  obtain ⟨hreg, hw⟩ := h.lowWords hm (r := "out") (by decide)
  have ha : rA = C.L.addr "out" 0 := by simp [Layout.addr, hreg, hlow]
  have hs : slotOk C.L "out" 0 = true := by simp [slotOk, hreg]; omega
  rw [finalPC_toACode]
  refine Acc.cons (Acc1.store_lit ha hs (h.isRom (by decide))) (Acc.cons
    (Acc1.ret_lit (T' := T) hc ha hs ?_) (Acc.nil (SLe.refl _ _)))
  simp [stPost, DSet.has_write_iff]

/-- **The layout guard** changes nothing: in the raised layout it reads the free-memory pointer,
    which is meaningful at entry. -/
theorem guard_ok (h : IsMain C.L m) (hm : m.ok = true) (mode : LayoutMode) :
    Acc C none (entryS C.L mode) (toACodeL (guardPC mode)) (entryS C.L mode) := by
  cases mode
  · exact Acc.nil (SLe.refl _ _)
  · obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, -⟩ := (MainMap.ok_iff m).mp hm
    have ha : C.L.addr "fmp" 0 = 0x40 := by simp [Layout.addr, h.fmp]
    have hD : (C.L.entryD 0x80 (lowBase .raised)).has C.L "fmp" 0 = true :=
      entryD_has h _ _ _ _ (by omega) (by omega) (by omega)
    refine Acc.of_check ⟨⟨some (entryS C.L .raised), none⟩, ?_, rfl, SLe.refl _ _⟩
    show checkL C none (entryS C.L .raised) 0
      [.ifNZ (.op2 .gt (.load (.lit 0x40) "fmp" 0) (.lit (lowBase .raised))) [.revert0]] = _
    simp [checkL, ACode.check, AExpr.ok, AExpr.stat, atE, bindE, exitBlock, joinO, entryS, ha,
      slotOk, h.fmp, hD, skipS, skipClean]

end Midfall.Proofs.Coverage
