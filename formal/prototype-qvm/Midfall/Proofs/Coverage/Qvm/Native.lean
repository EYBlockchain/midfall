import Midfall.Proofs.Coverage.Qvm.Ma7Bytes

/-!
# Midfall.Proofs.Coverage.Qvm.Native: the frames of the three native arms are accepted

## Purpose
The native arms run code generated for the circuit: `native_permutation` (0x19), `native_lookup`
(0x1f) and `native_identity` (0x1b, one body per index, behind an inner switch). Their bodies are
a parameter `nb : NK → List ACode`. This file proves the frame around them (template 1053–1127):
if the check accepts each body from the bound after the arm's reset back into that bound, it
accepts the iteration.

## Main definitions
* `preNB`: the state before a native arm's reset.

## Main statements
* `reset_ok`: the reset leads to the bound `NB` before the body.
* `selSw_id`: the inner switch selects the case of the index.
* `ident_head_ok`: the index read of `native_identity`.
* `native_ok`: the iteration of any native arm.

## Proof strategy
`iter_frame` reduces the iteration to the arm; the arm is one or two evaluations of the check,
then the body's hypothesis at the arm's program offset.

## Assumptions
`hnb`: `Acc … (NB n off) (nb n) (NB n off)` for every native arm and program offset.

## References
`Setup.lean` (`NB`), `Arms.lean` (`iter_frame`), template 1053–1127.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul

section
variable {cfg : QCfg} {prog : List QInstr} {nb : NK → List ACode}

/-- **The inner switch selects the index's case**: the keys are `0 … n - 1`. -/
theorem selSw_id {n k : Nat} (hk : k < n) (h : k < 65536) :
    selSw n (fun j => j) (BitVec.ofNat 256 k) = k := by
  have : (List.range n).find? (fun j => decide (BitVec.ofNat 256 j = BitVec.ofNat 256 k)) =
      some k := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp, List.mem_range.mpr hk, fun j hj => ?_⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro e
    have := (bv_eq (by omega) (by omega)).mp e
    omega
  simp [selSw, this]

/-- **The state before the reset of native arm `n`**, `q_pc` at program byte `off`. -/
def preNB (cfg : QCfg) (prog : List QInstr) (S0 : SState) (a : QAbs) (n : NK) (off : Nat) :
    SState :=
  ⟨natNs n ++ (regs ++ S0.ns), natK n ++ Kq cfg prog ⟨off, a.depth, a.top⟩,
    Dh cfg prog S0 a.depth, false, []⟩

/-- **The reset is accepted** (template 1063–1071 and its copies): the top and its flag are `0`,
    the stack pointer is at the stack's base. -/
theorem reset_ok (h : Fit cfg prog) (S0 : SState) (hP : QPre cfg prog S0) (a : QAbs)
    (hd : a.depth ≤ cfg.nstack) (n : NK) (off : Nat) :
    Acc (qC cfg prog) none (preNB cfg prog S0 a n off) (natReset cfg (qlen prog))
      (NB cfg prog S0 n off) := by
  have fr := hP.fr
  refine Acc.of_check (OMono.empty _) ?_
  cases n <;>
  · simp only [preNB, natReset, NB, natNs, natK]
    qcheck
    refine qle ?_ (dle_le h S0 0 a.depth (Nat.zero_le _) hd)
    simp [look_cons]

/-- **The index read of `native_identity` is accepted** (template 1111–1112). -/
theorem ident_head_ok (h : Fit cfg prog) (S0 : SState) (hP : QPre cfg prog S0) (a : QAbs)
    (k : Nat) (hk : k < 65536) (hoff : a.off + 3 ≤ qlen prog)
    (hb : ∀ t, t < 3 → pbyte cfg prog (a.off + t) =
      byteFrom (QInstr.encode (.native (.ident k))) t) :
    Acc (qC cfg prog) none (Sq (cfg := cfg) (prog := prog) S0 a 0x1b)
      [.letE "q_native_idx" (.rom (.top 2) (av "q_pc") k),
        .assign "q_pc" (.op2 .add (av "q_pc") (al 2))]
      (preNB cfg prog S0 a (.ident k) (a.off + 3)) := by
  have hq := top2_ok h S0 a.depth (a.off + 1) k (by omega) hk (hb 1 (by decide)) (hb 2 (by decide))
  have fr := hP.fr
  clear hb
  refine Acc.of_check (OMono.empty _) ?_
  simp only [Sq, preNB, natNs, natK]
  qcheck
  refine qle ?_ (DLe.refl _ _)
  simp [look_cons, Nat.add_assoc]

/-- **The native frames are accepted**: for every native arm `wfStep` admits, if the check accepts
    its generated body from the bound after the reset back into that bound (at every program
    offset), the iteration is accepted. -/
theorem native_ok (h : Fit cfg prog) (S0 : SState) (hP : QPre cfg prog S0) (a : QAbs)
    (n : NK) (hd : a.depth ≤ cfg.nstack) (hw : wfStep cfg (qlen prog) a (.native n) = true)
    (hoff : a.off + (QInstr.native n).size ≤ qlen prog)
    (hb : ∀ t, t < (QInstr.native n).size →
      pbyte cfg prog (a.off + t) = byteFrom (QInstr.encode (.native n)) t)
    (hnb : ∀ n off, Acc (qC cfg prog) none (NB cfg prog S0 n off) (nb n) (NB cfg prog S0 n off)) :
    Acc1 (qC cfg prog) none (QBound cfg prog S0 a)
      (.block (iterBody cfg (qlen prog) (cfg.romBytes prog) nb a (.native n)))
      (QBound cfg prog S0 (stepAbs a (.native n))) := by
  -- Strategy: `iter_frame`; the permutation and lookup arms are the reset then the body; the
  -- identity arm reads its index, resets, and the inner switch selects the body.
  have hK : ∀ p ∈ Kq cfg prog (stepAbs a (.native n)),
      look (NB cfg prog S0 n (a.off + (n.width + 1))).K p.1 = some p.2 := by
    intro p hp
    simp only [Kq, stepAbs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> cases n <;> simp [NB, natK, look_cons]
  cases n with
  | ident k =>
      simp only [wfStep, Bool.and_eq_true, decide_eq_true_eq] at hw
      have hsw : Acc1 (qC cfg prog) none (NB cfg prog S0 (.ident k) (a.off + 3))
          (.switch (av "q_native_idx") cfg.nident (fun j => j)
            (fun j => if j < cfg.nident then nb (.ident j) else [.revert0]))
          (NB cfg prog S0 (.ident k) (a.off + 3)) := by
        refine Acc1.weaken (Acc1.switch_sel (T := NB cfg prog S0 (.ident k) (a.off + 3))
          (v := BitVec.ofNat 256 k) (by simp [AExpr.ok, NB, natNs])
          (by simp [AExpr.stat, NB, natK, look_cons]) ?_ (exitTo_same rfl)) ?_
        · rw [selSw_id hw.1 hw.2, ite_eq_left hw.1]
          exact hnb _ _
        · simp only [NB, natK, natNs, regs, scopeK, scopeF]
          simp [SLe.refl]
      exact iter_frame h S0 hP a _ hoff hb _ ["q_native_idx"] (Acc.append (Acc.append
        (ident_head_ok h S0 hP a k hw.2 hoff hb) (reset_ok h S0 hP a hd _ _))
        (Acc.cons hsw (Acc.nil (SLe.refl _ _)))) rfl hK (DLe.refl _ _)
  | perm => exact iter_frame h S0 hP a _ hoff hb _ [] (Acc.append (reset_ok h S0 hP a hd .perm _)
      (hnb _ _)) rfl hK (DLe.refl _ _)
  | lookup => exact iter_frame h S0 hP a _ hoff hb _ [] (Acc.append
      (reset_ok h S0 hP a hd .lookup _) (hnb _ _)) rfl hK (DLe.refl _ _)

end

end Midfall.Proofs.Coverage.Qvm
