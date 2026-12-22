import Midfall.Gen.Plan.Direct.Section
import Midfall.Proofs.Coverage.Sections.Direct.Tree

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Identity: the function of a gate identity

## Purpose
Each gate identity has a function of its own: it computes the polynomial and adds it, times a power
of `y`, to the main sum or to a selector's bucket. This file proves that the check accepts the call
of such a function, and that all words written before stay meaningful. Layer: coverage (SPEC §3,
§11).

## Main definitions
None.

## Main statements
* `fold_ok`: the last line, the addition to a sum.
* `identity_ok`: **the call of an identity's function.**

## Proof strategy
The body is `leavePC` (return if `r = 0`), the polynomial's lines (`gen_ok`) and one store. The
store is into a sum that was zeroed before, so it makes no new word meaningful and loses none; hence
the slots are described by the same `Mem` at both ends of the function, and `leaveCall_ok` with
`Mem.join` gives the call.

## Assumptions
None beyond `Fits`.

## Not covered
That the words an identity reads are there: `Sections/Direct/Gates.lean`.

## References
`Midfall/Gen/Plan/Direct/Functions.lean` (`identityBody`, `foldPC'`); PLAN §3, decision 107;
ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct Midfall.Ir.Qvm Midfall.Proofs.Lowering
open Midfall.Gen.Quotient

variable {p : ℕ} {C : Ctx} {D : Placed p} {As : List (Area (Fr p))}

/-- **The state of the slots while the identities run**: all sums are zeroed, all powers of `y` and
    the areas `As` are written. -/
abbrev Ready (L : Layout) (D : Placed p) (As : List (Area (Fr p))) (S : DSet) : Prop :=
  Mem L D (D.A.nsel + 1) D.P.m As S

/-- **The addition of an identity to its sum**: `v` is accepted, identity `j` exists, and a bucket
    is one of the circuit's. Every word that was meaningful stays so. -/
theorem fold_ok {fs : Option (List String)} (h : Fits C.L D) {ns : List String} {t : Target}
    {j : Nat} {v : PExpr} (hr : "r" ∈ ns) (hj : j < D.P.m)
    (ht : ∀ s, t = .sel s → s < D.P.cols.length)
    (hv : ∀ S, v.toAExpr.ok C.L (lb ns [] S) = true) :
    AccM C fs ns [] [(foldPC' D t j v).toACode] ns [] (Ready C.L D As) (Ready C.L D As) := by
  -- Strategy: the sum's word and the power's word can be read; the store is into the same word.
  refine AccM.one fun S hS => ?_
  have hp := hS.read_spow h (i := D.P.m - 1 - j) (by omega) (by omega)
  have hn := h.nsel
  have line : ∀ {a : Nat} {r : RegionName} {i : Nat}, Readable C.L S a (r, i) →
      C.L.isRom r = false → Acc1 C fs (lb ns [] S)
        (.store (.lit a) r i (.op3 .addmod (.load (.lit a) r i) (.op3 .mulmod
          (powerPX D (D.P.m - 1 - j)).toAExpr v.toAExpr (.var "r")) (.var "r")))
        (lb ns [] (S.write C.L r i 1)) := fun hR hro =>
    Acc1.storeS rfl (ok_op3 (hR.ok rfl rfl) (ok_op3 (hp.ok rfl rfl) (hv S) (ok_var hr))
      (ok_var hr)) (by rw [AExpr.stat, hR.addr]) hR.room hro (DLe.refl _ _)
  cases t with
  | main =>
      exact ⟨_, line (hS.read_numer h (by omega)) (h.isRom (by decide)),
        hS.write_numer h (by omega)⟩
  | sel s =>
      have := ht s rfl
      exact ⟨_, line (hS.read_sel h (i := s) (by omega) (by omega)) (h.isRom (by decide)),
        hS.write_sel h (by omega) (by omega) (.inl (Nat.le_refl _))⟩

/-- **The call of the function of identity `j` is accepted**, and every word that was meaningful
    stays so. Hypotheses: `hF`, the function is in the table; `hj`, `ht`, the number and the bucket
    are in range; `he`, what the polynomial reads is there. -/
theorem identity_ok {fs : Option (List String)} (h : Fits C.L D) {ns : List String}
    {K : List (String × U256)} {j : Nat} {g : GateFn (Fr p)} (hq : "q_r" ∈ ns)
    (hF : C.F.lookup (identityName j) = some (identityPF D j g).sig.2) (hj : j < D.P.m)
    (ht : ∀ s, g.target = .sel s → s < D.P.cols.length)
    (he : ∀ S, Ready C.L D As S → EOk C D S g.gate g.expr) :
    AccM C fs ns K [(callPC (identityPF D j g)).toACode] ns K (Ready C.L D As)
      (Ready C.L D As) := by
  refine AccM.one fun S hS => ?_
  obtain ⟨x1, x2⟩ := gen_ok h (hS.read_r h) (fun c hc i hi => hS.run h hc hi) _ (he S hS).strip 0 0
    (Nat.le_refl _)
  obtain ⟨S', y1, y2⟩ := fold_ok (fs := some ["r"]) h (As := As)
    (ns := regs (gen D g.gate g.expr.strip 0 0).2 ++ ["r"]) (v := pv (reg 0)) (by simp) hj ht
    (fun S => ok_var (by simp [mem_regs]; omega)) S hS
  refine ⟨S.join S', ?_, hS.join y2⟩
  refine leaveCall_ok (K1 := []) (sig := (identityPF D j g).sig.2)
    (b := toACodeL ((gen D g.gate g.expr.strip 0 0).1 ++ [foldPC' D g.target j (pv (reg 0))]))
    (regs (gen D g.gate g.expr.strip 0 0).2) hF (stmtsBeq_refl _) hq rfl rfl (h.free (by decide)) ?_
  rw [toACodeL_append]
  exact x1.append y1

end Midfall.Proofs.Coverage.Direct
