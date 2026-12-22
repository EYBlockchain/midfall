import Midfall.Gen.Plan.Direct.Section
import Midfall.Proofs.Algebra.Stages.Direct.Store

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Identity: the function of a gate identity adds its value

## Purpose
Each gate identity has a function. It computes the polynomial's value and adds it, times a power of
`y`, to its sum. This file proves that a call of this function does exactly this. Layer: algebra
(SPEC §10).

## Main definitions
* `accSlot t`: the word of the sum with the target `t`.

## Main statements
* `leave_sem`: the first line of a function is not taken, because `r` is not 0.
* `call_run`: a call of a function of the section, from what its body does.
* `identity_sem`: **a call of the function of identity `j` adds `y^(m-1-j) · v` to its sum**, where
  `v` is the value of the polynomial, and changes nothing else.

## Proof strategy
The lines of the polynomial leave its value in the first variable (`gen_gives`). The last line adds
the product with the power from the table. All variables are the function's own.

## Assumptions
Everything that the gate reads is in memory (`GateOk`); the power is in the table.

## Not covered
The order of the calls: `Stages/Direct/Gates.lean`.

## References
`Midfall/Gen/Plan/Direct/Functions.lean` (`identityBody`), `Section.lean` (`callPC`); PLAN §3,
decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen.Direct Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Assumptions (r)
open Midfall.Gen.Quotient (Target)
open Midfall.Proofs.Quotient.Direct (strip_den)

section
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {D : Placed r}

/-- **The word of a sum**: the main one, or the bucket of a selector. -/
def accSlot : Target → Slot
  | .main => .mem "numer" 0
  | .sel s => .mem "sel" s

/-- Different targets have different words. -/
theorem accSlot_inj {t u : Target} (h : accSlot t = accSlot u) : t = u := by
  cases t <;> cases u <;> simp_all [accSlot]

/-- **The first line of a function is not taken**: `r` is not 0. -/
theorem leave_sem (what : String) {V : Vars} (hr : look V "r" = some rW) (cs : List PCode)
    (σ : Store) : semL C env ω (toACodeL (leavePC what :: cs)) V σ =
      semL C env ω (toACodeL cs) V σ := by
  have h0 : rW ≠ 0 := by decide
  have : (leavePC what).toACode.sem C env ω V σ = .next V σ := by
    simp only [leavePC, PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval, hr, Op1.eval,
      Option.getD_some]
    rw [ite_eq_right (by simpa [b2w] using h0)]
  rw [toACodeL, semL_cons_next _ this]

/-- **A call of a function with the modulus as its only operand**, from what its body does. The
    variables of the caller stay. -/
theorem call_run {f : PFn} (hf : C.F.lookup f.name = some f.sig.2) (hp : f.params = ["r"])
    (hn : f.rets = []) {V : Vars} (hr : look V "q_r" = some rW) {σ σ' : Store}
    (h : ∃ V', semL C env ω (toACodeL f.body) [("r", rW)] σ = .next V' σ') :
    (callPC f).toACode.sem C env ω V σ = .next V σ' := by
  obtain ⟨V', h⟩ := h
  have e : fnEnv f.sig.2 [rW] = [("r", rW)] := by simp [fnEnv, PFn.sig, hp, hn]
  simp only [callPC, PCode.toACode, ACode.sem, hf, List.map_cons, List.map_nil, PExpr.toAExpr,
    AExpr.eval, hr, Option.getD_some, e, h, blockRes_next]
  simp [PFn.sig, hn, vsetMany]

/-- **A call of the function of identity `j` adds its term to its sum.**

    In words: let everything that the gate `g` reads be in memory, let the sum with its target be
    `a`, and let word `m - 1 - j` of the table of powers be `y^(m-1-j)`. Then the call ends
    normally, the sum is `a + y^(m-1-j) · v` for the value `v` of the polynomial, and nothing else
    has changed. -/
theorem identity_sem (hF : HelpersIn C.F D) (hR : Room D) {ρ : Read → Scal} {g : GateFn Scal}
    (hg : g ∈ D.P.gates) (hl : g.expr.Fitted) {j : Nat}
    (hf : C.F.lookup (identityName j) = some (identityPF D j g).sig.2) {V : Vars}
    (hr : look V "q_r" = some rW) {σ : Store} (h : GateOk D ρ g σ) {y a : Scal}
    (hy : σ (.mem "spow" (D.P.m - 1 - j)) = wd (y ^ (D.P.m - 1 - j)))
    (ha : σ (accSlot g.target) = wd a) :
    (callPC (identityPF D j g)).toACode.sem C env ω V σ =
      .next V (σ.set (accSlot g.target) (wd (a + y ^ (D.P.m - 1 - j) * g.expr.den ρ))) := by
  -- Strategy: the lines of the polynomial by `gen_gives`; then the last line by hand.
  refine call_run hf rfl rfl hr ?_
  obtain ⟨V', e, ⟨w, hw, hl'⟩, hk, -⟩ := gen_gives g.expr.strip
    (h.ready (C := C) (env := env) (ω := ω) hF hR hg hl) 0 0 [("r", rW)] le_rfl
    (fun i hi => absurd hi (Nat.not_lt_zero i)) (by simp [look_cons])
  rw [strip_den] at hl'
  have hr' : look V' "r" = some rW :=
    (hk _ fun i _ => (reg_ne_r i).symm).trans (by simp [look_cons])
  refine ⟨V', ?_⟩
  change semL C env ω (toACodeL (leavePC "identity" ::
    ((gen D g.gate g.expr.strip 0 0).1 ++ [foldPC' D g.target j (pv (reg 0))]))) _ σ = _
  rw [leave_sem _ (by simp [look_cons]), toACodeL_append, semL_append_next _ e, toACodeL, toACodeL,
    semL_single]
  have hm : Op3.eval .mulmod (wd (y ^ (D.P.m - 1 - j))) w rW =
      wd (y ^ (D.P.m - 1 - j) * g.expr.den ρ) := (loose_wd _).mul hl'
  cases ht : g.target with
  | main =>
      rw [ht] at ha
      simp only [accSlot] at ha ⊢
      simp [foldPC', powerPX, PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval, hr', hw, hy, ha,
        hm, wd_add]
  | sel s =>
      rw [ht] at ha
      simp only [accSlot] at ha ⊢
      simp [foldPC', powerPX, PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval, hr', hw, hy, ha,
        hm, wd_add]

end

end Midfall.Proofs.Algebra.Stages.Direct
