import Midfall.Proofs.Coverage.Blocks.Quotient.Setup

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.NativeCheck: the hypothesis on the native bodies, decided

## Purpose
The interpreter's acceptance theorem takes the generated bodies of the native arms as a parameter
and asks of each that the check accepts it, from the state after the arm's reset, and that it
leaves that state as it found it (`NatAcc`). For a concrete configuration, program and body this is
a computation. This file gives it as a Boolean function (`natAccB`) and proves that `true` means
the hypothesis. The test `test/qvm` evaluates it on the bodies of the deployed contract. Layer:
coverage (SPEC §3, §11).

## Main definitions
* `NatAcc`: the hypothesis, at the program positions where a native instruction stands.
* `keepsB`: a state keeps the bound `NB`, decided.
* `natAccB`: `NatAcc`, decided.

## Main statements
* `natAcc_of_check`: `natAccB … = true` gives `NatAcc`.

## Proof strategy
One evaluation of the check gives the triple (`Acc.of_check`). A native body writes its scratch
words over the stack region, whose bytes the bound counts as unknown: the slots are compared after
these bytes are forgotten (`DSet.kill`), which only loses slots.

## Assumptions
None.

## References
SPEC §7.1, §18.10; `Setup.lean` (`NB`), `Native.lean` (its use).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

section
variable (cfg : QCfg) (prog : List QInstr) (S0 : SState) (F : Fns) (nb : NK → List PCode)

/-- **The hypothesis on the native bodies**: at every program position where a native instruction
    `n` stands, the check accepts the body `nb n` from the bound after the arm's reset (`NB`:
    every register known, nothing spilled, `q_pc` one past the instruction), and at the body's end
    the same bound holds: no register was changed, every slot the interpreter relies on is still
    meaningful. The stack region is not relied on, so the body may use it as scratch. -/
def NatAcc : Prop := ∀ j (hj : j < prog.length) n, prog[j] = .native n →
  Acc (qC cfg prog F) none (NB cfg prog S0 n (absAt prog (j + 1)).off) (toACodeL (nb n))
    (NB cfg prog S0 n (absAt prog (j + 1)).off)

/-- **`S` keeps the bound `T`**, decided: the same scope, every value known in `T` known in `S`,
    and the same meaningful slots once the bytes of the stack region are forgotten. (Sufficient:
    a body that made more slots meaningful outside the stack would be refused.) -/
def keepsB (T S : SState) : Bool :=
  let a := cfg.stackAddr (qlen prog)
  decide (S.ns = T.ns) && T.K.all (fun p => decide (look S.K p.1 = look T.K p.1)) &&
    decide (S.D.kill a (a + 32 * cfg.nstack) = T.D)

/-- **`NatAcc`, decided** for a concrete start state: every native instruction's body is checked
    from its bound, and its end state keeps the bound. -/
def natAccB : Bool := (List.range prog.length).all fun j => match prog[j]? with
  | some (.native n) =>
      let T := NB cfg prog S0 n (absAt prog (j + 1)).off
      match checkL (qC cfg prog F) none T 0 (toACodeL (nb n)) with
      | .ok ⟨some S, none⟩ => keepsB cfg prog T S
      | _ => false
  | _ => true

variable {cfg prog S0 F nb}

/-- Forgetting bytes only loses slots. -/
theorem dle_kill (L : Layout) (D : DSet) (a b : Nat) : DLe L (D.kill a b) D :=
  fun _ _ h => ((DSet.has_kill_iff ..).mp h).1

/-- A state that keeps the bound is above it. -/
theorem keepsB_sound {n : NK} {off : Nat} {S : SState}
    (h : keepsB cfg prog (NB cfg prog S0 n off) S = true) :
    SLe (qLayout cfg prog) (NB cfg prog S0 n off) S := by
  simp only [keepsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hns, hK⟩, hD⟩ := h
  exact ⟨hns, fun x v hx => (hK _ (look_mem hx)).trans hx, hD ▸ dle_kill _ _ _ _, .of_bot rfl rfl⟩

/-- **The decision is sound**: if the function returns `true`, the native bodies satisfy the
    acceptance theorem's hypothesis. -/
theorem natAcc_of_check (h : natAccB cfg prog S0 F nb = true) : NatAcc cfg prog S0 F nb := by
  intro j hj n hn
  have h := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [List.getElem?_eq_getElem hj, hn] at h
  split at h
  · rename_i S hc
    exact Acc.of_check ⟨_, hc, rfl, keepsB_sound h⟩
  · cases h

end

end Midfall.Proofs.Coverage.Qvm
