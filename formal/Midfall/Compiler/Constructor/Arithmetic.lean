import Midfall.Compiler.Constructor.Checks
import Midfall.Compiler.Constructor.First
import Midfall.Compiler.Constructor.Clear

/-!
Join the fixed word stores, the zeroing loop and the copy to the
first five precompiles. The MODEXP exponent is the result of the
actual EVM subtraction. The copied G1 pair is read before overlapping
output is written.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Constructor

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop Outcome)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord
  bytesOfWords bytesNatBE katG1GenWords katG1DoubleWords katG1NegWords katG2GenWords
  katOffSubgroupWords)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Source (Body Verifier)
open Midfall.CheckedGenerator.Opening (Frame Outside bytesAt_add bytesAt_take bytesAt_size)

variable {c : ExternalCalls} {g : ExternalGas} {l : Layout}
  {f : FunEnv (Dialect c g)} {V : VEnv (Dialect c g)}
  {s t u : EvmState} {p q n : Nat}


theorem sub_eval :
    EvalExpr (Dialect c g) f V s (.builtin .sub [num r,num 2]) (.vals [word (r-2)] s) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ 2))
    (number_eval _ _ _ r)) rfl

theorem inverse_stores (h : Bound V) :
    Writes c g f V s (write [32,32,32,2] 0 ++
      [put 4 (.builtin .sub [num r,num 2]),put 5 (num r)])
      scratch (Probe.inverse.inputs l) := by
  have hw := run_write (f := f) h s 0 (xs := [32,32,32,2])
    (by unfold Bounded; decide) (by decide)
  refine Writes.append (ys := [r-2,r]) hw ?_
  intro t
  refine Writes.append (ys := [r]) (run_put (f := f) (s := t) h 4 sub_eval
    (by decide) (by decide)) ?_
  intro u
  exact run_put h 5 (number_eval f V u r) (by decide) Vm.Execution.r_bound

theorem addGen_stores (h : Bound V) :
    Writes c g f V s (write katG1GenWords 0 ++ [copy 128 none 128])
      scratch (Probe.addGen.inputs l) := by
  obtain ⟨t,hw,h₁⟩ := run_write (f := f) h s 0 (xs := katG1GenWords)
    (by unfold Bounded; decide) (by decide)
  obtain ⟨u,hr,h₂⟩ := run_copy (f := f) h (src := none) (off := 128) (n := 128)
    h₁.span (by decide) (by decide) (by decide) rfl
  exact ⟨u,Sequence.append hw hr,h₁.append h₂⟩

variable {ok : Probe → Prop}
  (f : FunEnv (Dialect c g)) (hl : l.Fits) (hc : Responds c l ok) (s : EvmState)
include hl hc

theorem run_inverse : Checks f (locals c g) s (inverse l) (locals c g)
    (ok .inverse) (fun _ => True) := by
  obtain ⟨t,hw,h₁⟩ := inverse_stores (l := l) (f := f) (s := s) bound
  exact Checks.prepend hw h₁.toFrame
    (run_probe f hl hc .inverse bound rfl h₁.span).forget

theorem run_addZero : Checks f (locals c g) s
    ([clear "scratch" 24] ++ Probe.addZero.code l) (locals c g)
    (ok .addZero) (fun _ => True) := by
  obtain ⟨t,hw,h₁⟩ := run_clear (p := scratch) (name := "scratch") (V := locals c g)
    (s := s) (f := f) (n := 24) (by decide) rfl (by decide) (by decide)
  have h₂ := (Span.split (xs := List.replicate 8 0) (ys := List.replicate 16 0) h₁.span).1
  exact Checks.prepend hw h₁.toFrame
    (run_probe f hl hc .addZero bound rfl h₂).forget

theorem run_addGen : Checks f (locals c g) s
    (write katG1GenWords 0 ++ [copy 128 none 128] ++ Probe.addGen.code l) (locals c g)
    (ok .addGen) (fun _ => True) := by
  obtain ⟨t,hw,h₁⟩ := addGen_stores (l := l) (f := f) (s := s) bound
  exact Checks.prepend hw h₁.toFrame
    (run_probe f hl hc .addGen bound rfl h₁.span).forget

theorem run_addition : Checks f (locals c g) s (addition l) (locals c g)
    (ok .addZero ∧ ok .addGen) (fun _ => True) :=
  (run_addZero f hl hc s).append (fun t _ => run_addGen f hl hc t)

theorem run_scaleGen : Checks f (locals c g) s
    (write (katG1GenWords ++ [2]) 0 ++ Probe.scaleGen.code l) (locals c g)
    (ok .scaleGen) (fun _ => True) := by
  obtain ⟨t,hw,h₁⟩ := run_write (f := f) bound s 0 (xs := katG1GenWords ++ [2])
    (by unfold Bounded; decide) (by decide)
  exact Checks.prepend hw h₁.toFrame
    (run_probe f hl hc .scaleGen bound rfl h₁.span).forget

theorem run_subgroup : Checks f (locals c g) s
    (write (katOffSubgroupWords ++ [1]) 0 ++ Probe.subgroup.code l) (locals c g)
    (ok .subgroup) (fun _ => True) := by
  obtain ⟨t,hw,h₁⟩ := run_write (f := f) bound s 0 (xs := katOffSubgroupWords ++ [1])
    (by unfold Bounded; decide) (by decide)
  exact Checks.prepend hw h₁.toFrame
    (run_probe f hl hc .subgroup bound rfl h₁.span).forget

theorem run_scalar : Checks f (locals c g) s (scalar l) (locals c g)
    (ok .scaleGen ∧ ok .subgroup) (fun _ => True) :=
  (run_scaleGen f hl hc s).append (fun t _ => run_subgroup f hl hc t)

#assert_axioms run_inverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_addition [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_scalar [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
