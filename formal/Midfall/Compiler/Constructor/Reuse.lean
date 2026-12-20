import Midfall.Compiler.Constructor.Arithmetic

/-!
Prove the two cases of scratch reuse across probes. The negative G1
is changed back into the generator by overwriting only its y-coordinate.
The wide MSM may overwrite the first four zero words, but its output
guard restores exactly those words for the last pairing.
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


def pairWords := katG1GenWords ++ katG2GenWords ++ katG1NegWords

theorem cancel_stores (h : Bound V) :
    Writes c g f V s (write pairWords 0 ++ [copy 512 (some 128) 256])
      scratch (Probe.cancel.inputs l) := by
  obtain ⟨t,hw,h₁⟩ := run_write (f := f) h s 0 (xs := pairWords)
    (by unfold Bounded; decide) (by decide)
  have hp := (Span.split (xs := katG1GenWords ++ katG2GenWords) (ys := katG1NegWords) h₁.span).1
  have hz := (Span.split (xs := katG1GenWords) (ys := katG2GenWords) hp).2
  obtain ⟨u,hr,h₂⟩ := run_copy (f := f) h (off := 512) (src := some 128) (n := 256)
    hz (by decide) (by decide) (by decide) rfl
  exact ⟨u,Sequence.append hw hr,h₁.append h₂⟩

def first14 := (katG1GenWords ++ katG2GenWords) ++ katG1GenWords.take 2

theorem twice_input (hs : Span s scratch (Probe.cancel.inputs l))
    (he : Effects s t .cancel)
    (hw : Wrote t u (scratch+32*14) (katG1GenWords.drop 2)) :
    Span u scratch (Probe.twice.inputs l) := by
  have ht := hs.outside he.outside (Or.inl (by rw [Probe.inputs];decide))
  have h₁ := (Span.split (xs := first14)
    (ys := katG1NegWords.drop 2 ++ katG2GenWords) ht).1
  have h₂ := (Span.split (xs := pairWords) (ys := katG2GenWords) ht).2
  have left := h₁.outside hw.outside (Or.inl (by decide))
  have right := h₂.outside hw.outside (Or.inr (by decide))
  exact left.append (hw.span.append right)

theorem identity_input (hs : Span s scratch (List.replicate 24 0)) (hl : l.Fits)
    (hw : Wrote s t l.wide (List.replicate l.words 0)) (he : Effects t u .wide) :
    Span u scratch (List.replicate 24 0) := by
  have hf := hl.2.1
  have ht := hs.outside hw.outside (Or.inl (by rw [List.length_replicate];omega))
  have right := (Span.split (xs := List.replicate 4 0) (ys := List.replicate 20 0) ht).2
  exact (he.wide rfl).append (right.outside he.outside (Or.inr (by decide)))

theorem bind_wide (l : Layout) :
    ExecStmts (Dialect c g) f (locals c g) s
      [.letDecl ["msm_scratch"] (some (num l.wide))] (allLocals c g l) s .normal :=
  Sequence.cons (Step.letVal (vars := ["msm_scratch"])
    (number_eval f (locals c g) s l.wide) rfl)

variable {ok : Probe → Prop}
  (f : FunEnv (Dialect c g)) (hl : l.Fits) (hc : Responds c l ok) (s : EvmState)
include hl hc

theorem run_pairing : Checks f (locals c g) s (pairing l) (locals c g)
    (ok .cancel ∧ ok .twice) (fun _ => True) := by
  obtain ⟨t,hw,h₁⟩ := cancel_stores (l := l) (f := f) (s := s) bound
  have run := run_probe f hl hc .cancel bound rfl h₁.span
  let tail := write (katG1GenWords.drop 2) 14 ++ Probe.twice.code l
  rw [pairing,List.append_assoc,List.append_assoc]
  refine Checks.prepend hw h₁.toFrame
    (Checks.append (b := tail) run ?_)
  intro u he
  obtain ⟨v,hr,h₂⟩ := run_write (f := f) bound u 14 (xs := katG1GenWords.drop 2)
    (by unfold Bounded; decide) (by decide)
  have hp := twice_input h₁.span he h₂
  exact Checks.prepend hr h₂.toFrame
    (run_probe f hl hc .twice bound rfl hp).forget

theorem run_large : Checks f (locals c g) s (large l) (allLocals c g l)
    (ok .wide ∧ ok .identity) (fun _ => True) := by
  obtain ⟨t,hw,h₁⟩ := run_clear (p := scratch) (name := "scratch") (V := locals c g)
    (s := s) (f := f) (n := 24) (by decide) rfl (by decide) (by decide)
  have hf := hl.2.1
  obtain ⟨u,hr,h₂⟩ := run_clear (p := l.wide) (name := "msm_scratch") (V := allLocals c g l)
    (s := t) (f := f) (n := l.words) (by decide) rfl (by omega) hl.2.2.1
  have start := Sequence.append hw (Sequence.append (bind_wide l) hr)
  have run := run_probe f hl hc .wide bound_all rfl h₂.span
  rw [large,List.append_assoc]
  refine Checks.prepend start (h₁.toFrame.trans h₂.toFrame)
    (Checks.append (b := Probe.identity.code l) run ?_)
  intro v he
  have hp := identity_input h₁.span hl h₂ he
  exact (run_probe f hl hc .identity bound_all rfl hp).forget

#assert_axioms run_pairing [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_large [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
