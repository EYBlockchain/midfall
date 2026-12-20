import Midfall.Compiler.Constructor.Effects

/-!
A compositional total-correctness judgment. The success case keeps
the caller's data invariant for the next fragment. The failure case
stops at the first failing condition and records an EVM REVERT.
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


inductive Checks {c : ExternalCalls} {g : ExternalGas} (f : FunEnv (Dialect c g))
    (V : VEnv (Dialect c g)) (s : EvmState) (b : Body) (W : VEnv (Dialect c g))
    (A : Prop) (post : EvmState → Prop) : Prop where
  | pass {t : EvmState} (yes : A) (run : ExecStmts (Dialect c g) f V s b W t .normal)
      (frame : Frame s t) (hp : post t)
  | fail {U : VEnv (Dialect c g)} {t : EvmState} (no : ¬ A)
      (run : ExecStmts (Dialect c g) f V s b U (reverted t) .halt) (frame : Frame s t)

variable {c : ExternalCalls} {g : ExternalGas} {l : Layout}
  {f : FunEnv (Dialect c g)} {V : VEnv (Dialect c g)}
  {s t u : EvmState} {p q n : Nat}
variable {W U : VEnv (Dialect c g)} {A B : Prop} {post next : EvmState → Prop}
  {a b : Body} {ok : Probe → Prop}

namespace Checks

theorem prepend (hr : ExecStmts (Dialect c g) f V s a W t .normal)
    (hf : Frame s t) (h : Checks f W t b U B post) :
    Checks f V s (a ++ b) U B post := by
  cases h with
  | pass yes run frame hp => exact .pass yes (Sequence.append hr run) (hf.trans frame) hp
  | fail no run frame => exact .fail no (Sequence.append hr run) (hf.trans frame)

theorem append (h : Checks f V s a W A post)
    (k : ∀ t, post t → Checks f W t b U B next) :
    Checks f V s (a ++ b) U (A ∧ B) next := by
  cases h with
  | pass yes run frame hp =>
    cases k _ hp with
    | pass yes' run' frame' hp' =>
      exact .pass ⟨yes,yes'⟩ (Sequence.append run run') (frame.trans frame') hp'
    | fail no run' frame' =>
      exact .fail (fun he => no he.2) (Sequence.append run run') (frame.trans frame')
  | fail no run frame =>
    exact .fail (fun he => no he.1) (Sequence.stop run (by decide) b) frame

theorem congr (h : Checks f V s a W A post) (eq : A ↔ B) :
    Checks f V s a W B post := by rwa [← eq]

theorem forget (h : Checks f V s a W A post) :
    Checks f V s a W A (fun _ => True) := by
  cases h with
  | pass yes run frame _ => exact .pass yes run frame trivial
  | fail no run frame => exact .fail no run frame

theorem normal (h : Checks f V s a W A post) (ok : A) :
    ∃ t, ExecStmts (Dialect c g) f V s a W t .normal ∧ Frame s t ∧ post t := by
  cases h with
  | pass _ run frame hp => exact ⟨_,run,frame,hp⟩
  | fail no _ _ => exact (no ok).elim

theorem halt (h : Checks f V s a W A post) (bad : ¬ A) :
    ∃ U t, ExecStmts (Dialect c g) f V s a U (reverted t) .halt ∧ Frame s t := by
  cases h with
  | pass yes _ _ _ => exact (bad yes).elim
  | fail _ run frame => exact ⟨_,_,run,frame⟩

end Checks

theorem run_probe (f : FunEnv (Dialect c g)) (hl : l.Fits) (hc : Responds c l ok)
    (a : Probe) (h : Bound V) (hs : a.Sourced l V)
    (hi : Span s (a.base l) (a.inputs l)) :
    Checks f V s (a.code l) V (ok a) (fun t => Effects s t a) := by
  obtain ⟨resp,call,hiff⟩ := hc a s hi
  by_cases yes : ok a
  · have hp := hiff.mpr yes
    exact .pass yes (a.pass f hl h hs call hp)
      ((a.reply_frame l s resp).trans (a.after_unchanged _).1) (a.effects hp)
  · obtain ⟨_,run,frame⟩ := a.fail f hl h hs call (mt hiff.mp yes)
    exact .fail yes run frame

#assert_axioms Checks.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_probe [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
