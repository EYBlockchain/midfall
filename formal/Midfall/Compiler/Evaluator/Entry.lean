import Midfall.Compiler.Evaluator.Hydrate

/-! The complete checking and initialization prefix of the fallback. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl FScope VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun selectSwitch bindZeros restore)
open YulSemantics.EVM
open Permissions (Permit Oracle machine)

open Midfall.CheckedGenerator.Source (Table Body)

open Midfall.Generator (QuotientExternal)
open Midfall.Generator.Certified (CertOut)
open Midfall.CheckedGenerator.Direct (num word)

variable {d : Ports} {a : Window} {s t u : EvmState}
  {floor p q n i : Nat} {w v : U256}
  {impl : Oracle} {f : FunEnv (machine impl)} {V W : VEnv (machine impl)}


inductive Begins (d : Ports) (a : Window)
    (f : FunEnv (machine impl)) (s : EvmState) : Prop
  | pass {t : EvmState} : Admitted d a s →
    ExecStmts (machine impl) f [] s (entry d a) Replay.actual t .normal →
    Frame d.output s t → t.memory = (restored d s).memory → Begins d a f s
  | fail {t : EvmState} : ¬ Admitted d a s →
    ExecStmts (machine impl) f [] s (entry d a) [] t .halt →
    Ended d.output s t → t.halted = some (.revert,[]) → Begins d a f s

def setup : Body := [.letDecl ["r"] (some (num Midfall.Assumptions.r))]

theorem setup_exec (f : FunEnv (machine impl)) (s : EvmState) :
    ExecStmts (machine impl) f [] s setup Replay.actual s .normal :=
  .seqCons (.letVal .lit rfl) .seqNil

theorem entry_exec (support : Supports d.output impl) (fit : d.Fits)
    (ha : d.Contains a) (f : FunEnv (machine impl)) (s : EvmState) :
    Begins d a f s := by
  cases memory_exec support fit f s with
  | fail bad run frame stop =>
    exact .fail (fun h => bad h.1) (.seqStop (Sequence.singleton run) (by decide)) frame stop
  | @pass t hp run quiet =>
    cases size_exec support f t d with
    | fail bad rs frame stop =>
      have hlen : ¬Length d s := by unfold Length at *; rwa [quiet.env] at bad
      exact .fail (fun h => hlen h.2.1)
        (.seqCons (Sequence.singleton run) (.seqStop (Sequence.singleton rs) (by decide)))
        (frame.pre (quiet.frame _)) stop
    | @pass u hl rs quiet' =>
      have first := Sequence.append run (Sequence.append rs
        (Sequence.cons (hydrate_exec support fit f u)))
      have early := quiet.trans quiet'
      have hframe := (early.frame _).trans ((restored_writes d u).frame fit.frameRange.1)
      have hlen : Length d s := by unfold Length at *; rwa [quiet.env] at hl
      cases guards_exec support fit ha f (restored d u) with
      | fail bad rg frame stop =>
        have hn : ¬a.Fixed (restored d s) := by
          unfold Window.Fixed at bad ⊢
          rwa [early.restored d] at bad
        exact .fail (fun h => hn h.2.2)
          (Sequence.stop (Sequence.append first rg) (by decide) setup)
          (frame.pre hframe) stop
      | @pass v ok rg qg =>
        have hf : a.Fixed (restored d s) := by
          unfold Window.Fixed at ok ⊢
          rwa [early.restored d] at ok
        exact .pass ⟨hp,hlen,hf⟩
          (Sequence.append (Sequence.append first rg) (setup_exec f v))
          (hframe.trans (qg.frame _)) (qg.mem.trans (early.restored d))

theorem high_exec (support : Supports floor impl) (fit : d.Fits) (high : d.output < free s)
    (f : FunEnv (machine impl)) (a : Window) (b : Body) :
    ∃ t, ExecStmts (machine impl) f [] s (fallback d a b) [] t .halt ∧
      Ended floor s t ∧ t.halted = some (.revert,[]) := by
  cases memory_exec support fit f s with
  | pass ok _ _ => exact (Nat.not_le_of_gt high ok).elim
  | fail _ run frame stop =>
    exact ⟨_,.seqStop (Sequence.singleton run) (by decide),frame,stop⟩

#assert_axioms setup_exec [propext, Quot.sound] native []
#assert_axioms entry_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms high_exec [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

