import Midfall.Compiler.Evaluator.Entry

/-!
Total fallback semantics for arbitrary initial memory and arbitrary
calldata. A certified control stream reaches only the validated paths,
regardless of whether the surrounding scalars are canonical.
-/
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

variable {b : Body} {src : Bytes} {c : ExternalCalls} {g : ExternalGas}
  {xs : List (Ident × U256)} {o : Outcome} {bs : List UInt8}


def checkBody (fuel : Nat) (d : Ports) (a : Window) (b : Body) : Bool :=
  decide (d.Fits ∧ d.Contains a) && Replay.check d.output fuel a (fallback d a b) b

structure Safe (d : Ports) (a : Window) (b : Body) : Prop where
  fit : d.Fits
  region : d.Contains a
  replay : ∃ n, Replay.check d.output n a (fallback d a b) b = true

theorem checkBody_sound (ok : checkBody n d a b = true) : Safe d a b := by
  simp only [checkBody,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,n,ok.2⟩

def Executed (d : Ports) (a : Window) (b : Body) (s t : EvmState) : Prop :=
  ExecStmts (localEvm d.output) [hoist (localEvm d.output) (fallback d a b)]
    Replay.actual s b Replay.actual t .normal

inductive Evaluation (d : Ports) (a : Window) (b : Body) (s t : EvmState) : Prop
  | rejected : ¬ Admitted d a s → t.halted = some (.revert,[]) → Evaluation d a b s t
  | returned {u v : EvmState} {bs : List UInt8} :
    Admitted d a s → u.memory = (restored d s).memory → Executed d a b u v →
    t.halted = some (.ret,bs) → Payload d (result d v) (coefficient d v) bs →
    Evaluation d a b s t

def Trace (d : Ports) (a : Window) (b : Body) (s : EvmState)
    (xs : List (Ident × U256)) (t : EvmState) : Prop :=
  ∃ floor, free s ≤ floor ∧ Ended floor s t ∧ Evaluation d a b s t ∧
    ExecStmts (localEvm floor) [hoist (localEvm floor) (fallback d a b)]
      [] s (fallback d a b) xs t .halt

theorem Safe.total (h : Safe d a b) (s : EvmState) : ∃ xs t, Trace d a b s xs t := by
  let whole := fallback d a b
  by_cases hp : free s ≤ d.output
  · let f := [hoist (localEvm d.output) whole]
    cases entry_exec (Supports.local d.output) h.fit h.region f s with
    | fail bad run frame stop =>
      exact ⟨_,_,_,hp,frame,.rejected bad stop,
        Sequence.stop (Sequence.stop run (by decide) b) (by decide) (finish d)⟩
    | @pass u ok run frame same =>
      obtain ⟨_,hr⟩ := h.replay
      have hu : a.Fixed u := by unfold Window.Fixed; rw [same]; exact ok.2.2
      obtain ⟨v,exec,_,frame'⟩ := Replay.progress hr hu
      obtain ⟨t,bs,ending,done,stop,payload⟩ :=
        finish_exec (Supports.local d.output) h.fit f Replay.actual v
      exact ⟨_,_,_,hp,done.pre (frame.trans frame'),
        .returned ok same exec stop payload,Sequence.append (Sequence.append run exec) ending⟩
  · let f := [hoist (localEvm (free s)) whole]
    obtain ⟨t,run,frame,stop⟩ :=
      high_exec (Supports.local (free s)) h.fit (Nat.lt_of_not_ge hp) f a b
    exact ⟨_,_,_,le_rfl,frame,.rejected (fun h => hp h.1) stop,run⟩

theorem Trace.evaluation (h : Trace d a b s xs t) : Evaluation d a b s t := by
  obtain ⟨_,_,_,he,_⟩ := h
  exact he

theorem Trace.ended (h : Trace d a b s xs t) : Ended (free s) s t := by
  obtain ⟨_,hp,frame,_,_⟩ := h
  exact ⟨frame.state,fun i hi => frame.below i (hi.trans_le hp)⟩

theorem Trace.closed (h : Trace d a b s xs t) :
    YulSemantics.Run evm (fallback d a b) s [] t .halt := by
  obtain ⟨floor,_,_,_,run⟩ := h
  exact Sequence.scope (Lift.stmts (i := localOps floor) (j := evm.Builtin) (Lift.closed floor) run)
    (by simp [restore])

theorem Trace.allowed (h : Trace d a b s xs t) (c : ExternalCalls) (g : ExternalGas) :
    ExecStmts (Permissions.guarded c g (free s))
      [hoist (Permissions.guarded c g (free s)) (fallback d a b)]
      [] s (fallback d a b) xs t .halt := by
  obtain ⟨floor,hp,_,_,run⟩ := h
  exact Lift.stmts (i := localOps floor) (j := (Permissions.guarded c g (free s)).Builtin)
    (Lift.permitted c g hp) run

theorem Trace.named (h : Trace d a b s xs t) (bound : Bound src (fallback d a b))
    (c : ExternalCalls) (g : ExternalGas) : Named c g src s xs t .halt := by
  obtain ⟨floor,_,_,_,run⟩ := h
  exact bound.named.mpr (Lift.stmts (i := localOps floor) (j := (Dialect c g).Builtin)
    (Supports.openEvm floor c g) run)

theorem Safe.closed (h : Safe d a b)
    (run : YulSemantics.Run evm (fallback d a b) s xs t o) :
    xs = [] ∧ o = .halt ∧ ∃ ys, Trace d a b s ys t := by
  obtain ⟨ys,u,ht⟩ := h.total s
  obtain ⟨hv,rfl,ho⟩ := run_det run ht.closed
  exact ⟨hv,ho,_,ht⟩

theorem Safe.named (h : Safe d a b) (bound : Bound src (fallback d a b))
    (hc : c.Functional) (hg : g.Functional) (run : Named c g src s xs t o) :
    o = .halt ∧ Trace d a b s xs t := by
  obtain ⟨ys,u,ht⟩ := h.total s
  obtain ⟨rfl,rfl,ho⟩ := ExecStmts.det (dialect_deterministic hc hg)
    (bound.named.mp run) (bound.named.mp (ht.named bound c g))
  exact ⟨ho,ht⟩

theorem Evaluation.rejected_iff (h : Evaluation d a b s t) :
    t.halted = some (.revert,[]) ↔ ¬Admitted d a s := by
  cases h with
  | rejected hbad stop => exact iff_of_true stop hbad
  | returned good _ _ stop _ => simp [stop,good]

theorem Evaluation.returned_iff (h : Evaluation d a b s t) :
    (∃ bs, t.halted = some (.ret,bs)) ↔ Admitted d a s := by
  cases h with
  | rejected hbad stop => simp [stop,hbad]
  | returned good _ _ stop _ => exact iff_of_true ⟨_,stop⟩ good

#assert_axioms checkBody_sound [propext, Quot.sound] native []
#assert_axioms Safe.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Trace.ended [propext, Quot.sound] native []
#assert_axioms Trace.closed [propext, Quot.sound] native []
#assert_axioms Trace.allowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Trace.named [propext, Classical.choice, Quot.sound] native []
#assert_axioms Safe.closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Safe.named [propext, Classical.choice, Quot.sound] native []
#assert_axioms Evaluation.rejected_iff [propext, Quot.sound] native []
#assert_axioms Evaluation.returned_iff [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

