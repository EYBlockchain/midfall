import Midfall.Compiler.Evaluator.Total
import Midfall.Compiler.Evaluator.Mimic

/-! A concrete evaluator response depends only on calldata when the
initial free pointer is in bounds and memory from the output onwards
is fresh. This includes malformed frames and non-field scalar words. -/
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



open Replay (Above)

variable {s' t' u' : EvmState} {bs' : List UInt8}

theorem Payload.unique {x y : U256} {l r : Nat → U256}
    (fit : d.Fits) (h : Payload d x l bs) (k : Payload d y r bs')
    (hex : x = y) (hsel : ∀ i < d.count, l i = r i) : bs = bs' := by
  apply List.ext_getElem (h.size.trans k.size.symm)
  intro i hi hi'
  have bound : i < 64 + 32*d.count := by rw [← fit.2.1,← h.size];exact hi
  have hw : loadWord (byteFrom bs) (32*(i/32)) = loadWord (byteFrom bs') (32*(i/32)) := by
    change wordFrom bs (32*(i/32)) = wordFrom bs' (32*(i/32))
    generalize hj : i/32 = j
    match j with
    | 0 => exact h.magic.trans k.magic.symm
    | 1 => exact h.expected.trans (hex.trans k.expected.symm)
    | j+2 =>
      have hj' : j < d.count := by omega
      rw [show 32*(j+2) = 64+32*j by omega]
      exact (h.selectors j hj').trans ((hsel j hj').trans (k.selectors j hj').symm)
  have hb := Window.word_eq_bytes hw (Nat.mod_lt i (by decide : 0 < 32))
  rw [Nat.add_comm,Nat.mod_add_div] at hb
  simpa [byteFrom,List.getD,hi,hi'] using hb

structure EntryEq (d : Ports) (s s' : EvmState) : Prop where
  calldata : s.env.calldata = s'.env.calldata
  low : free s ≤ d.output
  low' : free s' ≤ d.output
  region : Above d.output s s'

theorem EntryEq.symm (h : EntryEq d s s') : EntryEq d s' s :=
  ⟨h.calldata.symm,h.low',h.low,h.region.symm⟩

theorem EntryEq.restored (h : EntryEq d s s') :
    Above d.output (Evaluator.restored d s) (Evaluator.restored d s') := by
  intro i hi
  change copyInto s.memory _ _ _ s.env.calldata i = copyInto s'.memory _ _ _ s'.env.calldata i
  rw [copyInto,copyInto,h.calldata,h.region i hi]

theorem EntryEq.admitted (h : EntryEq d s s') (fit : d.Fits) (region : d.Contains a)
    (ok : Admitted d a s) : Admitted d a s' := by
  refine ⟨h.low',?_,?_⟩
  · unfold Length
    rw [← h.calldata]
    exact ok.2.1
  · intro i hi
    rw [← h.restored _ (le_trans (fit.frameRange.1.trans region.1) (Nat.le_add_right ..))]
    exact ok.2.2 _ hi

theorem Executed.unique (h : Executed d a b s t) (k : Executed d a b s t') : t = t' := by
  have det : ∀ op, (localEvm d.output).Deterministic op :=
    fun _ _ _ _ _ h k => Option.some.inj (h.2.symm.trans k.2)
  exact (ExecStmts.det det h k).2.1

theorem replayed (h : ExecStmts (Replay.coreEvm d.output)
    [hoist (Replay.coreEvm d.output) (fallback d a b)] Replay.actual s b Replay.actual t .normal) :
    Executed d a b s t := by
  have run := Lift.step (Replay.included d.output) h
  rw [Lift.enters] at run
  exact run

theorem Safe.above (h : Safe d a b) (hs : a.Fixed s) (eq : Above d.output s s')
    (x : Executed d a b s t) (y : Executed d a b s' t') : Above d.output t t' := by
  obtain ⟨_,hr⟩ := h.replay
  obtain ⟨u,run,_,_⟩ := Replay.controlled hr hs
  obtain ⟨u',hu,run'⟩ := Replay.mimic run eq
  rw [x.unique (replayed run),y.unique (replayed run')]
  exact hu

theorem Safe.same (h : Safe d a b) (eq : EntryEq d s s')
    (x : Evaluation d a b s t) (y : Evaluation d a b s' t') : t.halted = t'.halted := by
  cases x with
  | rejected bad stop =>
    exact stop.trans (y.rejected_iff.mpr (fun ok => bad (eq.symm.admitted h.fit h.region ok))).symm
  | @returned u v bs ok mem run stop payload =>
    cases y with
    | rejected bad _ => exact (bad (eq.admitted h.fit h.region ok)).elim
    | @returned u' v' bs' _ mem' run' stop' payload' =>
      have hs : a.Fixed u := by unfold Window.Fixed; rw [mem]; exact ok.2.2
      have he : Above d.output u u' := by unfold Above; rw [mem,mem']; exact eq.restored
      have same := h.above hs he run run'
      have hb := Payload.unique h.fit payload payload' (same.word h.fit.expected.1)
        (fun i _ => same.word (by have f := h.fit; unfold Ports.Fits at f; omega))
      rw [stop,stop',hb]

#assert_axioms Payload.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms EntryEq.restored [propext, Quot.sound] native []
#assert_axioms EntryEq.admitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Executed.unique [propext, Quot.sound] native []
#assert_axioms replayed [propext, Quot.sound] native []
#assert_axioms Safe.above [propext, Quot.sound] native []
#assert_axioms Safe.same [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

