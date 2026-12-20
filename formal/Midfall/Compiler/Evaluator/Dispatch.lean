import Midfall.Compiler.Evaluator.Open
import Midfall.Compiler.Dispatch

/-! Top-level dispatch of the recognized nonpayable fallback. There are no
selectors or public constants. Every zero-value call goes to the assembly
block, including the empty call. The outcome uses the committed state. -/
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


open Bridge (Obs)

variable {x y : Obs} {cd : Bytes} {world : ExecEnv}


def PublicRun (c : ExternalCalls) (g : ExternalGas) (src : Bytes)
    (s : EvmState) (x : Obs) : Prop :=
  (∃ p, parse src = some p) ∧
  if s.env.callvalue = 0 then
    ∃ xs t o, Named c g src s xs t o ∧ x = ⟨committedState s t,o⟩
  else x = Solidity.invalid s

def Dispatch (c : ExternalCalls) (g : ExternalGas) (src : Bytes)
    (world : ExecEnv) (cd : Bytes) (x : Obs) : Prop :=
  PublicRun c g src (Solidity.fresh world cd) x

structure Verdict (d : Ports) (a : Window) (b : Body) (s : EvmState) (x : Obs) : Prop where
  halted : x.outcome = .halt
  ended : Ended (free s) s x.state
  paid : s.env.callvalue ≠ 0 → x = Solidity.invalid s
  evaluated : s.env.callvalue = 0 → Evaluation d a b s x.state

def Accepts (d : Ports) (a : Window) (s : EvmState) : Prop :=
  s.env.callvalue = 0 ∧ Admitted d a s

theorem Verdict.unchanged (h : Verdict d a b s x) : x.worldUnchanged s :=
  h.ended.world

theorem Verdict.reject (h : Verdict d a b s x) :
    x.state.halted = some (.revert,[]) ↔ ¬Accepts d a s := by
  by_cases hz : s.env.callvalue = 0
  · simp only [Accepts,hz,true_and,(h.evaluated hz).rejected_iff]
  · rw [h.paid hz]
    exact iff_of_true rfl (fun ok => hz ok.1)

theorem Verdict.success (h : Verdict d a b s x) :
    x.isReturn ↔ Accepts d a s := by
  by_cases hz : s.env.callvalue = 0
  · simp only [Accepts,hz,true_and,Obs.isReturn,(h.evaluated hz).returned_iff]
  · rw [h.paid hz]
    exact iff_of_false (by simp [Solidity.invalid,Obs.isReturn]) (fun ok => hz ok.1)

theorem Verdict.payload (h : Verdict d a b s x) (ok : x.isReturn) :
    ∃ u v, u.memory = (restored d s).memory ∧ Executed d a b u v ∧
      Payload d (result d v) (coefficient d v) x.returnData := by
  have good := h.success.mp ok
  cases h.evaluated good.1 with
  | rejected bad _ => exact (bad good.2).elim
  | returned _ mem run stop payload =>
    rw [Obs.returnData,stop]
    exact ⟨_,_,mem,run,payload⟩

theorem Trace.verdict (h : Trace d a b s xs t) (hz : s.env.callvalue = 0) :
    Verdict d a b s ⟨committedState s t,.halt⟩ := by
  have ended := h.ended
  cases h.evaluation with
  | rejected bad stop =>
    have old : t.returndata = s.returndata := by rw [ended.state]
    have rollback : committedState s t = {s with halted := some (.revert,[])} := by
      rw [committedState,stop,old];rfl
    rw [rollback]
    exact ⟨rfl,⟨rfl,fun _ _ => rfl⟩,fun h => (h hz).elim,fun _ => .rejected bad rfl⟩
  | returned good mem run stop payload =>
    have commit : committedState s t = t := by rw [committedState,stop];rfl
    rw [commit]
    exact ⟨rfl,ended,fun h => (h hz).elim,fun _ => .returned good mem run stop payload⟩

theorem Safe.publicRun (h : Safe d a b) (bound : Bound src (fallback d a b)) (s : EvmState) :
    ∃ x, (∀ c g y, PublicRun c g src s y ↔ y = x) ∧ Verdict d a b s x := by
  have parsed : ∃ p, parse src = some p := by
    obtain ⟨p,_,hp,_⟩ := bound
    exact ⟨p,hp⟩
  by_cases hz : s.env.callvalue = 0
  · obtain ⟨xs,t,trace⟩ := h.total s
    refine ⟨_,?_,trace.verdict hz⟩
    intro c g y
    rw [PublicRun,ite_eq_left hz]
    constructor
    · rintro ⟨_,_,_,_,run,rfl⟩
      obtain ⟨rfl,rfl,rfl⟩ := (trace.named_iff bound).mp run
      rfl
    · rintro rfl
      exact ⟨parsed,_,_,_,trace.named bound c g,rfl⟩
  · refine ⟨Solidity.invalid s,?_,rfl,⟨rfl,fun _ _ => rfl⟩,fun _ => rfl,fun h => (hz h).elim⟩
    intro c g y
    rw [PublicRun,ite_eq_right hz]
    exact and_iff_right parsed

theorem dispatch_free (world : ExecEnv) (cd : Bytes) : free (Solidity.fresh world cd) = 128 := by
  change (loadWord (storeWord (fun _ => 0) 64 128) 64).toNat = 128
  rw [Midfall.Yul.Word.loadWord_storeWord_same]
  rfl

theorem Safe.dispatch (h : Safe d a b) (bound : Bound src (fallback d a b))
    (world : ExecEnv) (cd : Bytes) :
    ∃ x, (∀ c g y, Dispatch c g src world cd y ↔ y = x) ∧
      Verdict d a b (Solidity.fresh world cd) x :=
  h.publicRun bound _

theorem Verdict.fresh (h : Verdict d a b (Solidity.fresh world cd) x) :
    x.state.logs = [] ∧ ∀ i < 128, x.state.memory i = (Solidity.fresh world cd).memory i := by
  have he := h.ended
  rw [dispatch_free] at he
  exact ⟨h.unchanged.2.2.1.symm,he.below⟩

theorem Verdict.wrong_size (h : Verdict d a b (Solidity.fresh world cd) x)
    (fit : d.Fits) (bound : cd.size < 2^256) (bad : cd.size ≠ d.frameLen) :
    x.state.halted = some (.revert,[]) := by
  apply h.reject.mpr
  intro yes
  have e : (Solidity.fresh world cd).env.calldata.length = cd.size :=
    by change cd.data.toList.length = cd.data.size; simp
  exact bad (e.symm.trans ((Length.exact fit (by rw [e];exact bound)).mp yes.2.2.1))

#assert_axioms Verdict.unchanged [propext, Quot.sound] native []
#assert_axioms Verdict.reject [propext, Quot.sound] native []
#assert_axioms Verdict.success [propext, Quot.sound] native []
#assert_axioms Verdict.payload [propext, Quot.sound] native []
#assert_axioms Trace.verdict [propext, Quot.sound] native []
#assert_axioms Safe.publicRun [propext, Classical.choice, Quot.sound] native []
#assert_axioms Safe.dispatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Verdict.fresh [propext, Quot.sound] native []
#assert_axioms Verdict.wrong_size [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

