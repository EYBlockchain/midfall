import Midfall.Compiler.Evaluator.Execute
import Midfall.Compiler.Accumulator.Linear

/-!
The same two linearization stores follow the external and inline
numerators. The public postcondition names precisely the four values
used by the opening, with explicit frame and accumulator obligations.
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

open Midfall.Halo2 Midfall.Assumptions
open Midfall.Lowering (FrR bytesAt)
open Midfall.Generator (PlannedQuotient)
open Vm.Execution (vkBase ySlot Live Covered checkResults inputFields windows resultSlot selectorSlot)
open Direct.Structured (Bindings Output folded)
variable {l : Vm.Plan} {B : Bindings} {O : Output} {m : Vm.Memory}
  {G : Type} {vk : VerifyingKey FrR G} {out : CertOut}
  {plan : PlannedQuotient} {ext : QuotientExternal} {es : Direct.Terms r}

open Midfall.LoweringV2 (callsOf)
open Bridge.Evaluator (calleeState responseOf)
open YulSemantics.EVM (CallResponse CallKind)

variable {product : PairingProduct} {world : ExecEnv} {lyt : Layout}
  {addr : U256} {req : Call} {resp : CallResponse}
  {ys : List (Ident × U256)} {whole : Body} {c' : ExternalCalls}

variable {pin : Pin} {amount : U256} {err : Nat} {e : Expr Op}
open Midfall.LoweringV2.Blocks.TraceReturn (failFDecl)

open Midfall.LoweringV2 (constTableOf)
open Direct (heap)
open Vm.Execution (Free mainSlot)

open Solidity (LinearRead QuotientValues Preserved beforeWrites)
open Midfall.Lowering.GenAst (emitQuotientLinAt)
open Midfall.Lowering.Inline (inlineContractConstants)

variable {alg : LinearRead G}

def linear (out : CertOut) : Body :=
  inlineContractConstants (constTableOf out.out.model) (emitQuotientLinAt out.out.model.k)

def Placed (out : CertOut) (ext : QuotientExternal) : Prop :=
  Source.Addresses out (constTableOf out.out.model) ∧ out.out.model.k < 2^256 ∧
  Solidity.Slots out ∧
  out.out.plan.memory.quotientReturnMptr + ext.outputLen ≤ Source.xSlot out ∧
  Kept out.out.plan ext ∧
  Accumulator.Away out.out.plan (Source.quotientSlot out) 64

instance (out : CertOut) (ext : QuotientExternal) : Decidable (Placed out ext) := by
  unfold Placed; infer_instance

def Scalars (out : CertOut) (alg : LinearRead G) : Prop :=
  alg.splittingFactor = alg.x ^ (2^out.out.model.k - 1) ∧
  alg.xn = alg.x ^ (2^out.out.model.k)

structure Post (out : CertOut) (ext : QuotientExternal) (alg : LinearRead G)
    (y : FrR) (es : Direct.Terms r) (s t : EvmState) : Prop extends Opening.Frame s t where
  values : QuotientValues out t alg y es
  carry : Accumulator.Carry out.out.plan s t
  frame : ∀ p, out.out.plan.memory.quotientReturnMptr + ext.outputLen ≤ p →
    Preserved out p → heap t p = heap s p
  state : t = {s with
    memory := t.memory, activeWords := t.activeWords, returndata := t.returndata}

theorem Placed.linearize (place : Placed out ext) (scalars : Scalars out alg)
    (f : FunEnv (Dialect c g)) {V : VEnv (Dialect c g)}
    (hr : V.get "r" = some (word r))
    (hx : heap s (Source.xSlot out) = frWord alg.x) :
    ∃ t, ExecStmts (Dialect c g) f V s (linear out) V t .normal ∧
      Solidity.Delivered (.qvm out) s t alg := by
  obtain ⟨⟨hs,hd,hn,_,hsb,hdb⟩,hk,_⟩ := place
  have run := Linear.emitted f s V _ out.out.model.k _ _ hs hd hn
    (by decide : r < 2^256) hr hk (by omega) (by omega) alg.x hx
  refine ⟨_,run,?_⟩
  have he := Linear.effects s out.out.model.k (Source.xSlot out) (Source.quotientSlot out) alg.x
  unfold Solidity.Delivered
  rw [scalars.1,scalars.2]
  exact ⟨he.1,he.2.1,he.2.2.1,rfl⟩

theorem Result.finish (res : Result out.out.plan ext B m s t es)
    (place : Placed out ext) (lin : Solidity.Delivered (.qvm out) t u alg) :
    Post out ext alg (m 0 (ySlot out.out.plan)) es s u := by
  obtain ⟨_,_,⟨_,hd,_,coeff⟩,_,keep,away⟩ := place
  have carry := (res.carry keep).trans (Accumulator.Carry.linear (art := .qvm out) away lin)
  obtain ⟨split,factor,frame,state⟩ := lin
  have final : u = {s with
      memory := u.memory, activeWords := u.activeWords, returndata := u.returndata} := by
    have he : u.returndata = t.returndata := by rw [state]
    rw [he]
    exact state.trans (congrArg (fun x : EvmState =>
      {x with memory := u.memory, activeWords := u.activeWords}) res.state)
  refine ⟨?_,⟨(frame _ hd).trans res.expected,
    fun k hk => (frame _ (coeff k hk)).trans (res.selectors k hk),split,factor⟩,
    carry,fun p hp h => (frame p h.2).trans (res.frame p hp h.1),final⟩
  rw [final]
  exact ⟨Bridge.WorldEq.refl s,rfl,rfl⟩

theorem Result.linearize (res : Result out.out.plan ext B m s t es)
    (place : Placed out ext) (scalars : Scalars out alg)
    (f : FunEnv (Dialect c g)) {V : VEnv (Dialect c g)}
    (hr : V.get "r" = some (word r)) (hx : heap s (Source.xSlot out) = frWord alg.x) :
    ∃ u, ExecStmts (Dialect c g) f V t (linear out) V u .normal ∧
      Post out ext alg (m 0 (ySlot out.out.plan)) es s u := by
  have hu := res.frame _ place.2.2.2.1 place.2.2.1.1.1
  obtain ⟨_,run,lin⟩ := place.linearize scalars f hr (hu.trans hx)
  exact ⟨_,run,res.finish place lin⟩

theorem Post.pre {w' : FrR} (h : Post out ext alg w' es t u) (early : Quiet s t) :
    Post out ext alg w' es s u := by
  refine ⟨?_,h.values,(Accumulator.Carry.of_memory early.mem).trans h.carry,?_,?_⟩
  · exact (show Opening.Frame s t by rw [early]; exact ⟨Bridge.WorldEq.refl s,rfl,rfl⟩).trans h.toFrame
  · intro p hp hs
    rw [h.frame p hp hs,heap,heap,early.mem]
  · exact h.state.trans (congrArg (fun x : EvmState =>
      {x with memory := u.memory, activeWords := u.activeWords, returndata := u.returndata}) early)

#assert_axioms Placed.linearize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Result.finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms Result.linearize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Post.pre [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

