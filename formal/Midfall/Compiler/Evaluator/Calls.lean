import Midfall.Compiler.Evaluator.Inputs
import Midfall.LoweringV3.RunMono

/-!
An explicit source-level STATICCALL slot. The slot executes the
evaluator obtained from the pinned source, in a fresh independent
callee frame. No equality of runtime hashes implies this binding.
The existing precompile derivations lift intact into this machine.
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
abbrev Call := YulSemantics.EVM.CallRequest

variable {product : PairingProduct} {world : ExecEnv} {lyt : Layout}
  {addr : U256} {req : Call} {resp : CallResponse}
  {ys : List (Ident × U256)} {whole : Body} {c' : ExternalCalls}


def fresh (world : ExecEnv) (lyt : Layout) (addr : U256)
    (s : EvmState) (req : Call) : EvmState :=
  { calleeState world lyt addr s req with
    memory := storeWord (fun _ => 0) 64 128
    activeWords := 3 }

theorem fresh_free : free (fresh world lyt addr s req) = 128 := by
  change (loadWord (storeWord (fun _ => 0) 64 128) 64).toNat = 128
  rw [Midfall.Yul.Word.loadWord_storeWord_same]
  rfl

theorem fresh_clear :
    Midfall.LoweringV2.ZeroAbove (fresh world lyt addr s req).memory := by
  intro i hi
  exact ite_eq_right (by omega)

def responds (world : ExecEnv) (lyt : Layout) (addr : U256) (src : Bytes)
    (req : Call) (s : EvmState) (resp : CallResponse) : Prop :=
  req.kind = .staticcall ∧ ∃ p V t o,
    parse src = some p ∧ YulSemantics.Run evm p.body (fresh world lyt addr s req) V t o ∧
    resp = responseOf s (committedState (fresh world lyt addr s req) t)

def calls (product : PairingProduct) (world : ExecEnv) (lyt : Layout)
    (addr : U256) (src : Bytes) : ExternalCalls :=
  Bridge.honestCalls product addr (responds world lyt addr src)

def Separate (addr : U256) : Prop := accountKey addr ∉ ([11,12,15,5] : List Nat)

theorem responds_unique {other : CallResponse}
    (h : responds world lyt addr src req s resp) (h' : responds world lyt addr src req s other) :
    resp = other := by
  obtain ⟨_,p,V,t,o,hp,run,rfl⟩ := h
  obtain ⟨_,q,X,u,z,hq,run',rfl⟩ := h'
  cases Option.some.inj (hp.symm.trans hq)
  obtain ⟨_,rfl,_⟩ := run_det run run'
  rfl

theorem responds_quiet (h : responds world lyt addr src req s resp) :
    resp.world = CallWorld.ofState s := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
  unfold responseOf
  split <;> rfl

theorem responds_gas (amount : U256) (h : responds world lyt addr src req s resp) :
    responds world lyt addr src {req with gas := amount} s resp := h

theorem calls_functional (product : PairingProduct) (world : ExecEnv) (lyt : Layout)
    (src : Bytes) (ha : Separate addr) :
    (calls product world lyt addr src).Functional :=
  Bridge.honestCalls_functional product addr (responds world lyt addr src)
    (fun _ _ _ _ => responds_unique) ha

theorem extends_calls (world : ExecEnv) (lyt : Layout) (addr : U256) (src : Bytes) :
    ∀ req st r, (callsOf product).Call req st r → (calls product world lyt addr src).Call req st r := by
  rintro req st r (h|⟨_,h⟩)
  · exact Or.inl h
  · exact h.elim

theorem open_mono (le : ∀ req st r, c.Call req st r → c'.Call req st r)
    (exec : ExecStmts (Dialect c g) [hoist (Dialect c g) whole] xs s b ys t o) :
    ExecStmts (Dialect c' g) [hoist (Dialect c' g) whole] xs s b ys t o := by
  have incl : Lift.Le (Dialect c g).Builtin (Dialect c' g).Builtin :=
    fun h => Midfall.LoweringV3.RunMono.builtinWithExternal_mono le h
  have run := Lift.step (i := (Dialect c g).Builtin) (j := (Dialect c' g).Builtin) incl exec
  rw [Lift.enters] at run
  exact run

theorem lift (world : ExecEnv) (lyt : Layout) (addr : U256) (src : Bytes)
    (exec : ExecStmts (Dialect (callsOf product) g)
      [hoist (Dialect (callsOf product) g) whole] xs s b ys t o) :
    ExecStmts (Dialect (calls product world lyt addr src) g)
      [hoist (Dialect (calls product world lyt addr src) g) whole] xs s b ys t o :=
  open_mono (extends_calls world lyt addr src) exec

theorem guarded_mono (le : ∀ req st r, c.Call req st r → c'.Call req st r)
    (exec : ExecStmts (Permissions.guarded c g floor)
      [hoist (Permissions.guarded c g floor) whole] xs s b ys t o) :
    ExecStmts (Permissions.guarded c' g floor)
      [hoist (Permissions.guarded c' g floor) whole] xs s b ys t o := by
  have incl : Lift.Le (Permissions.guarded c g floor).Builtin
      (Permissions.guarded c' g floor).Builtin :=
    fun h => ⟨h.1,Midfall.LoweringV3.RunMono.builtinWithExternal_mono le h.2⟩
  have run := Lift.step (i := (Permissions.guarded c g floor).Builtin)
    (j := (Permissions.guarded c' g floor).Builtin) incl exec
  rw [Lift.enters] at run
  exact run

#assert_axioms fresh_free [propext, Quot.sound] native []
#assert_axioms fresh_clear [propext, Quot.sound] native []
#assert_axioms responds_unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms responds_quiet [propext, Classical.choice, Quot.sound] native []
#assert_axioms responds_gas [propext, Classical.choice, Quot.sound] native []
#assert_axioms calls_functional [propext, Classical.choice, Quot.sound] native []
#assert_axioms extends_calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms open_mono [propext, Quot.sound] native []
#assert_axioms lift [propext, Classical.choice, Quot.sound] native []
#assert_axioms guarded_mono [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

