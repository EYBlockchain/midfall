import Midfall.Compiler.Evaluator.Linearization

/-!
End-to-end execution of the guarded external numerator followed by
the real linearization block. This covers both native outcomes. A
zero witness that faults in Lean reverts before the evaluator call.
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

open Direct.Structured (guardValid guardBody guard_pass guard_fail inverseFault)
open Midfall.Generator.Certified (GenInput)


def block (out : CertOut) (ext : QuotientExternal) (pin : Pin) (O : Output) : Body :=
  guardBody O ++ caller out.out.plan ext (some pin) ++ linear out

def Computes (out : CertOut) (ext : QuotientExternal) (pin : Pin) (O : Output)
    (alg : LinearRead G) (m : Vm.Memory) (f : FunEnv (Dialect c g))
    (V : VEnv (Dialect c g)) (s : EvmState) : Except Fault (Direct.Terms r) → Prop
  | .ok es =>
    ∃ t, ExecStmts (Dialect c g) f V s (block out ext pin O) V t .normal ∧
      Post out ext alg (m 0 (ySlot out.out.plan)) es s t
  | .error e =>
    e = inverseFault ∧ ∃ t, ExecStmts (Dialect c g) f V s (block out ext pin O) V t .halt ∧
      t = {s with activeWords := t.activeWords, halted := some (.revert,[])}

theorem Certificate.quotient (h : Certificate n vk out B O ext src plan)
    (place : Placed out ext) (scalars : Scalars out alg)
    (hc : Direct.Structured.compile vk B.input = .ok O) (gv : guardValid B O = true)
    (hs : Live out.out.plan B m s) (tri : Lagrange vk B m)
    (hx : heap s (Source.xSlot out) = frWord alg.x)
    (bound : BoundAt c world lyt addr pin src) (hp : Pinned pin s.env addr)
    (gas : GasReady g) (f : FunEnv (Dialect c g)) {V : VEnv (Dialect c g)}
    (hv : V.get "quotientEvaluator" = some addr) (hr : V.get "r" = some (word r)) :
    Computes out ext pin O alg m f V s (Native vk B m) := by
  obtain ⟨_,_,math⟩ := h.math
  have native := math.native hc tri
  by_cases good : O.good m
  · rw [ite_eq_left good] at native
    rw [native]
    obtain ⟨u,guard,early⟩ := guard_pass f V hs.reads gv good
    have quiet : Quiet s u := early
    have hu : Pinned pin u.env addr := quiet.env.symm ▸ hp
    obtain ⟨t,run,post⟩ :=
      h.execute hc tri native (hs.restrict quiet.mem) bound hu gas f hv
    have x : heap u (Source.xSlot out) = frWord alg.x := by rw [heap,quiet.mem];exact hx
    obtain ⟨_,lin,final⟩ := post.linearize place scalars f hr x
    exact ⟨_,Sequence.append (Sequence.append guard run) lin,final.pre quiet⟩
  · rw [native,ite_eq_right good]
    obtain ⟨_,halt,done⟩ := guard_fail f V hs.reads gv good
    exact ⟨rfl,_,Sequence.stop (Sequence.stop halt (by decide) _) (by decide) _,done⟩

theorem Computes.every {f : FunEnv (Dialect c g)} {V W : VEnv (Dialect c g)}
    {native : Except Fault (Direct.Terms r)}
    (h : Computes out ext pin O alg m f V s native) (fc : c.Functional) (fg : g.Functional)
    (run : ExecStmts (Dialect c g) f V s (block out ext pin O) W t o) :
    W = V ∧ match native with
      | .ok es => o = .normal ∧ Post out ext alg (m 0 (ySlot out.out.plan)) es s t
      | .error e => e = inverseFault ∧ o = .halt ∧
        t = {s with activeWords := t.activeWords, halted := some (.revert,[])} := by
  cases native with
  | ok es =>
    obtain ⟨_,exec,post⟩ := h
    obtain ⟨rfl,rfl,rfl⟩ := ExecStmts.det (dialect_deterministic fc fg) run exec
    exact ⟨rfl,rfl,post⟩
  | error err =>
    obtain ⟨fault,_,exec,post⟩ := h
    obtain ⟨rfl,rfl,rfl⟩ := ExecStmts.det (dialect_deterministic fc fg) run exec
    exact ⟨rfl,fault,rfl,post⟩

section Input

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {gi : GenInput r G₁ G₂ Gₜ} {alg : LinearRead G₁}

theorem Scalars.from_read (hn : gi.vk.domain.n = 2 ^ gi.vk.domain.k)
    (hk : gi.vk.domain.k = out.out.model.k) (ha : Solidity.FromRead gi alg) :
    Scalars out alg := by
  obtain ⟨_,_,_,_,_,_,_,_,read⟩ := ha
  obtain ⟨hxn,hf⟩ := LoweringV3.readAlgebra_run_xn read
  rw [LoweringV3.LagrangeAlg.powVartime_eq_pow,VerifyingKey.n,hn,hk] at hf
  refine ⟨hf,?_⟩
  rw [hxn,hf,← pow_succ,Nat.sub_add_cancel (by exact Nat.pow_pos (by decide))]

theorem linear_eq (gi : GenInput r G₁ G₂ Gₜ) (out : CertOut) :
    linear out = Solidity.linearPart gi (.qvm out) := rfl

end Input

#assert_axioms Certificate.quotient [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.every [propext, Classical.choice, Quot.sound] native []
#assert_axioms Scalars.from_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms linear_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

