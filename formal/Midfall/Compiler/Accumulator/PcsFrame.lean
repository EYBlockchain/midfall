import Midfall.Compiler.Accumulator.Carry
import Midfall.Compiler.Opening.Certificate
import Midfall.Compiler.Opening.Run
import Midfall.Compiler.PointCheck.External

/-! Prove three independent memory intervals survive a successful PCS run.
Extra keep cells are appended behind the production inputs. The same
symbolic executor verifies their survival alongside all ordinary effects.
Determinism relates the resulting execution to any successful run. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Accumulator

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop lookupFun hoist)
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul (PairingProduct)
open Direct (word number_eval)
open Source (Table Body)


open Midfall.Generator.Certified (CertOut)
open Direct.Structured (Bindings)
open Opening (Heap Ready Inputs Cell)
open Midfall.Yul.Bridge (dialect_deterministic)

def markers (l : Vm.Plan) : Heap :=
  [(pn l.memory.vkMptr,.keep 32),(lhs l,.keep 128),(rhs l,.keep 128)]

def markedCell (h : Heap) (q n : Nat) : Bool :=
  match h.lookup q with
  | some (.keep m) => decide (m = n)
  | _ => false

def retained (l : Vm.Plan) (h : Heap) : Bool :=
  markedCell h (pn l.memory.vkMptr) 32 && markedCell h (lhs l) 128 && markedCell h (rhs l) 128

def pcsCheck {G : Type} (vk : VerifyingKey FrR G) (o : CertOut) (b : Bindings)
    (body : Body) : Bool :=
  let l := o.out.plan
  let e := Opening.symbols vk l b
  match Opening.generate vk o e with
  | none => false
  | some p =>
    match Opening.run (p.ctx vk l) (Opening.testFuel body) (Opening.initial vk o e ++ markers l) body with
    | none => false
    | some (out,_) => retained l out

variable {G : Type} {vk : VerifyingKey FrR G} {o : CertOut} {b : Bindings}
    {body : Body} {l : Vm.Plan}

theorem pcsChecked (h : pcsCheck vk o b body = true) :
    ∃ p : Opening.Program, ∃ out gs,
      Opening.run (p.ctx vk o.out.plan) (Opening.testFuel body)
        (Opening.initial vk o (Opening.symbols vk o.out.plan b) ++ markers o.out.plan)
        body = some (out,gs) ∧ retained o.out.plan out = true := by
  unfold pcsCheck at h
  dsimp only at h
  split at h
  · contradiction
  rename_i p _
  split at h
  · contradiction
  rename_i out gs hrun
  exact ⟨p,out,gs,hrun,h⟩

variable [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
  {ι : Inputs G} {s t : EvmState} {h out : Heap} {p n : Nat}

theorem add_markers (hr : Ready ι s s h) (l : Vm.Plan) : Ready ι s s (h ++ markers l) := by
  refine ⟨hr.toFrame,?_⟩
  intro p c hh
  rcases List.mem_append.mp hh with hh|hh
  · exact hr.live _ _ hh
  simp only [markers,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem keep_bytes (hr : Ready ι s t h) (hk : markedCell h p n = true) :
    bytesAt t p n = bytesAt s p n := by
  unfold markedCell at hk
  split at hk
  · rename_i m hm
    have : m = n := of_decide_eq_true hk
    subst m
    exact hr.live _ (.keep n) (Vm.Execution.lookup_mem hm)
  contradiction

theorem Carry.of_kept (hr : Ready ι s t h) (hk : retained l h = true) : Carry l s t := by
  simp only [retained,Bool.and_eq_true] at hk
  refine ⟨?_,keep_bytes hr hk.1.2,keep_bytes hr hk.2⟩
  have he := congrArg bytesToNatBE (keep_bytes hr hk.1.1)
  unfold bytesAt at he
  rw [LoweringV3.PcsRows.bytesToNatBE_readBytes_32,
    LoweringV3.PcsRows.bytesToNatBE_readBytes_32] at he
  exact BitVec.eq_of_toNat_eq he

variable {ctx : Opening.Context} {gs : List Vm.Term} {fuel : Nat}
    {product : PairingProduct} {gas : ExternalGas}
    {f : FunEnv (Dialect (callsOf product) gas)} {V : VEnv (Dialect (callsOf product) gas)}

theorem Carry.of_run (hg : gas.Functional)
    (hp : Opening.Preconditions ctx ι s f V)
    (hr : Ready ι s s h)
    (hok : Opening.run ctx fuel (h ++ markers l) body = some (out,gs))
    (hk : retained l out = true)
    (he : ExecStmts (Dialect (callsOf product) gas) f V s body V t .normal) :
    Carry l s t := by
  have det := dialect_deterministic (PointCheck.calls_functional product) hg
  rcases Opening.run_sound hp (add_markers hr l) hok with
    ⟨_,u,hu,hready⟩|⟨_,W,u,bs,hu,_⟩
  · obtain ⟨_,rfl,_⟩ := ExecStmts.det det he hu
    exact Carry.of_kept hready hk
  · cases (ExecStmts.det det he hu).2.2

#assert_axioms pcsChecked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Carry.of_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

