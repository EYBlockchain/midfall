import Midfall.Compiler.Weights.Code

/-! Executable layout, domain, payload and code certificate for the
Lagrange stage. No dynamic assumptions about disjointness or the
relation of a layout to this verifier key are needed at execution. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun restore)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst (yop yvar ylit yexpr ylet yset ysetN yif yfor ycall)
open Direct (word num heap number_eval)
open Opening (store Frame)
open Source (Body)

open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV3 (parseTraceReadCount readAlgebraQuotientCount payloadWord)

variable {G : Type}

structure Fits (w : Config) : Prop where
  k : w.k < 64
  size : w.n < 2^31
  m : 2 ≤ w.m
  vk : w.vk + 224 ≤ w.scratch
  x : w.x + 32 ≤ w.scratch
  input : w.instanceBase + 32*w.n < 2^256
  floor : 32 ≤ w.scratch
  space : w.scratch + 32*(w.count-1) + 192 ≤ w.d
  capacity : w.limit < 2^256
  out : w.out + 192 ≤ w.scratch

instance (w : Config) : Decidable (Fits w) :=
  decidable_of_iff (w.k < 64 ∧ w.n < 2^31 ∧ 2 ≤ w.m ∧
    w.vk + 224 ≤ w.scratch ∧ w.x + 32 ≤ w.scratch ∧ w.instanceBase + 32*w.n < 2^256 ∧
    32 ≤ w.scratch ∧ w.scratch + 32*(w.count-1) + 192 ≤ w.d ∧ w.limit < 2^256 ∧
    w.out + 192 ≤ w.scratch)
    ⟨fun ⟨a,b,c,d,e,f,g,h,i,j⟩ => ⟨a,b,c,d,e,f,g,h,i,j⟩,
     fun ⟨a,b,c,d,e,f,g,h,i,j⟩ => ⟨a,b,c,d,e,f,g,h,i,j⟩⟩

def Config.free (w : Config) (p n : Nat) : Prop :=
  (p+n ≤ w.out ∨ w.out+192 ≤ p) ∧ (p+n ≤ w.scratch ∨ w.limit ≤ p)

instance (w : Config) (p n : Nat) : Decidable (w.free p n) := by unfold Config.free; infer_instance

def Outputs (m : VerifierMemoryLayout) : Prop :=
  let base := pn m.xNMptr
  pn m.xNMinus1InvMptr = base+32 ∧ pn m.lLastMptr = base+64 ∧
  pn m.lBlindMptr = base+96 ∧ pn m.l0Mptr = base+128 ∧ pn m.instanceEvalMptr = base+160

instance (m : VerifierMemoryLayout) : Decidable (Outputs m) := by unfold Outputs; dsimp only; infer_instance

def commitments (vk : VerifyingKey FrR G) :=
  parseTraceReadCount vk + readAlgebraQuotientCount Features.solidity vk

def regions (vk : VerifyingKey FrR G) (l : Vm.Plan) (pv : PlanView) : List (Nat × Nat) :=
  let m := l.memory
  [ (pn m.vkMptr,pv.vk.len), (pn m.thetaMptr,32), (pn m.betaMptr,32), (pn m.gammaMptr,32)
  , (pn m.trashChallengeMptr,32), (pn m.yMptr,32), (pn m.xMptr,32), (pn m.x1Mptr,32)
  , (pn m.x2Mptr,32), (pn m.x3Mptr,32), (pn m.x4Mptr,32), (pn m.fComMptr,128)
  , (pn m.piMptr,128), (pn m.qEvalCptrMptr,32), (pn m.g1IdentityMptr,128)
  , (pn m.reversedEvalsMptr,32*NativeSchedule.evalCount vk)
  , (pn m.commsMptrBase,128*commitments vk) ]

def Protected (vk : VerifyingKey FrR G) (l : Vm.Plan) (pv : PlanView) : Prop :=
  ∀ z ∈ regions vk l pv, (config l pv).free z.1 z.2

instance (vk : VerifyingKey FrR G) (l : Vm.Plan) (pv : PlanView) :
    Decidable (Protected vk l pv) := by unfold Protected; infer_instance

def Domain (vk : VerifyingKey FrR G) (w : Config) : Prop :=
  vk.domain.k = w.k ∧ vk.n = 2^w.k ∧
  vk.domain.omegaInv * vk.domain.omega = 1 ∧ vk.domain.omega ^ vk.n = 1

instance (vk : VerifyingKey FrR G) (w : Config) : Decidable (Domain vk w) := by
  unfold Domain; infer_instance

def Header (vk : VerifyingKey FrR G) (pv : PlanView) : Prop :=
  payloadWord pv 3 = frWord vk.domain.barycentricWeight ∧
  payloadWord pv 4 = frWord vk.domain.omega ∧
  payloadWord pv 6 = frWord (vk.domain.omegaInv ^ pv.numNegLagranges)

instance (vk : VerifyingKey FrR G) (pv : PlanView) : Decidable (Header vk pv) := by
  unfold Header; infer_instance

def stageCheck (vk : VerifyingKey FrR G) (l : Vm.Plan) (pv : PlanView) (cs : Source.Table) : Bool :=
  let w := config l pv
  decide (Fits w) && decide (Outputs l.memory) && decide (Protected vk l pv) &&
  decide (Domain vk w) && decide (Header vk pv) &&
  (cs.lookup "MODEXP_GAS").isSome &&
  (match vk.cs.blindingFactors with
    | .ok bf => decide (w.m = bf+1)
    | .error _ => false) &&
  YulSemantics.SyntaxEq.stmtsBeq (closed cs pv) (w.code cs)

structure Checked (vk : VerifyingKey FrR G) (l : Vm.Plan) (pv : PlanView) (cs : Source.Table) : Prop where
  fits : Fits (config l pv)
  outputs : Outputs l.memory
  protect : Protected vk l pv
  domain : Domain vk (config l pv)
  header : Header vk pv
  gas : ∃ n, cs.lookup "MODEXP_GAS" = some n
  blind : ∃ bf, vk.cs.blindingFactors = .ok bf ∧ (config l pv).m = bf+1
  code : closed cs pv = (config l pv).code cs

variable {vk : VerifyingKey FrR G} {l : Vm.Plan} {pv : PlanView} {cs : Source.Table}

theorem stageCheck_ok (h : stageCheck vk l pv cs = true) : Checked vk l pv cs := by
  simp only [stageCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩,f⟩,k⟩ := h
  refine ⟨a,b,c,d,e,Option.isSome_iff_exists.mp g,?_,YulSemantics.SyntaxEq.stmtsBeq_eq _ _ k⟩
  split at f
  · exact ⟨_, by assumption, of_decide_eq_true f⟩
  · contradiction

theorem Fits.bounds {w : Config} (h : Fits w) :
    w.scratch ≤ w.d ∧ w.d ≤ w.zero ∧ w.zero < w.stop ∧ w.stop < 2^256 := by
  have hs := h.space
  have hf := h.capacity
  simp only [Config.limit, Config.zero, Config.stop, Config.count, nodeCount] at *
  omega

theorem Fits.count_pos {w : Config} (h : Fits w) : 0 < w.count := by
  have := h.m
  unfold Config.count nodeCount
  omega

theorem Config.publicStop_le (w : Config) : w.publicStop ≤ w.stop := by
  unfold publicStop zero stop count nodeCount
  omega

#assert_axioms stageCheck_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Fits.bounds [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

