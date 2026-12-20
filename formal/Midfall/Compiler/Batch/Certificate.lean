import Midfall.Compiler.Batch.Combination

/-! Terminal equivalence for the emitted accumulator batch, final pairing and return. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Batch

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open Midfall.Yul YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  Outcome lookupFun hoist)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Direct (num word number_eval)
open Vm.Execution (Expr Stmt Block)
open Opening (Outside Frame store copy copy_read returned returned_bytes returned_outside
  returned_frame returned_buffer bytesAt_add Curve)
open Midfall.LoweringV2.Blocks

variable {G : Type}
variable {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {s t u : EvmState} {codec : G1Codec G} {a : Fr r} {p q n m : Nat}

variable {V : VEnv (Dialect (callsOf product) gas)}
  {f : FunEnv (Dialect (callsOf product) gas)}

open Midfall.LoweringW
open Solidity (At Exact)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {R : Render r G₁ G₂ Gₜ} {s₀ : EvmState}
  {d : DualMSM (Fr r) G₁ G₂ Gₜ} {acc : KzgAcc (Fr r) G₁ G₂ Gₜ}
  {iw : Array Word256}

variable {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut}

def validate (gi : GenInput r G₁ G₂ Gₜ) (o : CertOut) :=
  check o ((renderOf gi o).slice .finalPairing)

structure Verified (R : Render r G₁ G₂ Gₜ) : Prop where
  batch : Fits (layout R.plan)
  final : (Final.layout R.plan).Fits
  pin : Final.Pinned (Final.layout R.plan) R.consts
  body : R.slice .finalPairing = program (layout R.plan)

theorem valid (ok : validate gi out = true) : Verified (renderOf gi out) := by
  obtain ⟨last,fit,h⟩ := checked ok
  have hl := (Final.check_iff _).mp last
  exact ⟨fit,hl.1,hl.2,h⟩

theorem Verified.halt (v : Verified R)
    (hf : Final.Routines (Final.layout R.plan) f)
    (payload : LoweringV3.PayloadAgrees R) (env : EnvAgrees R.E R.vk R.pv R.params R.sG2gen)
    (holds : Eip2537.Holds (P := P) R.E.g1 ⟨R.encG2⟩ product) (hc : G1CodecLaws R.E.g1)
    (ha : Aligned d) (read : Read R iw acc) (keep : Carries R t acc)
    (hp : Opening.Paired R.E.g1 R.plan d.left.eval d.right.eval s t)
    (key : Final.Key R.pv s) (hh : useHash t)
    (hr : V.get "r" = some (word r)) (hs : V.get "success" = some 1) :
    ∃ u, WorldEq s u ∧ ExecStmts (Dialect (callsOf product) gas) f V t
      (R.slice .finalPairing ++ R.slice .traceReturn) V
      (Final.terminal (Final.layout R.plan) u (accFinalCheck R keccak256 iw d)) .halt := by
  obtain ⟨u,he,hu⟩ := paired (f := f) ha keep hp v.batch (Curve.of_holds hc holds) hh hr hs
  have h := Final.input_correct (d := join d acc (scalar R d acc)) payload env holds hu key
  rw [read.check,v.body,Final.finish_eq v.pin]
  exact ⟨u,hu.world,Step.seqCons he (Final.run_terminal v.final hf hs h.1 h.2)⟩

/-- Both true and false branches terminate. Every possible observation
is the corresponding committed result, including rollback on rejection. -/
theorem Verified.result (v : Verified R)
    (hf : Final.Routines (Final.layout R.plan) f)
    (payload : LoweringV3.PayloadAgrees R) (env : EnvAgrees R.E R.vk R.pv R.params R.sG2gen)
    (holds : Eip2537.Holds (P := P) R.E.g1 ⟨R.encG2⟩ product) (hc : G1CodecLaws R.E.g1)
    (ha : Aligned d) (read : Read R iw acc) (keep : Carries R t acc)
    (hp : Opening.Paired R.E.g1 R.plan d.left.eval d.right.eval s t)
    (key : Final.Key R.pv s) (hh : useHash t)
    (hr : V.get "r" = some (word r)) (hs : V.get "success" = some 1)
    (world : WorldEq s₀ s) (hg : gas.Functional) :
    Exact s₀ (At f s₀ V t (R.slice .finalPairing ++ R.slice .traceReturn))
      (accFinalCheck R keccak256 iw d = true) := by
  obtain ⟨u,w,e⟩ := v.halt hf payload env holds hc ha read keep hp key hh hr hs
  let bit := accFinalCheck R keccak256 iw d
  refine ⟨Final.observed s₀ (Final.layout R.plan) u bit,?_,?_⟩
  · intro obs
    have he := At.done (q := []) (obs := obs) (s₀ := s₀) t
      (LoweringV3.callsOf_functional product) hg e
    rw [List.append_nil] at he
    exact he
  · have h := Final.observations (world.trans w) (Final.layout R.plan) bit
    by_cases ok : bit = true
    · exact Or.inl ⟨ok,h.1.mpr ok⟩
    · exact Or.inr ⟨ok,h.2.mpr (Bool.eq_false_iff.mpr ok)⟩


#assert_axioms valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Verified.halt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Verified.result [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Batch
