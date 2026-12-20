import Midfall.Compiler.Accumulator.Locals

/-! The left carried scalar is read exactly once. Even when it is zero,
the enabled branch still invokes G1MSM and validates the point. -/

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

variable {G G₂ Gₜ : Type}
  [Group G] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G G₂ Gₜ]
variable {codec : G1Codec G} {c₂ : G2Enc G₂} {product : PairingProduct} {gas : ExternalGas}
  {f : FunEnv (Dialect (callsOf product) gas)} {V : VEnv (Dialect (callsOf product) gas)}
  {s t u : EvmState} {dst sp : Nat} {q : Point} {w : U256}

open Val (localVar literal)
variable {l : Vm.Plan} {offset : Nat} {iw : Array Word256}

def leftPoint (iw : Array Word256) (i : Nat) := readPoint iw i
def leftScalar (iw : Array Word256) (i : Nat) := iw.getD (i+5) (0 : U256)
def leftResult (codec : G1Codec G) (iw : Array Word256) (i : Nat) :=
  result codec initial (leftPoint iw i) (leftScalar iw i)

set_option maxHeartbeats 700000 in
theorem left_body (hc : G1CodecLaws codec) (he : Eip2537.Holds (P := P) codec c₂ product)
    (hl : Layout l offset) (q : Point)
    (hw : wordFrom s.env.calldata (word (cursor l (offset+5))).toNat = w) :
    ∃ t, ExecStmt (Dialect (callsOf product) gas) f
      (leftVars l offset q (withPoint initial q)) (put s (lhs l) q)
      (.block (leftBlock (sites l)))
      (leftVars l offset q (result codec initial q w)) t .normal ∧
      Side codec initial q w (lhs l) (scratch l) s t := by
  have hsp : scratch l + 160 ≤ 2^256 := hl.2.2.2.2
  have hd : lhs l < 2^256 := by unfold Layout at hl; omega
  let U := leftInner l offset q w (withScalar initial q w)
  obtain ⟨t,call,ht⟩ := invoke_total (f := []::f) (V := U) (z := initial)
    (len := ylit 160) hc he (by omega : scratch l < 2^256) hd
    (prepared_bytes s (lhs l) (scratch l) q w) rfl rfl rfl (fun _ => literal 160)
  refine ⟨t,?_,Side.of_loaded ht⟩
  refine Sequence.scope (W := leftInner l offset q w (result codec initial q w)) ?_ rfl
  refine Val.bind (read_scalar (localVar "lhs_scalar_ptr" (word (cursor l (offset+5))) rfl) hw) ?_
  refine Val.assign (Val.and (localVar "out" (b2w (withPoint initial q).ok) rfl)
    (Val.lt (localVar "lhs_scalar" w rfl) (localVar "r" (word r) rfl))) ?_
  rw [side_enable]
  refine Val.pop (localVar "lhs_is_id" (b2w q.isId) rfl) ?_
  refine Val.copy (localVar "acc_scratch" (word (scratch l)) rfl)
    (literal (lhs l)) (by omega) hd ?_
  refine Val.store (Val.add_lit 128 (localVar "acc_scratch" (word (scratch l)) rfl))
    (localVar "lhs_scalar" w rfl) (by omega) ?_
  exact Sequence.cons call

set_option maxHeartbeats 700000 in
theorem run_left (hc : G1CodecLaws codec) (he : Eip2537.Holds (P := P) codec c₂ product)
    (hl : Layout l offset) (hf : HasHelpers f l offset) (hr : Raw l offset s iw) :
    ∃ t, ExecStmts (Dialect (callsOf product) gas) ([]::f)
      (leadVars l offset initial) s (left (scratch l) (sites l))
      (leftVars l offset (leftPoint iw offset) (leftResult codec iw offset)) t .normal ∧
      Side codec initial (leftPoint iw offset) (leftScalar iw offset) (lhs l) (scratch l) s t := by
  have hn := hr.size
  let q := leftPoint iw offset
  let w := leftScalar iw offset
  have hd : lhs l+128 ≤ 2^256 := by unfold Layout at hl; omega
  obtain ⟨t,body,ht⟩ := left_body (f := []::f) (w := w) hc he hl q
    (hr.at (i := offset+5) hl (by omega))
  refine ⟨t,?_,ht⟩
  have hdcl : lookupFun ([]::f) "load_acc_point" = some (pointDecl,f) := hf.point
  have hp : AtPoint s (word (cursor l offset)) q := hr.point hl (by omega)
  refine Step.seqCons (Step.letVal (call_point hf hdcl hd hp ?_) rfl) ?_
  · exact Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil
      (localVar "limb_base" (word (2^56)) rfl)) (localVar "n" 7 rfl))
      (localVar "bits" 56 rfl)) (localVar "acc_instance_ptr" (word (cursor l offset)) rfl))
      (literal (lhs l))
  refine Val.assign (Val.and (localVar "out" (b2w initial.ok) rfl)
    (localVar "lhs_ok" (b2w q.ok) rfl)) ?_
  rw [and_word]
  refine Val.bind (literal (scratch l)) ?_
  exact Sequence.cons body

#assert_axioms left_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_left [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

