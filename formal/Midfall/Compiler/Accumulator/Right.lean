import Midfall.Compiler.Accumulator.Left

/-! The right-hand call uses the difference of the advancing scratch
pointer and its starting address. With no fixed-base tail this
difference is exactly 160, including on paths with a disabled call. -/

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

def rightPoint (iw : Array Word256) (i : Nat) := readPoint iw (i+6)
def rightScalar (iw : Array Word256) (i : Nat) := iw.getD (i+11) (0 : U256)
def rightResult (codec : G1Codec G) (iw : Array Word256) (i : Nat) :=
  result codec (leftResult codec iw i) (rightPoint iw i) (rightScalar iw i)

set_option maxHeartbeats 600000 in
theorem right_body (f : FunEnv (Dialect (callsOf product) gas)) (hl : Layout l offset)
    (q p : Point) (z : Mark)
    (hw : wordFrom s.env.calldata (word (cursor l (offset+11))).toNat = w) :
    ExecStmt (Dialect (callsOf product) gas) f
      (rightVars l offset q p (word (scratch l)) (withPoint z p)) (put s (rhs l) p)
      (.block (rightBlock (sites l)))
      (rightVars l offset q p (word (scratch l)+160) (withScalar z p w))
      (prepared s (rhs l) (scratch l) p w) .normal := by
  have hsp := hl.2.2.2.2
  have hd : rhs l < 2^256 := by unfold Layout at hl; omega
  let U := rightVars l offset q p (word (scratch l)+160) (withScalar z p w)
  refine Sequence.scope (W := ("rhs_scalar",w)::U) ?_ rfl
  refine Val.bind (read_scalar (localVar "rhs_scalar_ptr" (word (cursor l (offset+11))) rfl) hw) ?_
  refine Val.assign (Val.and (localVar "out" (b2w (withPoint z p).ok) rfl)
    (Val.lt (localVar "rhs_scalar" w rfl) (localVar "r" (word r) rfl))) ?_
  rw [side_enable]
  refine Val.pop (localVar "rhs_is_id" (b2w p.isId) rfl) ?_
  refine Val.copy (localVar "acc_pair_ptr" (word (scratch l)) rfl)
    (literal (rhs l)) (by omega) hd ?_
  refine Val.store (Val.add_lit 128 (localVar "acc_pair_ptr" (word (scratch l)) rfl))
    (localVar "rhs_scalar" w rfl) (by omega) ?_
  exact Val.assign (Val.add (localVar "acc_pair_ptr" (word (scratch l)) rfl)
    (literal 160)) Step.seqNil

set_option maxHeartbeats 700000 in
theorem right_end (hc : G1CodecLaws codec) (he : Eip2537.Holds (P := P) codec c₂ product)
    (hl : Layout l offset) (q p : Point) (z : Mark)
    (hw : wordFrom s.env.calldata (word (cursor l (offset+11))).toNat = w) :
    ∃ t, ExecStmts (Dialect (callsOf product) gas) f
      (rightVars l offset q p (word (scratch l)) (withPoint z p)) (put s (rhs l) p)
      ((right (sites l)).drop 5)
      (closedVars l offset q p (result codec z p w)) t .normal ∧
      Side codec z p w (rhs l) (scratch l) s t := by
  have hsp := hl.2.2.2.2
  have hd : rhs l < 2^256 := by unfold Layout at hl; omega
  let U := closedVars l offset q p (withScalar z p w)
  let W := closedVars l offset q p (result codec z p w)
  obtain ⟨t,call,ht⟩ := invoke_total (f := []::f) (V := U) (z := z)
    (len := yvar "acc_msm_len") hc he (by omega : scratch l < 2^256) hd
    (prepared_bytes s (rhs l) (scratch l) p w) rfl rfl rfl
    (fun _ => localVar "acc_msm_len" 160 rfl)
  refine ⟨t,?_,Side.of_loaded ht⟩
  refine Step.seqCons (right_body f hl q p z hw) ?_
  refine Val.bind (Val.sub (localVar "acc_pair_ptr" (word (scratch l)+160) rfl)
    (localVar "acc_scratch" (word (scratch l)) rfl)) ?_
  rw [show word (scratch l) + 160 - word (scratch l) = 160 by
    rw [BitVec.add_comm,BitVec.add_sub_cancel]]
  refine Sequence.cons (Step.ifTrue (localVar "acc_msm_len" 160 rfl)
    (show (160 : U256) ≠ 0 by decide) (Sequence.scope (W := W) ?_ rfl))
  exact Sequence.cons call

set_option maxHeartbeats 700000 in
theorem run_right (hc : G1CodecLaws codec) (he : Eip2537.Holds (P := P) codec c₂ product)
    (hl : Layout l offset) (hf : HasHelpers f l offset) (hr : Raw l offset s iw) :
    ∃ t, ExecStmts (Dialect (callsOf product) gas) ([]::f)
      (leftVars l offset (leftPoint iw offset) (leftResult codec iw offset)) s (right (sites l))
      (closedVars l offset (leftPoint iw offset) (rightPoint iw offset)
        (rightResult codec iw offset)) t .normal ∧
      Side codec (leftResult codec iw offset) (rightPoint iw offset) (rightScalar iw offset)
        (rhs l) (scratch l) s t := by
  have hn := hr.size
  let q := leftPoint iw offset
  let p := rightPoint iw offset
  let z := leftResult codec iw offset
  let w := rightScalar iw offset
  have hd : rhs l+128 ≤ 2^256 := by unfold Layout at hl; omega
  obtain ⟨t,body,ht⟩ := right_end (f := []::f) (w := w) hc he hl q p z
    (hr.at (i := offset+11) hl (by omega))
  refine ⟨t,?_,ht⟩
  have hdcl : lookupFun ([]::f) "load_acc_point" = some (pointDecl,f) := hf.point
  have hp : AtPoint s (word (cursor l (offset+6))) p := hr.point hl (by omega)
  refine Val.bind (Val.add (localVar "lhs_scalar_ptr" (word (cursor l (offset+5))) rfl)
    (literal 32)) ?_
  rw [show word 32 = word (32*1) from rfl,cursor_shift]
  refine Val.bind (Val.add (localVar "rhs_instance_ptr" (word (cursor l (offset+6))) rfl)
    (Val.mul (localVar "point_words" 5 rfl) (literal 32))) ?_
  rw [show (5:U256)*word 32 = word (32*5) from rfl,cursor_shift]
  refine Step.seqCons (Step.letVal (call_point hf hdcl hd hp ?_) rfl) ?_
  · exact Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil
      (localVar "limb_base" (word (2^56)) rfl)) (localVar "n" 7 rfl))
      (localVar "bits" 56 rfl)) (localVar "rhs_instance_ptr" (word (cursor l (offset+6))) rfl))
      (literal (rhs l))
  refine Val.assign (Val.and (localVar "out" (b2w z.ok) rfl)
    (localVar "rhs_ok" (b2w p.ok) rfl)) ?_
  rw [and_word]
  refine Val.bind (localVar "acc_scratch" (word (scratch l)) rfl) ?_
  exact body

#assert_axioms right_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms right_end [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_right [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

