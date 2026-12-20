import Midfall.Compiler.Accumulator.Validation

/-! The top-level guard is the exact tail of the generated VK-loading
stage. It dispatches the two distinct error selectors using the return
flag from validate_public_accumulator. -/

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

variable {c : ExternalCalls} {gas : ExternalGas}
  {f : FunEnv (Dialect c gas)} {V W : VEnv (Dialect c gas)}
  {s t : EvmState} {l : Vm.Plan} {offset : Nat}

open Val (localVar literal)
open Solidity (HasFail reject fail_call)
open Midfall.LoweringV3.PcsRows (venv_set_eq_self)
open Midfall.LoweringV2.Blocks.VkLoading (vk_get_set_of_some)

def after (V : VEnv (Dialect c gas)) : VEnv (Dialect c gas) :=
  ("acc_precompile_failed",0)::V

def flagged (V : VEnv (Dialect c gas)) (z : Mark) : VEnv (Dialect c gas) :=
  ("acc_precompile_failed",b2w z.failed) :: V.set "success" (b2w z.ok)

theorem after_r (h : V.get "r" = some (word r)) : (after V).get "r" = some (word r) := h
theorem after_success (h : V.get "success" = some 1) : (after V).get "success" = some 1 := h

theorem flagged_success (h : V.get "success" = some 1) (z : Mark) :
    (flagged V z).get "success" = some (b2w z.ok) := vk_get_set_of_some h

theorem flagged_initial (h : V.get "success" = some 1) : flagged V initial = after V := by
  change ("acc_precompile_failed",0)::V.set "success" 1 = _
  rw [venv_set_eq_self h]
  rfl

theorem result_true {G : Type} {codec : G1Codec G} {z : Mark} {q : Point} {w : U256}
    (h : (result codec z q w).ok = true) : result codec z q w = initial := by
  unfold result at *
  split at h
  · rename_i he
    rw [ite_eq_left he]
    unfold tested at *
    dsimp only at h
    rw [h]
    rfl
  · contradiction

theorem validated_results (l : Vm.Plan) (offset : Nat) (z : Mark) :
    (validateDecl (c := c) (gas := gas) l offset).rets.map (fun r =>
      (VEnv.get (D := Dialect c gas) (tailVars z) r).getD (Dialect c gas).zero) =
      [b2w z.ok,b2w z.failed] := by
  rfl

theorem accepted (h : V.get "success" = some 1) (f : FunEnv (Dialect c gas)) (s : EvmState) :
    ExecStmts (Dialect c gas) f (flagged V initial) s (guardCode.drop 2) (after V) s .normal := by
  rw [flagged_initial h]
  exact Sequence.cons (Step.ifFalse (Val.isZero (localVar "success" 1 (after_success h))) rfl)

def selector (failed : Bool) := if failed then 0x84e81692 else 0xf27905ec

theorem failed (hf : HasFail f) (h : V.get "success" = some 1)
    (s : EvmState) (bad : Bool) :
    ExecStmts (Dialect c gas) f (flagged V ⟨false,bad⟩) s (guardCode.drop 2)
      (flagged V ⟨false,bad⟩) (reject s (selector bad)) .halt := by
  let W := flagged V ⟨false,bad⟩
  refine Sequence.cons (Step.ifTrue
    (Val.isZero (localVar "success" 0 (flagged_success h ⟨false,bad⟩)))
    (show (1 : U256) ≠ 0 by decide)
    (Sequence.scope (W := W) ?_ (by simp [W,YulSemantics.restore])))
  have hf' : HasFail ([]::f) := hf
  cases bad
  · refine Step.seqCons (Step.ifFalse (localVar "acc_precompile_failed" 0 rfl) rfl) ?_
    exact Sequence.cons (fail_call _ _ hf' _ _)
  · refine Step.seqStop (Step.ifTrue (localVar "acc_precompile_failed" 1 rfl)
      (show (1 : U256) ≠ 0 by decide)
      (Sequence.scope (W := W) ?_ (by simp [W,YulSemantics.restore]))) (by decide)
    exact Sequence.cons (fail_call ([]::[]::f) _ hf' _ _)

variable {G G₂ Gₜ : Type}
  [Group G] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G G₂ Gₜ]
variable {codec : G1Codec G} {c₂ : G2Enc G₂} {product : PairingProduct} {g : ExternalGas}
  {fs : FunEnv (Dialect (callsOf product) g)} {U : VEnv (Dialect (callsOf product) g)}
  {iw : Array Word256}


theorem call_validator (hc : G1CodecLaws codec) (he : Eip2537.Holds (P := P) codec c₂ product)
    (hl : Layout l offset) (hf : HasHelpers fs l offset) (hi : Raw l offset s iw)
    (hr : U.get "r" = some (word r)) (hon : U.get "success" = some 1) :
    ∃ t, ExecStmts (Dialect (callsOf product) g) fs U s (guardCode.take 2)
      (flagged U (rightResult codec iw offset)) t .normal ∧
      Validation (G₂ := G₂) (Gₜ := Gₜ) l offset codec iw s t := by
  obtain ⟨t,hb,ht⟩ := run_validator hc he hl hf hi
  have ha : EvalArgs (Dialect (callsOf product) g) fs (after U) s [yvar "success",yvar "r"]
      (.vals [1,word r] s) := Step.argsCons (Step.argsCons Step.argsNil
        (localVar "r" (word r) (after_r hr))) (localVar "success" 1 (after_success hon))
  have hx := Step.callOk ha hf.validate rfl hb (Or.inl rfl)
  rw [validated_results (c := callsOf product) (gas := g) l offset (rightResult codec iw offset)] at hx
  refine ⟨t,?_,ht⟩
  refine Val.bind (literal 0) ?_
  exact Sequence.cons (Step.assignVal hx rfl)

#assert_axioms after_r [propext, Classical.choice, Quot.sound] native []
#assert_axioms after_success [propext, Classical.choice, Quot.sound] native []
#assert_axioms flagged_initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms result_true [propext, Classical.choice, Quot.sound] native []
#assert_axioms accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms failed [propext, Classical.choice, Quot.sound] native []
#assert_axioms call_validator [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

