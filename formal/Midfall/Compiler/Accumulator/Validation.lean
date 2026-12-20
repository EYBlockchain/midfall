import Midfall.Compiler.Accumulator.Right

/-! Compose the actual six-function decoder and derive the native
status, the two collapsed G1 outputs and the complete memory frame.
The status is derived separately from both successful stores. -/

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

variable {l : Vm.Plan} {offset : Nat} {iw : Array Word256}

structure Frame (l : Vm.Plan) (s t : EvmState) : Prop extends Opening.Frame s t where
  outside : ∀ i, (i < lhs l ∨ lhs l+128 ≤ i) → (i < rhs l ∨ rhs l+128 ≤ i) →
    (i < scratch l ∨ scratch l+160 ≤ i) → t.memory i = s.memory i

theorem Frame.bytes {n p : Nat} (h : Frame l s t)
    (h₁ : p+n ≤ lhs l ∨ lhs l+128 ≤ p) (h₂ : p+n ≤ rhs l ∨ rhs l+128 ≤ p)
    (hs : p+n ≤ scratch l ∨ scratch l+160 ≤ p) : bytesAt t p n = bytesAt s p n := by
  unfold bytesAt readBytes
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact h.outside (p+i) (by omega) (by omega) (by omega)

theorem Frame.key (h : Frame l s t) (hl : Layout l offset) :
    bytesAt t (pn l.memory.vkMptr) l.vk.len = bytesAt s (pn l.memory.vkMptr) l.vk.len := by
  unfold Layout at hl
  apply h.bytes <;> omega

theorem Frame.digest (h : Frame l s t) (hl : Layout l offset) (hlen : 32 ≤ l.vk.len) :
    loadWord t.memory (pn l.memory.vkMptr) = loadWord s.memory (pn l.memory.vkMptr) := by
  unfold Layout at hl
  apply Midfall.Yul.Word.loadWord_congr
  intro i hi
  apply h.outside <;> omega

structure Validation (l : Vm.Plan) (offset : Nat) (codec : G1Codec G)
    (iw : Array Word256) (s t : EvmState) : Prop where
  frame : Frame l s t
  status : (rightResult codec iw offset).ok =
    (decoder (G₂ := G₂) (Gₜ := Gₜ) offset codec iw).isSome
  points : ∀ a : KzgAcc FrR G G₂ Gₜ, decoder offset codec iw = some a → Stored l codec a t

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
  [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₂)] [Module (ZMod r) (Additive Gₜ)] in
theorem status (codec : G1Codec G) (h : iw.size = offset+12) :
    (rightResult codec iw offset).ok =
      (decoder (G₂ := G₂) (Gₜ := Gₜ) offset codec iw).isSome := by
  rw [rightResult,result_ok,leftResult,result_ok,decode_eq codec h]
  change (true && (carried codec (leftPoint iw offset) (leftScalar iw offset)).isSome &&
    (carried codec (rightPoint iw offset) (rightScalar iw offset)).isSome) =
    (combine (G₂ := G₂) (Gₜ := Gₜ) codec (leftPoint iw offset) (rightPoint iw offset)
      (leftScalar iw offset) (rightScalar iw offset)).isSome
  unfold combine
  cases carried codec (leftPoint iw offset) (leftScalar iw offset) <;>
    cases carried codec (rightPoint iw offset) (rightScalar iw offset) <;> rfl

omit [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₂)] [Module (ZMod r) (Additive Gₜ)] in
theorem validation_of_sides (hl : Layout l offset) (h : iw.size = offset+12)
    (h₁ : Side codec initial (leftPoint iw offset) (leftScalar iw offset)
      (lhs l) (scratch l) s u)
    (h₂ : Side codec (leftResult codec iw offset) (rightPoint iw offset) (rightScalar iw offset)
      (rhs l) (scratch l) u t) :
    Validation (G₂ := G₂) (Gₜ := Gₜ) l offset codec iw s t := by
  refine ⟨⟨h₁.toFrame.trans h₂.toFrame,fun i hleft hright hs =>
    (h₂.outside i hright hs).trans (h₁.outside i hleft hs)⟩,status codec h,?_⟩
  intro a ha
  rw [decode_eq codec h] at ha
  change combine codec (leftPoint iw offset) (rightPoint iw offset)
    (leftScalar iw offset) (rightScalar iw offset) = some a at ha
  obtain ⟨L,hL,hr⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨R,hR,he⟩ := Option.bind_eq_some_iff.mp hr
  cases he
  have hon : (leftResult codec iw offset).ok = true := by
    rw [leftResult,result_ok,hL]
    rfl
  constructor
  · rw [collapse_pair]
    unfold Layout at hl
    exact (h₂.keep (by omega) (by omega)).trans (h₁.output rfl L hL)
  · rw [collapse_pair]
    exact h₂.output hon R hR

set_option maxHeartbeats 700000 in
theorem run_validator (hc : G1CodecLaws codec) (he : Eip2537.Holds (P := P) codec c₂ product)
    (hl : Layout l offset) (hf : HasHelpers f l offset) (hr : Raw l offset s iw) :
    ∃ t, ExecStmt (Dialect (callsOf product) gas) f (tailVars ⟨false,false⟩) s
      (.block (validation (scratch l) offset (sites l)))
      (tailVars (rightResult codec iw offset)) t .normal ∧
      Validation (G₂ := G₂) (Gₜ := Gₜ) l offset codec iw s t := by
  obtain ⟨u,hrunL,hL⟩ := run_left hc he hl hf hr
  obtain ⟨t,hrunR,hR⟩ := run_right hc he hl hf (hr.frame hL.toFrame)
  refine ⟨t,?_,validation_of_sides hl hr.size hL hR⟩
  refine Sequence.scope (W := closedVars l offset (leftPoint iw offset) (rightPoint iw offset)
    (rightResult codec iw offset)) ?_ rfl
  have hp := lead_run ([]::f) s l offset
  exact Sequence.append (Sequence.append hp hrunL) hrunR

#assert_axioms Frame.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Frame.digest [propext, Classical.choice, Quot.sound] native []
#assert_axioms status [propext, Classical.choice, Quot.sound] native []
#assert_axioms validation_of_sides [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_validator [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

