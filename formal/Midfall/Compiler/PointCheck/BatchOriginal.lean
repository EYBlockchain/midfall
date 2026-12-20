import Midfall.Compiler.PointCheck.BatchProgram
import Midfall.Compiler.PointCheck.BatchReturn

/-! The original IVC preflight has one loop followed by two singleton
checks. Its execution here is independent of the existence of a generated
verifier plan. Short calldata reverts before any precompile is called. -/

set_option autoImplicit false
namespace Midfall.CheckedGenerator.PointCheck.IVCBatch

open Midfall Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step FunEnv VEnv ExecStmts EvalExpr)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul (PairingProduct)
open Midfall.LoweringV2 (callsOf)
open Midfall.CheckedGenerator.Direct (num number_eval word)

variable {product : PairingProduct} {gas : ExternalGas}
  (funs : FunEnv (Dialect (callsOf product) gas))
  (V : VEnv (Dialect (callsOf product) gas))
  {s : EvmState} {cd : Bytes}

private theorem suffix (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256)
    (hl : 7876 ≤ cd.size) :
    Checks funs V s 13952 ([loop 13952 100 4196] ++
      (point 13952 (num 7460) ++ point 13952 (num 7748))) (All cd positions) := by
  have hd : 13952 + 160 ≤ 2^256 := by decide
  rw [positions,all_append,all_cons,all_cons,show All cd [] ↔ True by simp [All],and_true]
  refine Checks.append (run_loop (n := 32) funs V hd hc hn (by omega) rfl) ?_
  intro t ht
  refine Checks.append (run_point (number_eval funs V t 7460) hd
    (by rw [ht.env,hc]) (by omega) hn) ?_
  intro u hu
  exact run_point (number_eval funs V u 7748) hd (by rw [hu.env,ht.env,hc]) hl hn

private theorem original_inner (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256) :
    Checks funs V s 13952 original (All cd positions) := by
  have len := lt_eval (size_eval funs V hc) hn (y := 7876) (by decide)
  by_cases short : cd.size < 7876
  · rw [decide_eq_true short] at len
    refine .fail (t := s) ?_ ?_ (Frame.refl _ _)
    · intro h
      obtain ⟨_,hb,_⟩ := h 7748 (List.mem_append.mpr (Or.inr (by simp)))
      exact short.not_ge (bytesTake_bound hb)
    · exact Step.seqStop (Step.ifTrue len (by change (1 : U256) ≠ 0; decide)
        (reject_run funs V s)) (by decide)
  · rw [decide_eq_false short] at len
    cases suffix funs V hc hn (Nat.le_of_not_lt short) with
    | pass good run frame => exact .pass good (Step.seqCons (Step.ifFalse len rfl) run) frame
    | fail bad run frame => exact .fail bad (Step.seqCons (Step.ifFalse len rfl) run) frame

theorem run_original (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256) :
    Checks funs V s 13952 (code original) (All cd positions) := by
  let f := YulSemantics.hoist (Dialect (callsOf product) gas) original :: funs
  cases Checks.scope (original_inner f V hc hn) with
  | pass good he frame => exact .pass good (Sequence.cons he) frame
  | fail bad he frame => exact .fail bad (Sequence.cons he) frame

/-- The final singleton overwrites all earlier return data. Its scalar is zero. -/
private theorem last_success (hc : s.env.calldata = cd.data.toList) (hp : ValidAt cd 7748) :
    ∃ t, ExecStmts (Dialect (callsOf product) gas) funs V s (point 13952 (num 7748)) V t .normal ∧
      Frame 13952 s t ∧ t.returndata = (Yul.g1PointBytes (0,0)).data.toList := by
  obtain ⟨b,hb,hv⟩ := hp
  have hd : 13952 + 160 ≤ 2^256 := by decide
  let u := prepared s 13952 7748
  let out := Yul.g1PointBytes (0,0)
  have valid : Yul.g1MsmValidInput (BatchMSM.pair b) = true :=
    (singleton_valid b (Yul.bytesNatBE 0 32) (bytesTake_size hb) (bytesNatBE_size ..)).mpr hv
  have packed : bytesAt u (word 13952).toNat (160 : U256).toNat = BatchMSM.pair b :=
    prepared_input hc hb 13952
  have ok : Yul.g1MsmRelation.validInput (bytesAt u (word 13952).toNat (160 : U256).toNat) =
      true := by
    rw [packed, show Yul.g1MsmRelation.validInput = Yul.g1MsmValidInput by rfl]
    exact valid
  have output : Yul.g1MsmRelation.output (bytesAt u (word 13952).toNat (160 : U256).toNat) =
      some out := by
    rw [packed, show Yul.g1MsmRelation.output = Yul.g1MsmOutput by rfl]
    exact BatchMSM.pair_output (bytesTake_size hb) valid
  have callRun := eval_call funs V (Opening.staticcall (Opening.picks_msm product)
    (word Yul.g1MsmOnePairGasScheduled) (word 13952) 160 0 0 ok output)
  have testRun : EvalExpr (Dialect (callsOf product) gas) funs V u
      (.builtin .iszero [call 13952]) (.vals [0] (Opening.returned u 13952 160 0 0 out)) :=
    Step.builtinOk (Step.argsCons Step.argsNil callRun) rfl
  have cp := run_copy (number_eval funs V s 7748) hd (by decide)
  have st := run_zero (s := s) (funs := funs) (V := V) hd 7748
  exact ⟨_, Step.seqCons cp (Step.seqCons st (Sequence.cons (Step.ifFalse testRun rfl))),
    (prepared_frame s 7748 hd).trans (static_frame u (Opening.response u out) hd), rfl⟩

theorem original_success (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256)
    (hg : All cd positions) :
    ∃ t, ExecStmts (Dialect (callsOf product) gas) funs V s (code original) V t .normal ∧
      Frame 13952 s t ∧ t.returndata = (Yul.g1PointBytes (0,0)).data.toList := by
  let f := YulSemantics.hoist (Dialect (callsOf product) gas) original :: funs
  rw [positions,all_append,all_cons,all_cons] at hg
  obtain ⟨_,hb,_⟩ := hg.2.2.1
  have hl : 7876 ≤ cd.size := bytesTake_bound hb
  have len := lt_eval (size_eval f V hc) hn (y := 7876) (by decide)
  rw [decide_eq_false (Nat.not_lt.mpr hl)] at len
  have hd : 13952 + 160 ≤ 2^256 := by decide
  have pre : Checks f V s 13952 ([loop 13952 100 4196] ++ point 13952 (num 7460))
      (All cd (consecutive 32 100) ∧ ValidAt cd 7460) := by
    refine Checks.append (run_loop (n := 32) f V hd hc hn (by omega) rfl) ?_
    intro u hu
    exact run_point (number_eval f V u 7460) hd (by rw [hu.env,hc]) (by omega) hn
  cases pre with
  | fail bad _ _ => exact (bad ⟨hg.1,hg.2.1⟩).elim
  | @pass u _ run frame =>
    obtain ⟨t,run',frame',ret⟩ := last_success f V (s := u) (by rw [frame.env,hc]) hg.2.2.1
    have innerRun : ExecStmts (Dialect (callsOf product) gas) f V s original V t .normal :=
      Step.seqCons (Step.ifFalse len rfl) (Sequence.append run run')
    exact ⟨t,Sequence.cons (Sequence.scope innerRun (by simp [YulSemantics.restore])),
      frame.trans frame',ret⟩

#assert_axioms run_original [propext, Classical.choice, Quot.sound] native []
#assert_axioms original_success [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck.IVCBatch
