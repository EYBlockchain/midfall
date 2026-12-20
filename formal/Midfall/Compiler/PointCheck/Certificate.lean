import Midfall.Compiler.PointCheck.Loop

/-!
The entire emitted preflight runs normally exactly when each raw G1 slot
is a full EIP-2537 encoding accepted by the subgroup check. If calldata
ends early or any point fails, execution halts with an empty revert.
The honest precompile model is used on both branches.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.PointCheck

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.Yul (PairingProduct bytesAppend g1Of? g1PointMsmValid g1MsmPairs? g1MsmValidInput
  g1MsmOutput g1MsmRelation)
open Midfall.LoweringV2 (callsOf)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)

variable {product : PairingProduct} {gas : ExternalGas}
  (funs : FunEnv (Dialect (callsOf product) gas))
  (V : VEnv (Dialect (callsOf product) gas))
  {s t : EvmState} {dst p : Nat} {cd : Bytes}
  {pv : PlanView}

theorem size_eval (hc : s.env.calldata = cd.data.toList) :
    EvalExpr (Dialect (callsOf product) gas) funs V s (.builtin .calldatasize [])
      (.vals [word cd.size] s) := by
  have len : s.env.calldata.length = cd.size := by
    rw [hc, Array.length_toList, ByteArray.size_data]
  rw [←len]
  exact Step.builtinOk Step.argsNil rfl

def rest (pv : PlanView) : Block :=
  [loop (scratch pv) (start pv) (stop pv)] ++
    (point (scratch pv) (num (fPos pv)) ++ point (scratch pv) (num (piPos pv)))

theorem run_rest (hd : scratch pv+160 ≤ 2^256)
    (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256) (hl : limit pv ≤ cd.size) :
    Checks funs V s (scratch pv) (rest pv) (Good pv cd) := by
  have hpi : piPos pv + 128 ≤ cd.size := hl
  have hf : fPos pv + 128 ≤ cd.size := by unfold piPos at hpi; omega
  have hs : stop pv ≤ cd.size := by unfold fPos at hf; omega
  rw [good_iff, rest]
  refine Checks.append (run_loop funs V hd hc hn hs rfl) ?_
  intro t frame
  refine Checks.append (run_point (number_eval funs V t (fPos pv)) hd
    (by rw [frame.env,hc]) hf hn) ?_
  intro u frame'
  exact run_point (number_eval funs V u (piPos pv)) hd (by rw [frame'.env,frame.env,hc]) hpi hn

theorem run_inner (ok : check pv = true)
    (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256) :
    Checks funs V s (scratch pv) (inner pv) (Good pv cd) := by
  obtain ⟨_,_,_,_,_,_,hb,_,hd,_⟩ := (check_iff pv).mp ok
  have len := lt_eval (size_eval funs V hc) hn hb
  change Checks funs V s (scratch pv) (longEnough (limit pv) :: rest pv) (Good pv cd)
  by_cases short : cd.size < limit pv
  · rw [decide_eq_true short] at len
    refine .fail (t := s) (fun h => short.not_ge h.enough) ?_ (Frame.refl _ _)
    exact Step.seqStop (Step.ifTrue len (by change (1 : U256) ≠ 0; decide)
      (reject_run funs V s)) (by decide)
  · rw [decide_eq_false short] at len
    cases run_rest funs V hd hc hn (Nat.le_of_not_lt short) with
    | pass good run frame =>
      exact .pass good (Step.seqCons (Step.ifFalse len rfl) run) frame
    | fail bad run frame =>
      exact .fail bad (Step.seqCons (Step.ifFalse len rfl) run) frame

theorem run (ok : check pv = true)
    (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256) :
    Checks funs V s (scratch pv) (body pv) (Good pv cd) := by
  let f := YulSemantics.hoist (Dialect (callsOf product) gas) (inner pv) :: funs
  cases Checks.scope (run_inner f V ok hc hn) with
  | pass good he frame => exact .pass good (Sequence.cons he) frame
  | fail bad he frame => exact .fail bad (Sequence.cons he) frame

theorem pass (ok : check pv = true)
    (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256) (good : Good pv cd) :
    ∃ t, ExecStmts (Dialect (callsOf product) gas) funs V s (body pv) V t .normal ∧
      Frame (scratch pv) s t := by
  cases run funs V ok hc hn with
  | pass _ he frame => exact ⟨_,he,frame⟩
  | fail bad _ _ => exact (bad good).elim

theorem fail (ok : check pv = true)
    (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256) (bad : ¬Good pv cd) :
    ∃ t, ExecStmts (Dialect (callsOf product) gas) funs V s (body pv) V (reverted t) .halt ∧
      Frame (scratch pv) s t := by
  cases run funs V ok hc hn with
  | pass good _ _ => exact (bad good).elim
  | fail _ he frame => exact ⟨_,he,frame⟩

theorem normal_iff (ok : check pv = true) (hc : s.env.calldata = cd.data.toList)
    (hn : cd.size < 2^256) (hg : gas.Functional) :
    (∃ W t, ExecStmts (Dialect (callsOf product) gas) funs V s (body pv) W t .normal) ↔
      Good pv cd := by
  constructor
  · rintro ⟨_,_,he⟩
    cases run funs V ok hc hn with
    | pass good _ _ => exact good
    | fail _ stopped _ =>
      have absurd := (ExecStmts.det (dialect_deterministic (calls_functional _) hg)
        he stopped).2.2
      contradiction
  · intro good
    obtain ⟨_,he,_⟩ := pass funs V ok hc hn good
    exact ⟨V,_,he⟩

theorem unique (ok : check pv = true) (hc : s.env.calldata = cd.data.toList)
    (hn : cd.size < 2^256) (hg : gas.Functional)
    {W : VEnv (Dialect (callsOf product) gas)} {o : YulSemantics.Outcome}
    (he : ExecStmts (Dialect (callsOf product) gas) funs V s (body pv) W t o) :
    W = V ∧ ((Good pv cd ∧ o = .normal ∧ Frame (scratch pv) s t) ∨
      (¬Good pv cd ∧ o = .halt ∧ ∃ u, t = reverted u ∧ Frame (scratch pv) s u)) := by
  have det := dialect_deterministic (calls_functional product) hg
  cases run funs V ok hc hn with
  | pass good ran frame =>
    obtain ⟨rfl,rfl,rfl⟩ := ExecStmts.det det he ran
    exact ⟨rfl, Or.inl ⟨good,rfl,frame⟩⟩
  | fail bad ran frame =>
    obtain ⟨rfl,rfl,rfl⟩ := ExecStmts.det det he ran
    exact ⟨rfl, Or.inr ⟨bad,rfl,_,rfl,frame⟩⟩

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {codec : G1Codec G₁} {c₂ : G2Enc G₂}

theorem canonical (holds : Eip2537.Holds (P := P) codec c₂ product) :
    Good pv cd ↔ ∀ p ∈ offsets pv, ∃ b Q, bytesTake cd p 128 = some b ∧
      codec.ofEip? b = some Q ∧ codec.toEip Q = b := by
  constructor
  · intro h p hp
    exact h.decode holds hp
  · intro h p hp
    obtain ⟨b,Q,hb,hq,he⟩ := h p hp
    exact ⟨b,hb,(valid_iff_decode holds (bytesTake_size hb)).mpr ⟨Q,hq,he⟩⟩

theorem bad_decode (holds : Eip2537.Holds (P := P) codec c₂ product)
    (roundtrip : codec.eipRoundtrip) (bad : ¬Good pv cd) :
    decodeCalldata (p := r) pv.proofLayout pv.numInstances codec cd = none := by
  cases h : decodeCalldata (p := r) pv.proofLayout pv.numInstances codec cd with
  | none => rfl
  | some ms =>
    obtain ⟨ms,inst⟩ := ms
    exact (bad (decoded holds roundtrip h)).elim

#assert_axioms run [propext, Classical.choice, Quot.sound] native []
#assert_axioms pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms fail [propext, Classical.choice, Quot.sound] native []
#assert_axioms normal_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms canonical [propext, Classical.choice, Quot.sound] native []
#assert_axioms bad_decode [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck
