import Midfall.Compiler.Decider.PrefixPoints

/-! Classify both Solidity assembly prefixes for every dispatched
call. A reverted ABI, point or size check rules out native acceptance.
The normal path exposes all inputs needed for the optional accumulator
validation and transcript parser. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV2
open Midfall.LoweringV3 (pfxTail)
open Midfall.LoweringW (LeanAcceptsAcc)
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul (PairingProduct)
open YulSemantics (Step EvalExpr FunEnv VEnv ExecStmt ExecStmts Stmt Outcome)
open YulSemantics.EVM
open Direct (word)
open Solidity (Deployed copied HasFail reject matchesSize Eligible)
open Accumulator (KeyFacts keyBlock matchesKey)
open Source (Table Body)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {R : Render r G₁ G₂ Gₜ} {extra : Table}
  {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {helpers : Body} {s t : EvmState} {addr : U256} {qe : Option U256} {cd : Bytes}

variable {c₂ : G2Enc G₂}
  (fa f : FunEnv (Dialect (callsOf product) gas))

theorem preload_run (hd : definitions helpers = true) (hf : HasFail f)
    (h : KeyFacts R extra) (hp : PointCheck.check R.pv = true)
    (hc : G1CodecLaws R.E.g1) (he : Eip2537.Holds (P := P) R.E.g1 c₂ product)
    (hm : Runtime.Method cd) (hcd : s.env.calldata = cd.data.toList)
    (hdp : Deployed R.pv addr s)
    (hl : (loadWord s.memory 64).toNat ≤ R.pv.memory.transcriptMptr)
    (ha : pfxAbiWord s.env.calldata R.pv.proofLayout.proofEnd = 0) (qe : Option U256) :
    (Stopped f (locals addr qe) s (preload R helpers) ∧ ¬ LeanAcceptsAcc R keccak256 cd) ∨
    ∃ t, ExecStmts (Dialect (callsOf product) gas) f (locals addr qe) s
      (preload R helpers) (live addr qe) t .normal ∧ Loaded R cd s t := by
  have hb : cd.size < 2^256 := lt_trans hm.2 (by decide)
  rcases before_key f hd h hp hb hcd hl addr qe with ⟨hs,hbad⟩ | ⟨t,hr,fr,hg⟩
  · exact .inl ⟨hs,fun ok => hbad (acc_eligible hc he ok).2⟩
  have ht : t.env.calldata = cd.data.toList := by rw [fr.env]; exact hcd
  have hdep : Deployed R.pv addr t := fr.deployed hdp
  have link := Accumulator.shape_iff h cd hm.1 hb
  rw [hcd] at ha
  cases hs : matchesSize R.pv t.env.calldata with
  | false =>
    have hstop := Accumulator.key_revert f t h (live_vk addr qe) (live_success addr qe)
      hdep hf hs
    refine .inl ⟨⟨_,_,_,Sequence.append hr hstop,rfl⟩,fun ok => ?_⟩
    have htrue := (link.mpr (acc_eligible hc he ok).1).2
    rw [ht,htrue] at hs
    contradiction
  | true =>
    have hpass := Accumulator.key_open f t h (live_vk addr qe) (live_success addr qe) hdep hs
    rw [ht] at hs
    exact .inr ⟨_,Sequence.append hr hpass,loaded h hcd ⟨link.mp ⟨ha,hs⟩,hg⟩ fr⟩

theorem «prefix» (hd : definitions helpers = true) (hf : HasFail f)
    (h : KeyFacts R extra) (hp : PointCheck.check R.pv = true)
    (hc : G1CodecLaws R.E.g1) (he : Eip2537.Holds (P := P) R.E.g1 c₂ product)
    (hm : Runtime.Method cd) (hcd : s.env.calldata = cd.data.toList)
    (hdp : Deployed R.pv addr s)
    (hl : (loadWord s.memory 64).toNat ≤ R.pv.memory.transcriptMptr) (qe : Option U256) :
    (Stopped fa [] s (abi R) ∧ ¬ LeanAcceptsAcc R keccak256 cd) ∨
    ExecStmts (Dialect (callsOf product) gas) fa [] s (abi R) [] s .normal ∧
    ((Stopped f (locals addr qe) s (preload R helpers) ∧ ¬ LeanAcceptsAcc R keccak256 cd) ∨
      ∃ t, ExecStmts (Dialect (callsOf product) gas) f (locals addr qe) s
        (preload R helpers) (live addr qe) t .normal ∧ Loaded R cd s t) := by
  by_cases ha : pfxAbiWord s.env.calldata R.pv.proofLayout.proofEnd = 0
  · exact .inr ⟨abi_open fa ha,preload_run f hd hf h hp hc he hm hcd hdp hl ha qe⟩
  refine .inl ⟨⟨_,_,_,abi_fail fa ha,rfl⟩,fun ok => ha ?_⟩
  rw [hcd]
  have henv := (acc_eligible hc he ok).1
  exact ((Accumulator.shape_iff h cd hm.1 (lt_trans hm.2 (by decide))).mpr henv).1

#assert_axioms preload_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms «prefix» [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider

