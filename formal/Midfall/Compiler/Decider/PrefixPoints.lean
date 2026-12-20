import Midfall.Compiler.Decider.PrefixMemory

/-! Execute the actual point preflight in the prefix. A failed preflight
reverts before the key load. On success only its scratch interval and
the returndata buffer may change. A failed key guard cannot be bypassed
by a short or invalid input. -/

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

variable (f : FunEnv (Dialect (callsOf product) gas))

def beforeKey (R : Render r G₁ G₂ Gₜ) (helpers : Body) : Body :=
  memoryGuard R ++ helpers ++ pfxTail ++ PointCheck.body R.pv

theorem before_key (hd : definitions helpers = true) (h : KeyFacts R extra)
    (hp : PointCheck.check R.pv = true) (hs : cd.size < 2^256)
    (hcd : s.env.calldata = cd.data.toList)
    (hm : (loadWord s.memory 64).toNat ≤ R.pv.memory.transcriptMptr)
    (addr : U256) (qe : Option U256) :
    (Stopped f (locals addr qe) s (preload R helpers) ∧ ¬ PointCheck.Good R.pv cd) ∨
    ∃ t, ExecStmts (Dialect (callsOf product) gas) f (locals addr qe) s
      (beforeKey R helpers) (live addr qe) t .normal ∧
      PointCheck.Frame (PointCheck.scratch R.pv) (touchMemory s 64 32) t ∧
      PointCheck.Good R.pv cd := by
  have hb := reach_points f hd h hm addr qe
  have hcd' : (touchMemory s 64 32).env.calldata = cd.data.toList := hcd
  cases PointCheck.run f (live addr qe) hp hcd' hs with
  | pass good he fr =>
    exact .inr ⟨_,Sequence.append hb he,fr,good⟩
  | fail bad he _ =>
    have ht := Sequence.stop (Sequence.append hb he) (by decide) (keyBlock R)
    exact .inl ⟨⟨_,_,_,ht,rfl⟩,bad⟩

theorem unauthorized_key (hd : definitions helpers = true) (hf : HasFail f)
    (h : KeyFacts R extra) (hp : PointCheck.check R.pv = true)
    (hs : cd.size < 2^256) (hcd : s.env.calldata = cd.data.toList)
    (hm : (loadWord s.memory 64).toNat ≤ R.pv.memory.transcriptMptr)
    (ha : matchesKey R.pv addr s = false) (qe : Option U256) :
    Stopped f (locals addr qe) s (preload R helpers) := by
  rcases before_key f hd h hp hs hcd hm addr qe with ⟨stop,_⟩ | ⟨t,he,fr,_⟩
  · exact stop
  have ha' : matchesKey R.pv addr t = false := by
    rw [matchesKey,fr.env]
    exact ha
  have ht := Accumulator.key_unauthorized f t h (live_vk addr qe) hf ha'
  exact ⟨_,_,_,Sequence.append he ht,rfl⟩

theorem key_or_memory (hd : definitions helpers = true) (hf : HasFail f)
    (h : KeyFacts R extra) (hp : PointCheck.check R.pv = true)
    (hs : cd.size < 2^256) (hcd : s.env.calldata = cd.data.toList)
    (ha : matchesKey R.pv addr s = false ∨
      R.pv.memory.transcriptMptr < (loadWord s.memory 64).toNat) (qe : Option U256) :
    Stopped f (locals addr qe) s (preload R helpers) := by
  by_cases hm : (loadWord s.memory 64).toNat ≤ R.pv.memory.transcriptMptr
  · exact unauthorized_key f hd hf h hp hs hcd hm (ha.resolve_right hm.not_gt) qe
  · exact ⟨_,_,_,high_mem f h (Nat.lt_of_not_le hm) addr qe helpers,rfl⟩

#assert_axioms before_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms unauthorized_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_or_memory [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider

