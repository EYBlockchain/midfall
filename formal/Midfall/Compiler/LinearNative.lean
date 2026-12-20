import Midfall.Compiler.Slices
import Midfall.Compiler.Linear
import Midfall.LoweringV3.Rows

/-! Relate a source slice to the native algebra trace. The caller
supplies the live-in local and memory value. Generator evidence supplies
domain consistency, constants, scope separation and physical bounds. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)
open YulSemantics (ExecStmts FunEnv VEnv)
open Midfall.Yul.Bridge (Dialect)
open Direct (heap word)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {mode : Mode}

def FromRead (gi : GenInput r G₁ G₂ Gₜ) (alg : Halo2.Verifier.AlgebraRead FrR G₁) : Prop :=
  ∃ perms lookups trash nb n instances t t',
    (Halo2.Verifier.readAlgebra (p := r) gi.E.g1 Features.solidity gi.vk perms lookups trash
      nb n instances).run t = .ok (alg, t')

variable [DecidableEq G₂]

theorem native_scalars (cert : Certified gi mode art)
    {alg : Halo2.Verifier.AlgebraRead FrR G₁} (h : FromRead gi alg) :
    alg.splittingFactor = alg.x ^ (2^(viewOf gi art).k - 1) ∧
    alg.xn = alg.x ^ (2^(viewOf gi art).k) := by
  obtain ⟨_, _, _, _, _, _, _, _, hread⟩ := h
  obtain ⟨hn, hf⟩ := LoweringV3.readAlgebra_run_xn hread
  obtain ⟨hdom, hk⟩ := cert.common.env.domainN
  rw [LoweringV3.LagrangeAlg.powVartime_eq_pow, VerifyingKey.n, hdom, hk] at hf
  refine ⟨hf, ?_⟩
  rw [hn, hf, ← pow_succ, Nat.sub_add_cancel (by exact Nat.pow_pos (by decide))]
  rfl

def linearPart (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) : Body :=
  closed a (emitQuotientLin (viewOf gi a))

def Delivered (a : Artifact) (s t : EvmState) (alg : Halo2.Verifier.AlgebraRead FrR G₁) : Prop :=
  let dst := Source.quotientSlot a.output
  heap t dst = frWord alg.splittingFactor ∧
  heap t (dst+32) = frWord (1 - alg.xn) ∧
  (∀ q, q+32 ≤ dst ∨ dst+64 ≤ q → heap t q = heap s q) ∧
  t = {s with memory := t.memory, activeWords := t.activeWords}

theorem linear_correct (cert : Certified gi mode art) (addr : U256)
    {alg : Halo2.Verifier.AlgebraRead FrR G₁} (h : FromRead gi alg)
    {c : ExternalCalls} {g : ExternalGas} (funs : FunEnv (Dialect c g))
    (V : VEnv (Dialect c g)) (s : EvmState)
    (hr : V.get "r" = some (word r)) (hx : heap s (Source.xSlot art.output) = frWord alg.x) :
    ∃ v t, Source.verifier art.files.1 = some v ∧
      v.body addr = closed art (pre gi art addr) ++ closed art (numerator art) ++
        linearPart gi art ++ closed art (remainder (viewOf gi art)) ∧
      ExecStmts (Dialect c g) funs V s (linearPart gi art) V t .normal ∧ Delivered art s t alg := by
  obtain ⟨v, hv⟩ := cert.source
  have ha := hv.pinned.2.2.2.2.2.2.2.2
  rw [hv.table] at ha
  obtain ⟨hs, hd, hn, _, hsb, hdb⟩ := ha
  have hk : (viewOf gi art).k < 2^256 := by
    rw [viewOf, ← cert.common.env.domainN.2]
    have := cert.common.shape.k
    omega
  have run := Linear.emitted funs s V _ (viewOf gi art).k _ _ hs hd hn
    cert.common.wire.fieldBound hr hk (by omega) (by omega) alg.x hx
  refine ⟨v, _, hv.parsed, slices hv addr, run, ?_⟩
  obtain ⟨ha, hb⟩ := native_scalars cert h
  unfold Delivered
  rw [ha, hb]
  have h := Linear.effects s (viewOf gi art).k (Source.xSlot art.output)
    (Source.quotientSlot art.output) alg.x
  exact ⟨h.1, h.2.1, h.2.2.1, rfl⟩

#assert_axioms native_scalars [propext, Classical.choice, Quot.sound] native []
#assert_axioms linear_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
