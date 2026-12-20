import Midfall.Compiler.Stamp
import Midfall.Compiler.PointCheck.Load

/-! Cut through the Solidity decoder, first assembly block, raw G1
preflight and VK copy. Rejection is a unique terminating observation on
every path. The preflight may change returndata. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)
open YulSemantics (Step EvalExpr ExecStmt ExecStmts VEnv FunEnv Outcome)
open Midfall.Yul
open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail pfxVkEnv preBlock_of_facts)
open Direct (num number_eval word heap)

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Bridge.Dialect c g)) (s : EvmState)
open Midfall.Lowering.Stage (envelopeOk Decoded)
open Midfall.LoweringV2.Blocks.VkLoading
open Midfall.LoweringV3.VkWindow Midfall.LoweringV3.VkClean
open Midfall.Yul.Bridge (Obs)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {b : Bundle} {product : PairingProduct} {cd : Bytes} {addr : U256} {C : Context}


def Rejects (s : EvmState) (runs : Obs → Prop) : Prop :=
  ∃ o, No s o ∧ ∀ obs, runs obs ↔ obs = o

/-- Totality, determinism and the two directions of equivalence. -/
def Exact (s : EvmState) (runs : Obs → Prop) (accept : Prop) : Prop :=
  ∃ o, (∀ obs, runs obs ↔ obs = o) ∧ (accept ∧ Yes s o ∨ ¬ accept ∧ No s o)

theorem Rejects.exact {runs : Obs → Prop} {A : Prop} (h : Rejects s runs) (ha : ¬ A) :
    Exact s runs A := by
  obtain ⟨o, no, run⟩ := h
  exact ⟨o, run, Or.inr ⟨ha, no⟩⟩

theorem Exact.halt {runs : Obs → Prop} {A : Prop} (h : Exact s runs A)
    {o : Obs} (ho : runs o) : o.outcome = .halt := by
  obtain ⟨u, run, h|h⟩ := h <;> rw [(run o).mp ho] <;> exact h.2.1

theorem Exact.iff {runs : Obs → Prop} {A : Prop} (h : Exact s runs A)
    {o : Obs} (ho : runs o) : Yes s o ↔ A := by
  obtain ⟨u, run, h|h⟩ := h
  · rw [(run o).mp ho]
    exact iff_of_true h.2 h.1
  · rw [(run o).mp ho]
    exact iff_of_false (no_not_yes _ h.2) h.1

theorem Exact.congr {r₁ r₂ : Obs → Prop} {A B : Prop} (h : Exact s r₁ A)
    (hr : ∀ o, r₂ o ↔ r₁ o) (hA : B ↔ A) : Exact s r₂ B := by
  obtain ⟨o, run, result⟩ := h
  exact ⟨o, fun a => (hr a).trans (run a), by rw [hA]; exact result⟩

theorem Exact.finish {r₁ r₂ : Obs → Prop} {A : Prop} (h : Exact s r₁ A)
    (hr : ∀ o, r₂ o ↔ ∃ u, r₁ u ∧ o = Solidity.finish u) : Exact s r₂ A := by
  apply Exact.congr s h _ Iff.rfl
  intro o
  rw [hr]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [finish_halt (h.halt _ hu)]
    exact hu
  · intro ho
    exact ⟨o, ho, (finish_halt (h.halt _ ho)).symm⟩

theorem At.reject {f : FunEnv (Bridge.Dialect c g)} {s₀ t : EvmState}
    {V W : VEnv (Bridge.Dialect c g)} {p : Body} {bytes : List UInt8}
    (hc : c.Functional) (hg : g.Functional)
    (he : ExecStmts (Bridge.Dialect c g) f V s p W t .halt)
    (ht : t.halted = some (.revert, bytes)) (q : Body) :
    Rejects s₀ (At f s₀ V s (p ++ q)) :=
  ⟨_, revert_no _ _ ht, fun _ => At.done _ hc hg he⟩

variable {R : Render r G₁ G₂ Gₜ}

def Eligible (R : Render r G₁ G₂ Gₜ) (cd : Bytes) : Prop :=
  envelopeOk R.plan.proofLayout R.cfg.numInstances cd = true ∧ PointCheck.Good R.pv cd

omit [DecidableEq G₂] in
theorem decoded_eligible {ms : List (Msg FrR G₁)} {iw : Array Word256} {inst : Array FrR}
    {c₂ : G2Enc G₂} (holds : Eip2537.Holds (P := P) R.E.g1 c₂ product)
    (roundtrip : R.E.g1.eipRoundtrip) (h : Decoded R cd ms iw inst) :
    Eligible R cd := by
  have hd := h.1
  constructor
  · by_contra hf
    rw [Stage.decodeCalldata_eq_raw, Stage.rawDecode, ite_eq_right hf] at hd
    cases hd
  · have facts := decodeCalldata_facts _ _ _ _ _ _ hd
    exact PointCheck.decoded_slots holds roundtrip facts.2.2.2.2.2.2.2.2.1

omit [DecidableEq G₂] in
theorem accepted_eligible {c₂ : G2Enc G₂}
    (holds : Eip2537.Holds (P := P) R.E.g1 c₂ product) (roundtrip : R.E.g1.eipRoundtrip)
    (h : LeanAccepts R keccak256 cd) : Eligible R cd := by
  obtain ⟨ms, iw, inst, hd, hi, _⟩ := h
  exact decoded_eligible holds roundtrip (ms := ms) (iw := iw) (inst := inst) ⟨hd, hi⟩

#assert_axioms Exact.finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exact.iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms At.reject [propext, Classical.choice, Quot.sound] native []
#assert_axioms accepted_eligible [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
