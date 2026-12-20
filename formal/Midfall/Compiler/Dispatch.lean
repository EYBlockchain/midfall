import Midfall.Compiler.GuardedSource

/-! Source call semantics of the recognized verifyProof signature.
The heads are offsets from byte four. The decoder checks accessibility
of the length words, then of the two calldata views. Aliases, gaps,
unusual offsets and trailing bytes can reach the stricter Yul guards.
Selectors of the two public getters are fixed by the recognized ABI. -/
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
open Direct.Structured (Bindings Output guardBody guardText guardValid bindings)

open Midfall.Lowering.Stage
open Midfall.Yul.Bridge (Obs)

def buildSelector : Bytes := bytesFromNats [0x0a,0xc0,0x64,0xf6]
def authorizedSelector : Bytes := bytesFromNats [0x42,0xb7,0x25,0x97]

def span (cd : Bytes) (slot stride : Nat) : Prop :=
  let offset := (cdWord cd slot).toNat
  let p := 4 + offset
  let count := (cdWord cd p).toNat
  offset < 2^64 ∧ p + 32 ≤ cd.size ∧ count < 2^64 ∧ p + 32 + stride * count ≤ cd.size

instance (cd : Bytes) (slot stride : Nat) : Decidable (span cd slot stride) := by
  unfold span; dsimp only; infer_instance

def Bounds (cd : Bytes) : Prop := 68 ≤ cd.size ∧ span cd 4 1 ∧ span cd 36 32

instance (cd : Bytes) : Decidable (Bounds cd) := by unfold Bounds; infer_instance

inductive Branch where
  | verify
  | buildId
  | authorized
  | reject
  deriving DecidableEq

def dispatch (value : U256) (cd : Bytes) : Branch :=
  let sel := bytesTake cd 0 4
  if value ≠ 0 then .reject
  else if sel = some fnSigVerifyProof then
    if Bounds cd then .verify else .reject
  else if sel = some buildSelector then .buildId
  else if sel = some authorizedSelector then .authorized
  else .reject

theorem dispatch_method {cd : Bytes} (h : Runtime.Method cd) :
    dispatch 0 cd = if Bounds cd then .verify else .reject := by
  simp [dispatch, h.1]

theorem dispatch_iff (value : U256) (cd : Bytes) :
    dispatch value cd = .verify ↔
      value = 0 ∧ bytesTake cd 0 4 = some fnSigVerifyProof ∧ Bounds cd := by
  unfold dispatch
  dsimp only
  split
  · rename_i h
    exact iff_of_false (by decide) (fun hx => h hx.1)
  · rename_i h
    have hv := not_not.mp h
    split
    · rename_i hs
      split
      · exact iff_of_true rfl ⟨hv, hs, by assumption⟩
      · rename_i hn
        exact iff_of_false (by decide) (fun hx => hn hx.2.2)
    · rename_i hn
      apply iff_of_false _ (fun hx => hn hx.2.1)
      split
      · decide
      · split <;> decide

theorem bounds_of_envelope {l : ProofCalldataLayout} {n : Nat} {cd : Bytes}
    (he : envelopeOk l n cd = true) (hb : cd.size < 2^36) : Bounds cd := by
  simp only [envelopeOk, abiHeadOk, Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨⟨⟨_, h₀⟩, h₁⟩, h₂, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := he
  have h0 : l.proofCptr = 100 := eq_of_beq h₀
  have h1 := eq_of_beq h₁
  have h2 : (cdWord cd 4).toNat = 64 := eq_of_beq h₂
  have h3 : (cdWord cd 36).toNat = l.proofEnd - 4 := eq_of_beq h₃
  have h4 : (cdWord cd 68).toNat = l.proofLen := eq_of_beq h₄
  have h5 := eq_of_beq h₅
  have h6 := eq_of_beq h₆
  unfold Bounds span
  dsimp only
  rw [h2, h3, show 4 + (l.proofEnd - 4) = l.proofEnd by omega, h5,
    show 4+64 = 68 by decide, h4]
  omega

/-- An immutable binding and the world in which the source is invoked. -/
structure Context where
  world : YulSemantics.EVM.ExecEnv
  authorized : U256

def fresh (W : YulSemantics.EVM.ExecEnv) (cd : Bytes) : EvmState :=
  { EvmState.init with
    env := { W with calldata := cd.data.toList, keccakOf := Bridge.hashOfBytes keccak256 }
    memory := storeWord (fun _ => 0) 64 128
    activeWords := 3 }

theorem fresh_fmp (C : Context) (cd : Bytes) :
    loadWord (fresh C.world cd).memory 64 = 128 :=
  Midfall.Yul.Word.loadWord_storeWord_same _ _ _

theorem fresh_clear (C : Context) (cd : Bytes) : Midfall.LoweringV2.ZeroAbove (fresh C.world cd).memory := by
  intro a ha
  change storeWord (fun _ => 0) 64 128 a = 0
  exact ite_eq_right (by omega)

def invalid (s : EvmState) : Obs := ⟨{s with halted := some (.revert, [])}, .halt⟩

def returns (s : EvmState) (w : U256) : Obs :=
  ⟨{s with halted := some (.ret, (wordToBytesBE w).data.toList)}, .halt⟩

def Yes (s : EvmState) (o : Obs) : Prop :=
  o.outcome = .halt ∧ o.state.halted = some (.ret, (natToBytesBE 1 32).data.toList) ∧
    o.worldUnchanged s

def No (s : EvmState) (o : Obs) : Prop :=
  o.outcome = .halt ∧ o.isRevertOrHalt ∧ o.worldUnchanged s

theorem invalid_no : No s (invalid s) :=
  ⟨rfl, ⟨.revert, [], rfl, rfl⟩, by simp [Obs.worldUnchanged, Bridge.WorldEq, invalid]⟩

theorem rolled_no (n : Nat) : No s (rolledBack s n) := by
  refine ⟨rfl, ⟨.revert, _, rfl, rfl⟩, ?_⟩
  simp [Obs.worldUnchanged, Bridge.WorldEq, rollback]

theorem no_not_yes {o : Obs} (h : No s o) : ¬ Yes s o := by
  rintro ⟨_, he, _⟩
  obtain ⟨k, d, hk, hc⟩ := h.2.1
  rw [he] at hk
  cases hk
  contradiction

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {b : Bundle}

def Context.Matches (C : Context) (o : CertOut) : Prop :=
  C.world.extCodeOf C.authorized = o.out.plan.vk.runtimeBytes.data.toList

theorem call_of_context (h : Protected gi m b) {C : Context} (hC : C.Matches b.base.output)
    {cd : Bytes} (hm : Runtime.Method cd) :
    Call (renderOf gi b.base.output) C.authorized cd (fresh C.world cd) := by
  refine ⟨hm, rfl, ⟨hC, rfl⟩, ?_⟩
  rw [fresh_fmp C cd]
  exact h.source.constants.2.2.2.2.2.2.1

#assert_axioms dispatch_method [propext, Classical.choice, Quot.sound] native []
#assert_axioms dispatch_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms bounds_of_envelope [propext, Classical.choice, Quot.sound] native []
#assert_axioms call_of_context [propext, Classical.choice, Quot.sound] native []
#assert_axioms fresh_clear [propext, Classical.choice, Quot.sound] native []
#assert_axioms no_not_yes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
