import Midfall.Compiler.Permissions.Spill
import Midfall.Compiler.Constructor.Validate

/-! Recover both guards from the actual parser and the validated memory layout. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM

open Midfall.LoweringV2
open Solidity (reject report top front mainBlock)
open Source (Verifier Body)
open YulSemantics (hoist)

variable {c : ExternalCalls} {g : ExternalGas} {s : EvmState} {floor : Nat}
  {V W : RealVars} {n : Nat} {v : Verifier} {rest : Body} {runtime : Bytes}

open Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified
open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail preBlock_of_facts)
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ}
  {src : Bytes}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem abi (n : Nat) (s : EvmState) : Safe c g (free s) [] s (Solidity.firstBlock n) := by
  have ok : analyze none (2^256) 32 [] (Solidity.firstBlock n) = true := by rfl
  intro W t o ev
  exact empty (c := c) (g := g) (floor := free s) ok
    (Nat.le_of_lt (BitVec.isLt (loadWord s.memory 64))) s ev

theorem boundary_eq (mem : VerifierMemoryLayout) (ok : mem.validate.isOk = true) :
    mem.transcriptMptr = boundary := by
  cases h : mem.validate with
  | error e => rw [h] at ok; contradiction
  | ok u =>
    unfold VerifierMemoryLayout.validate at h
    simp only [Bind.bind,Except.bind,pure] at h
    simp at h
    by_cases hs : mem.constructorSmokeScratchMptr = lowMemoryScratchStart
    · by_cases ht : mem.transcriptMptr = transcriptBufferStart
      · exact ht
      · rw [ite_eq_right ht,ite_eq_left hs] at h
        cases h
    · rw [ite_eq_right hs] at h
      cases h

theorem probe_guard (hc : Constructor.validate gi src = true)
    (hv : Source.verifier src = some v) :
    ∃ rest, v.smoke = spillGuard :: rest := by
  obtain ⟨l,_,_,he⟩ := Constructor.checked ((Constructor.validate_iff hv).mp hc)
  rw [he]
  exact ⟨_,rfl⟩

theorem main_guard (hf : PfxFacts R) (hl : layoutCheck R = true)
    (hi : Solidity.Starts v R.pv.proofLayout.proofEnd) (tail : Body)
    (he : v.body 0 = R.preBlock 0 ++ tail) :
    ∃ rest, mainBlock v = spillGuard :: rest := by
  have hb : R.pv.memory.transcriptMptr = boundary :=
    boundary_eq _ (Bool.and_eq_true_iff.mp hl).2
  rw [hi.fuse,hi.1,preBlock_of_facts hf] at he
  simp only [pfxHead,hb,Solidity.firstBlock,Source.bindVk,List.cons_append,List.nil_append,
    List.cons.injEq] at he
  exact ⟨_,he.2.2⟩

structure Guarded (v : Verifier) : Prop where
  first : ∃ k, front v = Solidity.firstBlock k
  probe : ∃ rest, v.smoke = spillGuard :: rest
  main : ∃ rest, mainBlock v = spillGuard :: rest

/-- The safety statement uses the actual pointer at block entry. It
places no restriction on the initial contents or size of memory. -/
structure SafeBlocks (runtime : Bytes) (v : Verifier) : Prop where
  probe : ∀ {c : ExternalCalls} {g : ExternalGas}, c.Functional → g.Functional →
    ∀ s, Safe c g (free s) [] s v.smoke
  first : ∀ {c g}, ∀ s, Safe c g (free s) [] s (front v)
  main : ∀ {c : ExternalCalls} {g : ExternalGas}, c.Functional → g.Functional →
    ∀ s : EvmState, ∀ addr, s.env.extCodeOf addr = runtime.data.toList →
      Safe c g (free s) [("vk",addr)] s (mainBlock v)

theorem clear (h : Blocks runtime v) (guard : Guarded v) : SafeBlocks runtime v := by
  constructor
  · intro c g hc hg s
    rcases le_or_gt (free s) boundary with low | hi
    · exact h.probe low
    · obtain ⟨_,e⟩ := guard.probe
      rw [e]
      exact high hc hg hi
  · intro c g s
    obtain ⟨_,e⟩ := guard.first
    rw [e]
    exact abi _ _
  · intro c g hc hg s addr hk
    rcases le_or_gt (free s) boundary with low | hi
    · exact h.second low hk
    · obtain ⟨_,e⟩ := guard.main
      rw [e]
      exact high hc hg hi


#assert_axioms abi [propext, Classical.choice, Quot.sound] native []
#assert_axioms boundary_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms probe_guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms main_guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms clear [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
