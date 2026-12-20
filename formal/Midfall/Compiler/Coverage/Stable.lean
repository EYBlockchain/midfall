import Midfall.Compiler.Coverage.MemoryFor

/-! Static memory converges by the second of the three iterations at a stable query count. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
namespace Layout
open WirePlan (words top)
open Allocation (Fresh)
variable {P : Type} {s : Streams} {n k off : Nat}
  {env : VkBuildEnv P} {key : Halo2VerifyingKey} {cfg : VerifierMemoryLayoutConfig}

def current (off : Nat) :
    Option (Ptr × ConstraintSystemMeta × Data × VerifierMemoryLayout) × Ptr :=
  (none,atOffset off)

def finished (s : Streams) (n k : Nat) (key : Halo2VerifyingKey) :=
  (atOffset (top s n k),base s n k key (top s n k))

def settled (s : Streams) (n k : Nat) (key : Halo2VerifyingKey) :=
  (some (finished s n k key),atOffset (top s n k))

theorem step (hf : Fresh s) (henv : env.newVerifierMemoryLayout = VerifierMemoryLayout.new)
    (hsets : numPointSets s.metadata (raw s n key off) = .ok k) (j : Nat) :
    metaDataReservationStep Features.solidity env s.metadata n key (current off) j =
      .ok (if off = top s n k then settled s n k key else current (top s n k)) := by
  have ht : staticWorkingMemorySizeForMeta (s.metadata.setNumPointSets k) n = .ok (top s n k) :=
    WirePlan.static_size s rfl rfl rfl _
  have hm := mk hf henv hsets
  unfold base at hm
  simp only [metaDataReservationStep,current,Option.isSome_none,Bool.false_eq_true,ite_false,
    hm,ht,as_size,bind,Except.bind,beq_iff_eq]
  by_cases h : off = top s n k
  · subst off; simp only [ite_true]; rfl
  · simp only [ite_eq_right h,ite_eq_right (Ne.symm h)]; rfl

theorem stable (hf : Fresh s) (henv : env.newVerifierMemoryLayout = VerifierMemoryLayout.new)
    (start : numPointSets s.metadata (raw s n key (top s n 0)) = .ok k)
    (next : numPointSets s.metadata (raw s n key (top s n k)) = .ok k) :
    metaDataForStableStaticLayout Features.solidity env s.metadata n key =
      .ok (finished s n k key) := by
  have hs : staticWorkingMemorySizeForMeta s.metadata n = .ok (top s n 0) :=
    WirePlan.static_size s rfl rfl rfl _
  have h₀ := step hf henv start 0
  have h₁ := step hf henv next 1
  have doneStep (i : Nat) :
      metaDataReservationStep Features.solidity env s.metadata n key (settled s n k key) i =
        .ok (settled s n k key) := rfl
  rw [metaDataForStableStaticLayout,hs]
  change (do
    let (res,_) ← [0,1,2].foldlM
      (metaDataReservationStep Features.solidity env s.metadata n key)
      (current (top s n 0))
    match res with
    | some r => Except.ok r
    | none => throw (Fault.panic "proofs/solidity-verifier/src/lowering/vk.rs:546")) = _
  rw [ite_eq_left rfl] at h₁
  by_cases h : top s n 0 = top s n k
  · rw [ite_eq_left h] at h₀
    simp only [List.foldlM_cons,h₀,doneStep,bind,Except.bind,List.foldlM_nil]; rfl
  · rw [ite_eq_right h] at h₀
    simp only [List.foldlM_cons,h₀,h₁,doneStep,bind,Except.bind,List.foldlM_nil]; rfl

theorem raw_eq (s : Streams) (n k : Nat) (key : Halo2VerifyingKey) (off : Nat)
    (cfg : VerifierMemoryLayoutConfig) :
    raw s n key off = Allocation.result s key (allocated s n k key off cfg) := by
  obtain ⟨a,b,c,d,e,g,i,j,l,t⟩ :=
    new_dataBases_setNumPointSets s.metadata key (atOffset off) k
      (config s n 0 verifierMemoryLayoutConfigDefault) (config s n k cfg)
  change Allocation.result s key
    (VerifierMemoryLayout.new s.metadata key (atOffset off)
      (config s n 0 verifierMemoryLayoutConfigDefault)) = _
  simp only [Allocation.result,Allocation.cells,Allocation.position,Allocation.sigma,
    a,b,c,d,e,g,i,j,l,t,allocated]

end Layout


#assert_axioms Layout.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Layout.stable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Layout.raw_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
