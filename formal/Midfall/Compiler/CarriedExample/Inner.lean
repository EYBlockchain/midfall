import Midfall.Compiler.CarriedExample.Input

/-! Decode the actual instance tail and check its equation. An accepted
outer proof implies the batched equation is equivalent to the carried
equation because its challenge is always nonzero. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.CarriedExample

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM Midfall.CheckedGenerator

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.Lowering

abbrev Dual := DualMSM (Fr r) G₁z G2fold G₁z

theorem nonidentity : g1zGen ≠ 1 ∧ g1zGen⁻¹ ≠ 1 ∧ g1zGen ≠ g1zGen⁻¹ := by
  refine ⟨g1zGen_ne_one,inv_ne_one.mpr g1zGen_ne_one,?_⟩
  exact mt (congrArg g1zPair) (by decide +kernel)

theorem instanceShape (v : Bool) : (instances v).size = 12 ∧
    (instances v).map frWord = encodeAccInstances (toExec enc) g1CodecC (points v) := by
  cases v <;> decide +kernel

theorem decoded (v : Bool) :
    decodeAcc (p := r) (toExec enc) g1CodecC #[] ((instances v).map frWord) = some (points v) := by
  rw [(instanceShape v).2]
  have h := decodeAcc_encode_noNeg (p := r) (G₂ := G2fold) (Gₜ := G₁z)
    (by decide) enc rfl (by decide) g1CodecC Backend.codec.toG1CodecLaws
    g1zGen g1zGen⁻¹ 1 (if v then -1 else 1) #[] (by simp [namesAscending]) #[] rfl
    #[] rfl (by simp)
  simp only [Array.empty_append] at h
  exact h

private theorem single {G : Type} [Group G] [PrimeOrderWith G r]
    [Module (ZMod r) (Additive G)] (x : G) (k : Fr r) :
    AccMsm.eval (p := r) ⟨#[x],#[k],#[]⟩ #[] = gsmul k x := by
  by_cases h : k = 0 <;> simp [AccMsm.eval,msmSpecific,h,gsmul_zero]

theorem collapsed (v : Bool) : (points v).fullyCollapse #[] =
    (g1zGen, if v then g1zGen else g1zGen⁻¹) := by
  simp only [KzgAcc.fullyCollapse,points,single (G := G₁z)]
  cases v <;> simp [gsmul]

private theorem genPair (P : G₁z) :
    pairingC.e (Additive.ofMul P) (Additive.ofMul (g2foldExp 1)) = Additive.ofMul P := by
  change ((1 : ℕ) : ZMod blsR) • Additive.ofMul P = _
  rw [Nat.cast_one,one_smul]

theorem inner (v : Bool) (t : Decider.Target) :
    (points v).check (Decider.parameters (input t)) #[] = v := by
  apply Bool.eq_iff_iff.mpr
  rw [kzgAcc_check_eq (points v) (Decider.parameters (input t)) #[]]
  let pair := (points v).fullyCollapse #[]
  change pairingC.e (Additive.ofMul pair.1) (Additive.ofMul (g2foldExp 1)) +
    pairingC.e (Additive.ofMul pair.2) (Additive.ofMul (g2foldExp 1)⁻¹) = 0 ↔ _
  rw [ofMul_inv,LinearMap.map_neg,genPair,genPair,← sub_eq_add_neg,sub_eq_zero,
    Additive.ofMul.injective.eq_iff]
  unfold pair
  rw [collapsed]
  cases v <;> simp [nonidentity.2.2]

variable {d : Dual}

theorem batch_of_outer (t : Decider.Target) (v : Bool)
    (wf : d.left.scalars.size = d.left.bases.size ∧ d.right.scalars.size = d.right.bases.size)
    (accepted : d.check (Decider.parameters (input t)) = true) :
    Decider.finalCheck (input t) ((instances v).map frWord) d = v := by
  let g := input t
  let a := points v
  let challenge := alphaOf (p := r) keccak256 (frWord g.vk.transcriptRepr) g.E.g1
    d.left.eval d.right.eval (a.fullyCollapse #[]).1 (a.fullyCollapse #[]).2
  have hn : challenge ≠ 0 := by
    unfold challenge alphaOf
    dsimp only
    split
    · exact one_ne_zero
    · assumption
  unfold Decider.finalCheck
  rw [show g.cfg.accumulator = some enc from rfl, show g.E.g1 = g1CodecC from rfl]
  dsimp only
  rw [decoded]
  change batchedCheck (Decider.parameters g) challenge d a #[] = v
  apply Bool.eq_iff_iff.mpr
  rw [batchedCheck_eq _ _ _ _ wf,(dualMsm_check_eq _ _).mp accepted,zero_add,
    smul_eq_zero,or_iff_right hn,← kzgAcc_check_eq a (Decider.parameters g) #[]]
  exact (Bool.eq_iff_iff.mp (inner v t))

#assert_axioms nonidentity [propext, Classical.choice, Quot.sound] native []
#assert_axioms instanceShape [propext, Classical.choice, Quot.sound] native []
#assert_axioms decoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms collapsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms inner [propext, Classical.choice, Quot.sound] native []
#assert_axioms batch_of_outer [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.CarriedExample

