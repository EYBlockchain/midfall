import Midfall.Compiler.CarriedExample.Inner
import Midfall.Compiler.CarriedExample.Digests
import Midfall.Compiler.Backend.ExampleNative

/-! The native verifier accepts both outer proofs. Decoding the two
nonidentity carried points then separates the verdicts. The results
hold for every target, including every external pin. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.CarriedExample

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM Midfall.CheckedGenerator

local instance nativeG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance nativeG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Backend

def prepared (b : Bool) : Example.Result :=
  (prepare (Gₜ := G₁z) Example.env Features.solidity (input .qvm).vk [[1]] [[(instances b).toList]]).run
    (Transcript.initWithHash (TranscriptCache.frozen b) proof)

def shape (z : Example.Result) : Bool :=
  Example.shape 1 z && match z with
    | .error _ => false
    | .ok (d,_) => decide (d.left.scalars.size = d.left.bases.size ∧
      d.right.scalars.size = d.right.bases.size)

set_option maxRecDepth 16384 in
theorem shaped (b : Bool) : shape (prepared b) = true := by
  cases b <;> decide +kernel

/-- The exact compressed proof consumed by the native verifier, with
balanced MSM lists on both sides and a successful outer check. -/
theorem outer (t : Decider.Target) (b : Bool) : ∃ d : Dual,
    Decider.prepareProof (input t) proof (instances b) = .ok d ∧
    d.check (Decider.parameters (input t)) = true ∧
    d.left.scalars.size = d.left.bases.size ∧ d.right.scalars.size = d.right.bases.size := by
  obtain ⟨hshape,hwf⟩ := Bool.and_eq_true_iff.mp (shaped b)
  obtain ⟨d,tr,he,ha,hc⟩ := verifyShape_ok ((Example.classify _ _ hshape).mpr rfl)
  refine ⟨d,?_,hc,?_⟩
  · unfold prepared at he
    rw [TranscriptCache.frozen_eq,Example.env_eq] at he
    unfold Decider.prepareProof
    change (prepare (Gₜ := G₁z) (input t).E Features.solidity (input t).vk [[1]]
      [[(instances b).toList]]).run (Transcript.initFromBytes proof) = .ok (d,tr) at he
    rw [he]
    simp [bind,Except.bind,ha,pure,Except.pure]
  · rw [he] at hwf
    exact of_decide_eq_true hwf

theorem verdict (t : Decider.Target) (b : Bool) :
    Decider.Native (input t) proof (instances b) ↔ b = true := by
  obtain ⟨d,hd,hc,hwf⟩ := outer t b
  refine (Decider.verify_ok (gi := input t) (π := proof) (u := instances b)).trans ?_
  constructor
  · rintro ⟨d',hd',ok⟩
    have e := Except.ok.inj (hd.symm.trans hd')
    cases e
    exact (batch_of_outer t b hwf hc).symm.trans ok
  · exact fun hv => ⟨d,hd,(batch_of_outer t b hwf hc).trans hv⟩

theorem accepted (t : Decider.Target) : Decider.Native (input t) proof (instances true) :=
  (verdict t true).mpr rfl

theorem rejected (t : Decider.Target) : ¬Decider.Native (input t) proof (instances false) :=
  mt (verdict t false).mp Bool.false_ne_true

#assert_axioms shaped [propext, Classical.choice, Quot.sound] native []
#assert_axioms outer [propext, Classical.choice, Quot.sound] native []
#assert_axioms verdict [propext, Classical.choice, Quot.sound] native []
#assert_axioms accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms rejected [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.CarriedExample

