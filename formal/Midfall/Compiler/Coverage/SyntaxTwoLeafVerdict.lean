import Midfall.Compiler.Coverage.SyntaxTwoLeafGoodResult
import Midfall.Compiler.Coverage.SyntaxTwoLeafBadResult
import Midfall.Compiler.Coverage.Vm.TwoLeafBatch
import Midfall.Compiler.Coverage.SyntaxTwoLeafCalls

/-! Both outer proofs verify. Their validly encoded carried points separate the final verdicts. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1 (Guard)
variable {b : Bool} {d : Guard} {t : Decider.Target}

structure Outer (t : Decider.Target) (b : Bool) (d : Guard) : Prop where
  read : Decider.prepareProof (model t) (proof b) (instances b) = .ok d
  check : d.check (Decider.parameters (model t)) = true
  left : g1zPair d.left.eval = outerLeft b
  right : g1zPair d.right.eval = outerRight b
  balanced : d.left.scalars.size = d.left.bases.size ∧ d.right.scalars.size = d.right.bases.size

theorem preparedShape (b : Bool) : resultShape b (native b) = true := by
  cases b
  · exact Bad.preparedShape
  · exact Good.preparedShape

theorem outer (t : Decider.Target) (b : Bool) : ∃ d, Outer t b d := by
  obtain ⟨d,tr,he,ht,hs,hb,hr,hw⟩ := readRows (preparedShape b)
  obtain ⟨hc,hl,hq⟩ := outer_checked b t hs hb hr
  refine ⟨d,?_,hc,hl,hq,hw⟩
  have ha := (assertEmpty_ok_iff tr).mpr ht
  rw [native_eq b t] at he
  unfold Decider.prepareProof
  rw [he]
  simp [bind,Except.bind,ha,pure,Except.pure]

theorem Outer.batch (h : Outer t b d) :
    Decider.finalCheck (model t) ((instances b).map frWord) d = b :=
  batch_of_outer t b h.balanced h.check

theorem verdict (t : Decider.Target) (b : Bool) :
    Decider.Native (model t) (proof b) (instances b) ↔ b = true := by
  obtain ⟨d,h⟩ := outer t b
  refine (Decider.verify_ok (gi := model t) (π := proof b) (u := instances b)).trans ?_
  constructor
  · rintro ⟨d',hd',ok⟩
    have e := Except.ok.inj (h.read.symm.trans hd')
    cases e
    exact h.batch.symm.trans ok
  · exact fun hv => ⟨d,h.read,h.batch.trans hv⟩

theorem opposite (t : Decider.Target) : WidenedWitness.Opposite (model t) (sample true) (sample false) :=
  ⟨arity true _,arity false _,distinct.2.2,(verdict t true).mpr rfl,
    mt (verdict t false).mp Bool.false_ne_true⟩

#assert_axioms preparedShape [propext, Classical.choice, Quot.sound] native []
#assert_axioms outer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Outer.batch [propext, Classical.choice, Quot.sound] native []
#assert_axioms verdict [propext, Classical.choice, Quot.sound] native []
#assert_axioms opposite [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
