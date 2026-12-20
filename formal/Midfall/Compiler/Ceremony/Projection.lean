import Midfall.Compiler.Ceremony.Build

/-! Factor the post-generation checks through fields of the public
context that are independent of the unknown group representative. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Ceremony

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul (blsR)
open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.CheckedGenerator.Release

namespace Input

variable {q : Input} {s : G2fold}

open Solidity (Bundle)
open Direct.Structured (Bindings Output)

theorem view_eq (q : Input) (s : G2fold) (a : Solidity.Artifact) :
    Solidity.viewOf q.context a = Solidity.viewOf (q.model s) a := rfl

private theorem arithmetic_eq (q : Input) (s : G2fold) (a : Solidity.Artifact)
    (B : Bindings) (O : Output) :
    Solidity.verifiedArithmetic q.context B O a =
      Solidity.verifiedArithmetic (q.model s) B O a := by
  cases a <;> rfl

private theorem suitable_eq (q : Input) (s : G2fold) (a : Bundle) :
    decide (Solidity.Suitable q.context a) = decide (Solidity.Suitable (q.model s) a) := by
  apply decide_eq_decide.mpr
  unfold Solidity.Suitable
  rw [view_eq q s]
  exact Iff.rfl

private theorem agree_eq (q : Input) (s : G2fold) (a : Bundle) (src : Bytes) :
    a.agrees q.context src = a.agrees (q.model s) src := by
  have h : a.main q.context = a.main (q.model s) := by
    unfold Bundle.main
    rw [view_eq q s]
  simp only [Bundle.agrees,h]

theorem protect_eq (q : Input) (s : G2fold) :
    Solidity.protect q.context = Solidity.protect (q.model s) := by
  funext a
  simp only [Solidity.protect,arithmetic_eq q s,suitable_eq q s,agree_eq q s]
  rfl

theorem stamped_files_eq (q : Input) (s : G2fold) (b : Bundle) :
    b.stamped q.context = b.stamped (q.model s) := by
  unfold Bundle.stamped
  rw [view_eq q s]

private theorem stampedMain_eq (q : Input) (s : G2fold) (b : Bundle) :
    b.stampedMain q.context = b.stampedMain (q.model s) := by
  unfold Bundle.stampedMain
  rw [view_eq q s]

private theorem next_eq (q : Input) (s : G2fold) (b : Bundle) :
    b.next q.context = b.next (q.model s) := by
  simp only [Bundle.next,Solidity.arithmetic,Solidity.viewOf,Render.slice,
    Render.consts,Render.pv,renderOf,model]

private theorem program_eq (q : Input) (s : G2fold) (b : Bundle) :
    b.stampedProgram q.context 0 = b.stampedProgram (q.model s) 0 := by
  unfold Bundle.stampedProgram
  rw [next_eq q s]
  simp only [Render.preBlock,Render.preSlice,Render.mainLocalsInlined,
    Render.helpers,Render.pv,Render.slice,Render.consts,renderOf,model]

private theorem matches_eq (q : Input) (s : G2fold) (b : Bundle) (src : Bytes) :
    b.matchesStamp q.context src = b.matchesStamp (q.model s) src := by
  unfold Bundle.matchesStamp
  cases Source.verifier src with
  | none => rfl
  | some v =>
    dsimp only
    rw [stampedMain_eq q s,program_eq q s]

theorem verify_eq (q : Input) (s : G2fold) :
    Solidity.verifyStamp q.context = Solidity.verifyStamp (q.model s) := by
  funext a
  unfold Solidity.verifyStamp
  rw [matches_eq q s,stamped_files_eq q s]

end Input

#assert_axioms Input.protect_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.verify_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

