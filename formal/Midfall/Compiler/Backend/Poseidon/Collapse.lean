import Midfall.Compiler.Backend.Poseidon.Msm
import Midfall.Compiler.Backend.Poseidon.Evaluate
import Midfall.Compiler.Backend.Poseidon.Memo

/-!
Accelerate the actual truncated-challenge collapse. Each ordered MSM
uses a previously checked table when all effective rows agree. Otherwise
the original group operation is used.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1collapseModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1collapseModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

namespace Fast

abbrev Evidence := List Scaled × List Nat

def get (m : MSM) : List Evidence → G₁z
  | [] => m.eval
  | (g,d) :: gs =>
    if h : rows m = g.map Scaled.row then
      pack m.eval (sum (g.map Scaled.value) d) (eval_checked _ _ _ h)
    else get m gs

theorem get_eq (m : MSM) (xs : List Evidence) : get m xs = m.eval := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨g,d⟩ := x
    rw [get]
    split
    · exact pack_eq _ _ _
    · exact ih

def skip (xs : List Evidence) : List MSM → List MSM
  | [] => []
  | z :: zs => z :: zs.map (fun m => MSMKZG.fromBase (get m xs))

theorem skip_eq (xs : List Evidence) :
    @MultiPrepare.collapseSkip1 r _ G₁z _ _ _ = skip xs := by
  funext ms
  cases ms with
  | nil => rfl
  | cons z zs =>
    change z :: zs.map (@MSMKZG.collapse r _ G₁z _ _ _) =
      z :: zs.map (fun m => MSMKZG.fromBase (get m xs))
    apply congrArg (List.cons z)
    apply List.map_congr_left
    intro m _
    exact congrArg (@MSMKZG.fromBase r _ G₁z _ _ _) (get_eq m xs).symm

def memoized (xs : List Evidence) : {f // prepared = f} :=
  ⟨_,by
    delta prepared prepare prepareWith Verifier.prepare Verifier.verifyAlgebraicConstraints Pcs.kzg
      multiPrepare MultiPrepare.addDummies phaseA phaseB phaseC tmRead MultiPrepare.finalCom
    rewrite [parseDef.property,algebraDef.property,read_eq,scalar.property,quick_eq,memo_eq]
    conv_lhs =>
      dsimp only
      rw (config := {transparency := .default}) [skip_eq xs]⟩

#assert_axioms memoized [propext, Classical.choice, Quot.sound] native []

end Fast

end F1
end Midfall.CheckedGenerator.Backend
