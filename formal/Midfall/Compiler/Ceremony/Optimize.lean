import Midfall.Compiler.Ceremony.Compile
import Midfall.Compiler.Optimized.Public

/-! The optimized Direct emitter reads exactly the public data after
generation. It keeps all checks on the replacement files. -/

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
open Vm.Execution (Block)

private theorem files_eq (q : Input) (s : G2fold) (b : Bundle)
    (d : Direct.Build) (body : Block) :
    Optimized.files q.context b d body = Optimized.files (q.model s) b d body := by
  unfold Optimized.files
  rw [view_eq q s]

private theorem main_eq (q : Input) (s : G2fold) (b : Bundle)
    (d : Direct.Build) (body : Block) :
    Optimized.main q.context b d body = Optimized.main (q.model s) b d body := by
  unfold Optimized.main
  rw [view_eq q s]

private theorem assembly_eq (q : Input) (s : G2fold) (b : Bundle)
    (d : Direct.Build) (body : Block) :
    Optimized.assembly q.context b d body 0 = Optimized.assembly (q.model s) b d body 0 := by
  simp only [Optimized.assembly,Optimized.next,Optimized.middle,Middle.rest,Solidity.linearPart,
    Solidity.viewOf,Render.preBlock,Render.preSlice,Render.mainLocalsInlined,
    Render.helpers,Render.pv,Render.slice,Render.consts,renderOf,model]

private theorem matches_source_eq (q : Input) (s : G2fold)
    (a : Artifact) (d : Direct.Build) (body : Block) :
    Optimized.matchesSource q.context a d body =
      Optimized.matchesSource (q.model s) a d body := by
  unfold Optimized.matchesSource
  cases Source.verifier a.files.1 with
  | none => rfl
  | some v =>
    dsimp only
    rw [main_eq q s,assembly_eq q s]

private theorem valid_optimized_eq (q : Input) (s : G2fold) (fuel : Nat)
    (a : Artifact) (d : Direct.Build) (body : Block) :
    Optimized.validate fuel q.context a d body =
      Optimized.validate fuel (q.model s) a d body := by
  unfold Optimized.validate
  rw [constructor_eq q s,matches_source_eq q s]

theorem optimize_eq (q : Input) (s : G2fold) (fuel : Nat) (opts : Optimized.Options) :
    Optimized.optimize fuel q.context opts = Optimized.optimize fuel (q.model s) opts := by
  funext a
  unfold Optimized.optimize
  cases a.bundle.base with
  | qvm => rfl
  | direct o fs =>
    simp only [files_eq q s,valid_optimized_eq q s]

def optimized (q : Input) (fuel : Nat) (opts : Optimized.Options := {}) : Option Artifact :=
  (q.compile fuel .direct).bind (Optimized.optimize fuel q.context opts)

theorem optimized_eq (hτ : q.Attested) (hs : q.Represents s) (fuel : Nat)
    (opts : Optimized.Options) :
    q.optimized fuel opts = Optimized.compile fuel (q.model s) opts := by
  unfold optimized
  rw [compile_eq hτ hs,optimize_eq q s]
  rfl

end Input

#assert_axioms Input.optimize_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.optimized_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

