import Midfall.Compiler.Transcript.Safety
import Midfall.Compiler.Constructor.Validate
import Midfall.Compiler.Middle.Layout
import Midfall.Compiler.Opening.Certificate
import Midfall.Compiler.Final.Profile

/-! A single release gate for the complete Solidity source pair. It
applies to both quotient emitters and uses only static computations.
No transcript values, prover outputs, gas policy or precompile responses
are available to the decision procedure. -/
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

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {b : Bundle} {fuel : Nat}

def validateRelease (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Bool :=
  let R := renderOf gi b.base.output
  Parser.check fuel R && Middle.check gi b &&
    Opening.check gi.vk b.base.output b.reads (R.slice .pcs) &&
    decide (Opening.scratch R.plan + 192 < 2^256) &&
    Final.check b.base.output && Constructor.validate gi (b.stamped gi).1

def release (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (relative : Bool := false) : Option Bundle :=
  (stamp fuel gi m relative).filter (validateRelease fuel gi)

def releasePair (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) : Option (Bundle × Bundle) :=
  (stampPair fuel gi).filter fun p => validateRelease fuel gi p.1 && validateRelease fuel gi p.2

structure Released (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (b : Bundle) : Prop
    extends Stamped gi m b where
  parser : Parser.Checked fuel (renderOf gi b.base.output)
  middle : Middle.Checked gi b
  opening : Opening.check gi.vk b.base.output b.reads
    ((renderOf gi b.base.output).slice .pcs) = true
  scratch : Opening.scratch b.base.output.out.plan + 192 < 2^256
  final : Final.check b.base.output = true
  constructorValid : Constructor.validate gi (b.stamped gi).1 = true

theorem release_ok (hs : Stamped gi m b) (h : validateRelease fuel gi b = true) :
    Released fuel gi m b := by
  simp only [validateRelease,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨parser,mid⟩,pcs⟩,bound⟩,pair⟩,init⟩ := h
  exact ⟨hs,Parser.check_ok parser,Middle.check_ok mid,pcs,of_decide_eq_true bound,pair,init⟩

theorem release_sound {relative : Bool} (h : release fuel gi m relative = some b) : Released fuel gi m b := by
  obtain ⟨hs,hv⟩ := Option.filter_eq_some_iff.mp h
  exact release_ok (stamp_sound hs) hv

theorem releasePair_sound {x y : Bundle} (h : releasePair fuel gi = some (x,y)) :
    Released fuel gi .qvm x ∧ Released fuel gi .direct y ∧
      SameInterface (renderOf gi x.base.output) (renderOf gi y.base.output) := by
  obtain ⟨hs,hv⟩ := Option.filter_eq_some_iff.mp h
  obtain ⟨hx,hy,hi⟩ := stampPair_sound hs
  obtain ⟨vx,vy⟩ := Bool.and_eq_true_iff.mp hv
  exact ⟨release_ok hx vx,release_ok hy vy,hi⟩

theorem Released.constructor_ok (h : Released fuel gi m b)
    (hv : Source.verifier (b.stamped gi).1 = some v) : Constructor.check gi v = true :=
  (Constructor.validate_iff hv).mp h.constructorValid

#assert_axioms release_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms release_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms releasePair_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Released.constructor_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
