import Midfall.Compiler.Slices

/-! Locate the shared entry, key load, transcript and Lagrange slices in
both parsed programs. In particular the existing prefix facts refer to
the actual address chosen by the Solidity wrapper. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}

def initial (o : CertOut) (addr : U256) : Body :=
  abiGuardBlock o.out.model ++ bindVk addr ++ mainGuardBlock

def routines (pv : PlanView) := emitHelpers pv ++ emitAccumulatorHelpers

theorem regroup (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) (addr : U256) :
    pre gi a addr = initial a.output addr ++ routines (viewOf gi a) ++
      mainLocals ++ emitVkLoading (viewOf gi a) ++
      emitTranscriptParser (viewOf gi a) ++ emitLagrange (viewOf gi a) := by
  simp only [pre, Direct.before, initial, routines, List.append_assoc]

theorem pre_safe (h : Source.Linked art.output (target gi art) v) (addr : U256) :
    DisjointNames (constTableOf art.output.out.model) (pre gi art addr) := by
  have hn := safe h addr
  rw [h.guard, h.main, target_eq] at hn
  simp only [disjoint_append] at hn
  exact disjoint_append.mpr ⟨disjoint_append.mpr hn.1, hn.2.1.1.1⟩

theorem pre_parts (h : Source.Linked art.output (target gi art) v) (addr : U256) :
    let R := renderOf gi art.output
    closed art (pre gi art addr) = R.preBlock addr ++ R.slice .vkLoading ++
      R.slice .transcriptParser ++ R.slice .lagrange := by
  have hs := pre_safe h addr
  rw [regroup] at hs
  have a := (disjoint_append.mp hs).1
  have b := (disjoint_append.mp a).1
  have d := (disjoint_append.mp b).1
  have e := (disjoint_append.mp d).1
  have f := (disjoint_append.mp e).1
  have ini : initial art.output addr = abiGuardBlock art.output.out.model ++
      wrapperLocals art.output.out.model addr 0 ++ mainGuardBlock := by
    rw [initial, h.wrapper]
  dsimp only
  unfold closed
  rw [regroup, cut a, cut b, cut d, cut e, cut f, ini]
  rfl

def tail (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) : Body :=
  let R := renderOf gi a.output
  R.slice .vkLoading ++ R.slice .transcriptParser ++ R.slice .lagrange ++
    closed a (numerator a) ++ closed a (emitQuotientLin R.pv) ++ closed a (remainder R.pv)

theorem body_eq (h : Source.Linked art.output (target gi art) v) (addr : U256) :
    v.body addr = (renderOf gi art.output).preBlock addr ++ tail gi art := by
  rw [slices h addr, pre_parts h addr]
  simp only [tail, viewOf, List.append_assoc]

theorem post_parts (h : Source.Linked art.output (target gi art) v) (addr : U256) :
    let R := renderOf gi art.output
    closed art (remainder R.pv) = R.slice .pcs ++ R.slice .finalPairing ++ R.slice .traceReturn := by
  have hn := safe h addr
  rw [h.main, target_eq] at hn
  have hs := (disjoint_append.mp (disjoint_append.mp hn).2).2
  unfold remainder at hs
  have a := (disjoint_append.mp hs).1
  have b := (disjoint_append.mp a).1
  dsimp only
  change closed art (remainder (viewOf gi art)) = _
  unfold closed remainder
  rw [cut a, cut b]
  kernel_rfl

#assert_axioms pre_parts [propext, Classical.choice, Quot.sound] native []
#assert_axioms body_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms post_parts [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
