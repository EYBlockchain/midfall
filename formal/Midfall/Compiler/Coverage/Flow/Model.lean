import Midfall.Compiler.Coverage.Flow.Projection
import Midfall.Compiler.Coverage.SyntaxAssembly

/-! Parser projections shared by the two lowering modes. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open Solidity (Bundle Mode Artifact)
open Midfall.Generator.QuotientFold

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂] {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {ar : Artifact}



def Built (gi : GenInput r G₁ G₂ Gₜ) (o : CertOut) :=
  generateVerifierFromPlan (fun _ _ => o.out.qblocks)
    (artifactInputsOf gi o.fingerprint) gi.flags o.out.plan = Except.ok o.out.model

theorem built (h : Decider.Lowered gi ar) : Built gi ar.output := by
  cases h with
  | @qvm o g =>
    cases g with
    | relative g => exact g.render
    | original g =>
      obtain ⟨_,_,_,_,_,ok⟩ := generate_spec g
      unfold generateAll at ok
      obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
      obtain ⟨plan,_,ok⟩ := Certified.cert_except_bind_ok ok
      obtain ⟨blocks,_,ok⟩ := Certified.cert_except_bind_ok ok
      obtain ⟨model,hmod,ok⟩ := Certified.cert_except_bind_ok ok
      split at ok
      · have he : { plan := plan, qblocks := blocks, model := model } = o.out :=
          Except.ok.inj ok
        change Built gi o
        unfold Built
        rw [← he]
        exact hmod
      · cases ok
  | direct g _ _ =>
    obtain ⟨typed,ok⟩ := g.built
    unfold Direct.generate at ok
    split at ok
    · contradiction
    · cases hg : Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList with
      | none => simp only [hg] at ok; contradiction
      | some gs =>
        simp only [hg] at ok
        obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
        obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
        obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
        obtain ⟨⟨_,_⟩,_,ok⟩ := Certified.cert_except_bind_ok ok
        obtain ⟨model,hmod,ok⟩ := Certified.cert_except_bind_ok ok
        split at ok
        · cases ok
          exact hmod
        · cases ok

#assert_axioms built [propext, Classical.choice, Quot.sound] native []

def sitePhases (z : Site) : List UserPhase := [⟨z.s.adv * 128,0,0⟩]

theorem phase_eq (z : Site) :
    userPhasesOf (z.s.metadata.setNumPointSets z.k) z.offsets = .ok (sitePhases z) := by
  rfl

structure Taken (z : Site) (pv : PlanView) : Prop where
  instances : pv.numInstances = z.n
  userPhases : pv.userPhases = sitePhases z
  lookups : pv.numLookups = z.s.chunks.length
  perm : pv.numPermutationZs = z.s.sets
  grouped : pv.lookupHPlusAcc = helpers z.s.chunks
  trash : pv.numTrashcans = z.s.trash
  truncated : pv.truncatedChallenges = true
  offsets : pv.proofLayout = z.offsets
  lagrange : pv.numNegLagranges = z.s.rotation.natAbs

variable {z : Site} {cfg : VerifierMemoryLayoutConfig}

omit [DecidableEq G₂] in
theorem taken (h : Origin z out.out.plan cfg) (hb : Built gi out)
    (hn : gi.cfg.numInstances = z.n) :
    Taken z (renderOf gi out).pv := by
  have hv := Syntax.assembly hb
  have hu := hv.phases
  rw [h.metadata,h.offsets,phase_eq] at hu
  have hg : out.out.model.lookupHPlusAcc = helpers z.s.chunks := by
    rw [hv.helpers,h.metadata,helpers,List.sum_eq_foldl]; rfl
  have hne : out.out.model.numNegLagranges = z.s.rotation.natAbs := by
    rw [hv.lagrange,h.metadata]; rfl
  have hm : (renderOf gi out).pv.meta_ = z.s.metadata.setNumPointSets z.k := h.metadata
  refine ⟨hv.instances.trans hn,(Except.ok.inj hu).symm,?_,?_,hg,?_,hv.truncated,h.offsets,hne⟩
  · rw [PlanView.numLookups,hm]; rfl
  · rw [PlanView.numPermutationZs,hm]; rfl
  · rw [PlanView.numTrashcans,hm]; rfl

def Site.raw (z : Site) :=
  emitTranscriptParserAt z.n (sitePhases z) z.s.chunks.length z.s.sets (helpers z.s.chunks)
    z.s.trash true z.offsets

theorem Taken.raw_eq {pv : PlanView} (h : Taken z pv) : emitTranscriptParser pv = z.raw := by
  rw [emitTranscriptParser,h.instances,h.userPhases,h.lookups,h.perm,h.grouped,h.trash,
    h.truncated,h.offsets,Site.raw]

#assert_axioms taken [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
