import Midfall.Compiler.DirectRender
import Midfall.Compiler.CallbackDirect
import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Spill

/-!
Direct planning entry point. Match the Rust ordering of key construction,
static data, scratch requirements, binding, family emission and invariant
checks. This is the non-tracing, literal gate lowering.
-/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientEvaluator Midfall.Generator.PlanNew
open Midfall.LoweringV2 Midfall.Generator.Certified

def entryOf (cols : List Nat) (i : QuotientIdentity) :
    Except Fault QuotientIdentityManifestEntry := do
  let dest ← match i.target with
    | .main => pure QuotientIdentityManifestTarget.main
    | .selector s => do
      let some c := cols[s]? | throw (.panic "Direct selector out of range")
      pure (.selector s c)
  return ⟨i.meta_.globalIndex, i.meta_.source, dest⟩

def foldContext (l : Layout) (parts : QuotientIdentityParts) : Except Fault FoldContext := do
  let entries ← parts.allIdentities.mapM (entryOf l.columns)
  let n := l.frame.meta_.protocol.quotient
  let manifest : QuotientIdentityManifest :=
    ⟨entries, n.gates, n.permutation, n.lookup, n.trash, l.columns⟩
  return { manifest := manifest
           m := l.count
           permutationSets := l.frame.meta_.numPermutationZs
           lookupChunks := l.frame.meta_.protocol.lookupChunks
           yPow := l.power 0
           buckets := (List.range l.columns.length).map fun i => l.selector + i * 32
           selectorAccMptr := l.selector
           simpleSelectorCols := l.columns }

def gateSite (l : Layout) (g : Identity FrR) (i : QuotientIdentity) (k : Nat) :
    Except Fault FoldSite := do
  let .gate index _ _ _ poly := i.meta_.source | throw (.panic "Direct gate label expected")
  let b := match g.1 with
    | none => FoldBucket.main
    | some c => FoldBucket.selector (l.columns.idxOf c)
  return ⟨"", .fixed (.gate index poly), .fixed k, b⟩

def record (l : Layout) (gs : Gates) (parts : QuotientIdentityParts) (fs : Families) :
    Except Fault FoldRecord := do
  unless gs.length = parts.gates.length do throw (.panic "Direct gate count mismatch")
  let gates ← (gs.zip parts.gates).zipIdx.mapM fun ((g, i), j) => gateSite l g i (l.count - 1 - j)
  let folds : FoldRecord := ⟨gates ++ fs.sites, [("", 1)]⟩
  let ctx ← foldContext l parts
  match Midfall.Generator.QuotientFold.check folds ctx with
  | .ok () => return folds
  | .error err => throw (.panic ("Direct fold check failed " ++ err))

structure Build where
  gs : Gates
  layout : Layout
  families : Families
  yp : Nat
  dest : Nat
  folds : FoldRecord

def Build.render (b : Build) :=
  renderBlocks b.layout b.gs b.yp b.dest b.families

def Build.erase (b : Build) : DirectQuotientPlanned Unit Unit :=
  { program := (), layout := (), table := (table b.gs).map (·.value)
    selectorAccMptr := b.layout.selector
    rendering := b.render, traceRendering := b.render, folds := b.folds }

def plan (delta : FrR) (cs : ConstraintSystem FrR) (cfg : GeneratorConfig)
    (raw : ConstraintSystemMeta) (vk : Halo2VerifyingKey) (gs : Gates) (typed : Bool := false) :
    Except Fault (Vm.Plan × Build) := do
  let field := frFieldCtx delta
  let env := envOf field cs
  let (vp, meta_, dat, _) ← metaDataForStableStaticLayout Features.solidity env raw cfg.numInstances vk
  let proof ← ProofCalldataLayout.fromProtocol meta_.protocol abiVerifyProofProofCptr
    meta_.numEvals meta_.numPointSets
  let f : Vm.Frame := ⟨meta_, dat⟩
  let scratch ← (if typed then pure 0 else scratchWords field cs f)
  let pcs ← memoryRequirements meta_ dat
  let acc ← accMsmTerms cfg.accumulator cfg.numInstances
  let rawMemory ← memoryLayoutFor env meta_ cfg.numInstances vk vp
    { verifierMemoryLayoutConfigDefault with
      quotientStateWords := 2 + meta_.protocol.quotient.total
      quotientStackWords := scratch, accMsmTerms := acc, pcs := pcs }
  let m := Spill.adjust rawMemory
  let some off := vk.quotientConstOffsetWords | throw (.panic "Direct table offset absent")
  let l := layoutOf f m (pn (vp.add off)) scratch
  let fs ← (if typed then
    Callback.family cs delta
      ⟨vk, vp, meta_, dat, proof, .direct, l.columns, none, none, pcs, m⟩ l
    else structured l field cs)
  let parts ← Descriptor.parts field (Arithmetic.labels cs) meta_ dat
  let recd ← record l gs parts fs
  let b : Build := ⟨gs, l, fs, pn m.yMptr, pn m.quotientEvalMptr, recd⟩
  let out : Vm.Plan := ⟨vk, vp, meta_, dat, proof, .direct, l.columns, none, some b.erase, pcs, m⟩
  match out.validateGeneratorInvariants with
  | .ok (.ok ()) => return (out, b)
  | .ok (.error e) => throw (.panic ("Direct invariants failed " ++ e))
  | .error e => throw e

structure Product where
  result : CertOut
  build : Build

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ] [DecidableEq G₂]

def generate (gi : GenInput r G₁ G₂ Gₜ) (typed : Bool := false) : Except Fault Product := do
  if gi.flags.trace || gi.flags.externalQuotient then
    throw (.panic "Direct requires embedded non-tracing flags")
  let cs := gi.vk.cs
  let some gs := compileGates cs cs.gates.toList | throw (.panic "unsupported Direct gate")
  let raw ← ConstraintSystemMeta.new Features.solidity cs gi.cfg.numCommittedInstances
  let inputs := buildInputsOf gi raw
  let vk ← generateVkDirect gi.codecs inputs (table gs)
  let fp ← srsFingerprint gi.codecs inputs
  let (out, b) ← plan gi.E.delta cs gi.cfg raw vk gs typed
  let model ← generateVerifierFromPlan (fun _ _ => quotientComputationBlocksDefault)
    (artifactInputsOf gi fp) gi.flags out
  match Halo2Verifier.validateLayout model with
  | .ok () =>
    return ⟨⟨fp, ⟨out, quotientComputationBlocksDefault, model⟩⟩, b⟩
  | .error msg => throw (.panic ("Direct verifier layout failed " ++ msg))

end Midfall.CheckedGenerator.Direct
