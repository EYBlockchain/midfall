import Midfall.Compiler.Coverage.Flow.TypedDescriptor
import Midfall.Compiler.Coverage.Flow.TypedFamily
import Midfall.Compiler.Coverage.Flow.TypedRun

/-! Input-derived success and geometry for the weighted Direct planner. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 350000

noncomputable section

namespace Flow.TypedPlan

open Generator.QuotientBlocks Generator.QuotientFold Generator.PlanNew
open Generator.QuotientEvaluator
open Qvm.Emit.Check
open Pcs (needed)
open Direct (Gates Families Build)
open Release

variable {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
  {c : Codegen.Target} {x : Pinned.Request}
  {b n k u : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig}
  {v : Key} {i : Vk.Inputs} {s : Streams} {δ : FrR} {f : FieldCtx FrR}
  {m : VerifierMemoryLayout} {a : ConstraintSystemMeta} {vk : Halo2VerifyingKey}
  {gs : Gates} {d : Direct.Layout} {db : Build} {l : Vm.Plan} {o : Direct.Product}
  {parts : QuotientIdentityParts} {fs : Families} {recd : FoldRecord}
  {pcs : PcsMemoryRequirements} {gc : GeneratorConfig} {fp : H256}
  {jobs : List (List String)} {enc : Option Generator.AccumulatorEncoding}

abbrev key (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat) (gs : Gates) :=
  Vk.direct (buildOf gi b cs) (Direct.table gs)

def candidate (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat) (gs : Gates)
    (cfg : VerifierMemoryLayoutConfig) (db : Build) :=
  plan (schedule gi.vk b cs) gi.cfg.numInstances (key gi b cs gs) cfg (some db)

structure Planned (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat) (gs : Gates)
    (cfg : VerifierMemoryLayoutConfig) (db : Build) : Prop where
  success : Direct.plan gi.E.delta gi.vk.cs gi.cfg (schedule gi.vk b cs).metadata
    (key gi b cs gs) gs true = .ok (candidate gi b cs gs cfg db,db)
  capacity : Payload.Reserve cfg
  gates : db.gs = gs
  expected : (metadata (schedule gi.vk b cs)).protocol.quotient.gates = gs.length
  layout : db.layout = TypedPlan.layout (schedule gi.vk b cs) gi.cfg.numInstances
    (key gi b cs gs) cfg
  state : cfg.quotientStateWords = 2 + db.layout.count

theorem planned (hi : Initial gi.vk gi.cfg.numInstances b cs) (hs : Qvm.Artifact.Settings gi)
    (hg : Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList = some gs) :
    ∃ cfg db, Planned gi b cs gs cfg db := by
  let s := schedule gi.vk b cs
  let n := gi.cfg.numInstances
  let vk := key gi b cs gs
  have hk := measured (i := buildOf gi b cs) hi hg
  obtain ⟨pcs,hr,hl⟩ := size hi hk
  let cfg := reserveConfig s (terms gi) pcs
  let d := layout s n vk cfg
  obtain ⟨fs,hf,hsites⟩ := family hi hk gi.E.delta cfg
  obtain ⟨parts,recd,hp,hd,hcount⟩ := record hi hg cfg gi.E.delta vk hsites
  let db := make gs d fs (memory s n vk cfg) recd
  have hs₀ := shared hi hk (cfg := cfg) hr hl (some db)
  have hv := Literal.validate (d := db) (v := buildOf gi b cs) hs₀ rfl rfl rfl rfl
  have hm := Layout.memory (env := envOf (frFieldCtx gi.E.delta) gi.vk.cs) s n
    (needed s) (offset s n) vk cfg rfl
  have ht : terms gi < 2^96 := by unfold terms; split <;> decide
  refine ⟨cfg,db,?_,reserved hi hl ht,rfl,hcount,rfl,rfl⟩
  exact run (gc := gi.cfg) (reserve hi hk gi.E.delta).1 (offsets s) hr hs.terms hm hk.offset
    hf hp hd hv

#assert_axioms planned [propext, Classical.choice, Quot.sound] native []
end Flow.TypedPlan
end

end Midfall.CheckedGenerator.Coverage
