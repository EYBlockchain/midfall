import Midfall.Compiler.Coverage.Record.Entries

/-! Straight-line sites use one call and reverse powers. Expansion preserves the exact record and diagnostic strings. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

namespace Record

open Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientEvaluator
open Direct (Build Families Gates)
open Midfall.Generator.QuotientFoldCompute

variable {b k j m : Nat} {cs : Array Nat} {δ : FrR}
  {l : Direct.Layout} {w : Vm.Plan} {gs : Gates} {families : Families}
  {a : ConstraintSystemMeta} {parts : QuotientIdentityParts}
  {ys : List QuotientIdentityManifestEntry} {e : QuotientIdentityManifestEntry}
  {ctx : FoldContext} {recd : FoldRecord} {f : Row} {fs : List Row}
  {cols : List Nat} {bucket : FoldBucket} {label : FoldLabel}
  {α β γ : Type} {z : α} {zs : List α}
set_option maxHeartbeats 1250000
set_option maxRecDepth 8192


variable {f₀ : FieldCtx FrR} {system : ConstraintSystem FrR} {d : Data}
  {idn : QuotientIdentity} {ids : List QuotientIdentity}
  {chunks : List Nat} {strm : Streams}

variable {labels : List FoldLabel} {bs : List (Option Nat)}


abbrev Job := FoldLabel × Option Nat
def statement (cols : List Nat) (m : Nat) (u : Job × Nat) : FoldSite :=
  ⟨"", .fixed u.1.1, .fixed (m-1-u.2), destination cols u.1.2⟩

def row (ctx : FoldContext) (u : Job × Nat) : Row :=
  ⟨u.2,ctx.m-1-u.2,destination ctx.simpleSelectorCols u.1.2,"" ++ ": " ++ u.1.1.display⟩

def scheduled (cols : List Nat) (m start : Nat) (ls : List FoldLabel)
    (bs : List (Option Nat)) := ((ls.zip bs).zipIdx start).map (statement cols m)

def straight (ss : List FoldSite) : FoldRecord := ⟨ss,[("",1)]⟩

theorem single_step {pair : Job} (hc : recd.calls = [("",1)])
    (hr : resolve pair.1 ctx = .ok i) (hi : i < ctx.m) :
    expandSite recd ctx (statement ctx.simpleSelectorCols ctx.m (pair,i)) =
      .ok [row ctx (pair,i)] := by
  have hb : ctx.m-1-i < ctx.m := by omega
  simp only [statement,expandSite,hc,hb,ite_true,bind,Except.bind,pure,Except.pure,
    List.mapM_cons,List.mapM_nil,expandIteration,hr]
  rfl

theorem sequence_ok {ls : List α} {m : α → Except String β} {v : α → β}
    (h : ∀ a ∈ ls, m a = .ok (v a)) : (ls.map m).mapM id = .ok (ls.map v) := by
  induction ls with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.mapM_cons,id,h a (List.mem_cons_self ..),ih
      (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rfl

theorem singles (ls : List α) (m : α → β) :
    (ls.map (fun x => [m x])).flatten = ls.map m := by
  induction ls with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.flatten_cons,ih,List.singleton_append]

structure Ordered (ctx : FoldContext) (labels : List FoldLabel)
    (bs : List (Option Nat)) : Prop where
  buckets : BucketOrder ctx
  size : ctx.manifest.entries.length = ctx.m
  dense : ctx.manifest.entries.map (·.globalIndex) = List.range ctx.m
  unique : (tags ctx).Nodup
  labelsOK : List.Forall₂ (Selects ctx) labels (tags ctx)
  addresses : Addresses ctx.simpleSelectorCols bs ctx.manifest.entries

end Record

#assert_axioms Record.single_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.sequence_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.singles [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
