import Midfall.Compiler.Coverage.Record.Distinct
import Midfall.Compiler.Coverage.Vm.Identity
import Midfall.Compiler.Coverage.Vm.Visit

/-! Recover the gate and family labels from the actual descriptor traversal. The statement also covers padded diagnostic names. -/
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


def gateName (x : GateComputation FrR) := Tag.gate x.gateIndex x.polynomialIndex

theorem visited {ev ev' : QuotientEvaluator.Evaluator FrR} {items : List (GateComputation FrR)}
    (h : evRunOn gateComputationsTagged ev = .ok (items,ev')) :
    items.map gateName = gateKeys ev.cs.gates.toList := by
  rw [evRunOn,gateComputationsTagged] at h
  obtain ⟨st,u,hst,h⟩ := Diagnostics.bind h
  cases hst
  obtain ⟨per,w,hp,h⟩ := Diagnostics.bind h
  cases h
  have outer := Diagnostics.visited (fun _ => True) (List.map gateName)
    (fun p : Gate FrR × Nat => (List.range p.1.polys.size).map (Tag.gate p.2)) hp (by
      rintro ⟨g,j⟩ bs s t h
      have inner := Diagnostics.visited (fun _ => True) gateName
        (fun p : Expression FrR × Nat => Tag.gate j p.2) h (by
          rintro ⟨e,i⟩ b s t h
          obtain ⟨⟨ls,v⟩,u,_,h⟩ := Diagnostics.bind h
          obtain ⟨name,w,hs,h⟩ := Diagnostics.bind h
          cases h
          exact ⟨trivial,rfl⟩)
      refine ⟨trivial,inner.2.trans ?_⟩
      change (g.polynomials.toList.zipIdx.map ((Tag.gate j) ∘ Prod.snd)) = _
      rw [← List.map_map,List.zipIdx_map_snd,List.range_eq_range']
      simp only [Gate.polynomials,Array.length_toList])
  rw [List.map_flatten,outer.2]; rfl

def identityTag (ks : List Nat) (q : QuotientIdentity) := origin ks q.meta_.source

structure Sources (system : ConstraintSystem FrR) (a : ConstraintSystemMeta)
    (parts : QuotientIdentityParts) : Prop where
  gates : parts.gates.map (identityTag a.protocol.lookupChunks) = gateKeys system.gates.toList
  permutation : parts.permutation.map (identityTag a.protocol.lookupChunks) =
    (List.range a.protocol.quotient.permutation).map Tag.permutation
  lookup : parts.lookup.map (identityTag a.protocol.lookupChunks) =
    lookupKeys a.protocol.lookupChunks
  trash : parts.trash.map (identityTag a.protocol.lookupChunks) =
    (List.range a.protocol.quotient.trash).map Tag.trash

open Qvm.Trace (project)

theorem sources (hp : Descriptor.parts f₀ system a d = .ok parts) : Sources system a parts := by
  unfold Descriptor.parts at hp
  obtain ⟨⟨items,u⟩,hi,hp⟩ := Runs.bind.mp hp
  obtain ⟨exprs,he,hp⟩ := Runs.bind.mp hp
  split at hp
  case isFalse => contradiction
  rename_i hlen
  obtain ⟨gs,hg,hp⟩ := Runs.bind.mp hp
  obtain ⟨ps,hp',hp⟩ := Runs.bind.mp hp
  obtain ⟨ls,hl,hp⟩ := Runs.bind.mp hp
  obtain ⟨ts,ht,hp⟩ := Runs.bind.mp hp
  dsimp only at hp
  split at hp
  case isFalse => contradiction
  split at hp
  case isFalse => contradiction
  split at hp
  case isFalse => contradiction
  split at hp
  case isFalse => contradiction
  cases hp
  let out := identityTag a.protocol.lookupChunks
  have hgate := project out (fun x => gateName x.1.1) hg (by
    rintro ⟨⟨it,expr⟩,j⟩ q e
    dsimp only at e
    split at e <;> obtain ⟨_,_,e⟩ := Runs.bind.mp e <;> cases e <;> rfl)
  constructor
  · have hh := congrArg (List.map (fun p : GateComputation FrR × QuotientExpr => gateName p.1))
      (List.zipIdx_map_fst 0 (items.zip exprs))
    have hx := congrArg (List.map gateName) (List.map_fst_zip (eq_of_beq hlen).le)
    simp only [List.map_map,Function.comp_def] at hh hx
    exact hgate.trans (hh.trans (hx.trans (visited hi)))
  · refine (project out (fun p => Tag.permutation p.2) hp' (by
        rintro ⟨_,_⟩ q e; cases e; rfl)).trans ?_
    change (List.range a.protocol.quotient.permutation).zipIdx.map (Tag.permutation ∘ Prod.snd) = _
    rw [← List.map_map (f:=Prod.snd) (g:=Tag.permutation),List.zipIdx_map_snd,
      List.length_range,List.range_eq_range']
  · refine (project out (fun p => Tag.lookup p.1 (lookupPosition a.protocol.lookupChunks p.2))
      hl (by rintro ⟨_,_⟩ q e; cases e; rfl)).trans (origins _)
  · refine (project out (fun p => Tag.trash p.2) ht (by
        rintro ⟨_,_⟩ q e; cases e; rfl)).trans ?_
    change (List.range a.protocol.quotient.trash).zipIdx.map (Tag.trash ∘ Prod.snd) = _
    rw [← List.map_map (f:=Prod.snd) (g:=Tag.trash),List.zipIdx_map_snd,
      List.length_range,List.range_eq_range']

end Record

#assert_axioms Record.visited [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.sources [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
