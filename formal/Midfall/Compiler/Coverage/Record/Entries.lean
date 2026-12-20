import Midfall.Compiler.Coverage.Record.Sources
import Midfall.Compiler.Coverage.Record.Check

/-! Relate manifest targets to column positions and bind the actual gate labels in order. -/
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


def destination (cols : List Nat) : Option Nat → FoldBucket
  | none => .main
  | some c => .selector (cols.idxOf c)

abbrev Addresses (cols : List Nat) (bs : List (Option Nat)) (ys : List QuotientIdentityManifestEntry) :=
  List.Forall₂ (fun b e => matchesTarget cols e (destination cols b) = true) bs ys

open Qvm.Selector (name names slot)

theorem entry (hn : cols.Nodup) (he : Direct.entryOf cols idn = .ok e) :
    e.source = idn.meta_.source ∧
    matchesTarget cols e (destination cols (name cols (slot idn))) = true := by
  rw [Direct.entryOf] at he
  cases ht : idn.target with
  | main =>
    rw [ht] at he
    cases he
    exact ⟨rfl,by rw [slot,ht]; rfl⟩
  | selector k =>
    simp only [ht] at he
    cases hk : cols[k]? with
    | none => rw [hk] at he; contradiction
    | some x =>
      rw [hk] at he; cases he
      obtain ⟨hb,rfl⟩ := List.getElem?_eq_some_iff.mp hk
      refine ⟨rfl,?_⟩
      simp only [slot,ht,name,Option.bind_some,hk,matchesTarget,destination,hn.idxOf_getElem,
        List.head?_drop,beq_self_eq_true,Bool.true_and]
      <;> rfl

theorem entries (hn : cols.Nodup) (he : ids.mapM (Direct.entryOf cols) = .ok ys) :
    ys.map (fun e => origin chunks e.source) = ids.map (identityTag chunks) ∧
    Addresses cols (names cols ids) ys := by
  induction ids generalizing ys with
  | nil => cases he; exact ⟨rfl,.nil⟩
  | cons u us ih =>
    rw [List.mapM_cons] at he
    obtain ⟨e,he',h⟩ := Runs.bind.mp he
    obtain ⟨ls,hl,h⟩ := Runs.bind.mp h
    cases h
    obtain ⟨hx,hy⟩ := entry hn he'
    obtain ⟨ht,hb⟩ := ih hl
    exact ⟨by rw [List.map_cons,hx,List.map_cons,ht]; rfl,.cons hy hb⟩

def gateLabel : Tag → FoldLabel
  | .gate u v => .gate u v
  | _ => .trash 0

def visits (sys : ConstraintSystem FrR) (a : ConstraintSystemMeta) :=
  (gateKeys sys.gates.toList).map gateLabel ++ Callback.labels a

theorem gate_labels (gates : List (Gate FrR)) :
    List.Forall₂ (Selects ctx) ((gateKeys gates).map gateLabel) (gateKeys gates) := by
  suffices hh : ∀ t ∈ gateKeys gates, Selects ctx (gateLabel t) t by
    simpa only [List.map_id_fun,id] using
      along (g:=id) (l:=gateKeys gates) (R:=Selects ctx) (f:=gateLabel) hh
  intro t ht
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact gate _ _

theorem Sources.full (h : Sources system a parts) :
    parts.allIdentities.map (identityTag a.protocol.lookupChunks) =
    gateKeys system.gates.toList ++ extraKeys a := by
  simp only [QuotientIdentityParts.allIdentities,List.map_append,h.gates,h.permutation,h.lookup,
    h.trash,extraKeys,List.append_assoc]

end Record

#assert_axioms Record.entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.entries [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.gate_labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.Sources.full [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
