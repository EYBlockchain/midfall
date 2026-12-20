import Midfall.Compiler.Coverage.Record.Context

/-! The actual gate visitor and the typed callbacks produce exactly the consecutive sites checked by the fold validator. -/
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


def gateSites (l : Direct.Layout) (gs : Gates) (ids : List QuotientIdentity) (start : Nat) :=
  ((gs.zip ids).zipIdx start).mapM fun ((g,i),j) =>
    Direct.gateSite l g i (l.count - 1 - j)

theorem at_gate {g : Direct.Identity FrR}
    (h : ∃ u v, identityTag chunks idn = .gate u v) :
    Direct.gateSite l g idn (l.count - 1 - j) =
      .ok (statement l.columns l.count ((gateLabel (identityTag chunks idn),g.1),j)) := by
  obtain ⟨u,v,h⟩ := h
  unfold identityTag at h
  cases hs : idn.meta_.source <;> rw [hs] at h <;> try contradiction
  rw [Direct.gateSite,identityTag,hs]
  cases hg : g.1 <;> rfl

theorem at_gates (h : ∀ i ∈ ids, ∃ u v, identityTag chunks i = .gate u v) :
    gateSites l gs ids j =
      .ok (scheduled l.columns l.count j ((ids.map (identityTag chunks)).map gateLabel)
        (gs.map Prod.fst)) := by
  induction ids generalizing gs j with
  | nil => cases gs <;> rfl
  | cons i ids ih =>
    cases gs with
    | nil => rfl
    | cons g gs =>
      rw [gateSites,List.zip_cons_cons,List.zipIdx_cons,List.mapM_cons]
      have hp := at_gate (l:=l) (g:=g) (j:=j) (h i (List.mem_cons_self ..))
      have ht := ih (gs:=gs) (j:=j+1) (fun u hu => h u (List.mem_cons_of_mem _ hu))
      unfold gateSites at ht
      dsimp only
      rw [hp,ht]
      simp only [scheduled,List.map_cons,List.zip_cons_cons,List.zipIdx_cons]
      rfl

theorem gate_tags (h : Sources system a parts) (i : QuotientIdentity)
    (hi : i ∈ parts.gates) :
    ∃ u v, identityTag a.protocol.lookupChunks i = .gate u v := by
  have he := List.mem_map_of_mem (f:=identityTag a.protocol.lookupChunks) hi
  rw [h.gates] at he
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp he
  obtain ⟨k,_,hk⟩ := List.mem_map.mp hp
  exact ⟨_,_,hk.symm⟩

theorem callbacks (h : m = j + labels.length) :
    Callback.sites labels =
      scheduled cols m j labels (List.replicate labels.length none) := by
  induction labels generalizing j with
  | nil => rfl
  | cons la ls ih =>
    rw [List.length_cons] at h
    rw [Callback.sites,ih (j:=j+1) (by omega)]
    unfold scheduled
    rw [List.length_cons,List.replicate_succ,List.zip_cons_cons,List.zipIdx_cons,List.map_cons]
    simp only [statement,destination,show m-1-j = ls.length by omega]

theorem split_sites {ls : List FoldLabel} {bs' : List (Option Nat)}
    (h : labels.length = bs.length) :
    scheduled cols m 0 (labels ++ ls) (bs ++ bs') =
    scheduled cols m 0 labels bs ++ scheduled cols m labels.length ls bs' := by
  rw [scheduled,List.zip_append h,List.zipIdx_append,List.map_append,List.length_zip,
    min_eq_left h.le,Nat.zero_add]
  rfl

end Record

#assert_axioms Record.at_gate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.at_gates [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.gate_tags [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.callbacks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.split_sites [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
