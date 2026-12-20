import Midfall.Compiler.Coverage.Record.Lookup

/-! The protocol keys of all fold sites are pairwise distinct, even when some gates have no polynomials. -/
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



def gateKeys (gates : List (Gate FrR)) :=
  gates.zipIdx.flatMap fun p => (List.range p.1.polys.size).map (Tag.gate p.2)

theorem blocks (xs : List α) (width : α → Nat) (nm : Nat → Nat → Tag)
    (hinj : ∀ i j u v, nm i j = nm u v → i = u ∧ j = v) :
    (xs.zipIdx.flatMap fun p => (List.range (width p.1)).map (nm p.2)).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro p _
    apply List.Nodup.map _ List.nodup_range
    exact fun _ _ he => (hinj _ _ _ _ he).2
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    apply List.disjoint_left.mpr
    intro t ht hv
    obtain ⟨u,_,hu⟩ := List.mem_map.mp ht
    obtain ⟨v,_,hw⟩ := List.mem_map.mp hv
    have := (hinj _ u _ v (hu.trans hw.symm)).1
    simp only [List.getElem_zipIdx,Nat.zero_add] at this
    exact hij.ne this

theorem gates_distinct (gates : List (Gate FrR)) : (gateKeys gates).Nodup :=
  blocks gates (fun g => g.polys.size) Tag.gate fun _ _ _ _ h => Tag.gate.inj h

theorem lookup_distinct (ks : List Nat) : (lookupKeys ks).Nodup :=
  blocks ks (·+2) identifies (by
    intro i j u v he
    simp only [identifies,Tag.lookup.injEq,Option.some.injEq,Prod.mk.injEq] at he
    exact ⟨he.1,he.2.2⟩)

theorem extra_distinct (a : ConstraintSystemMeta) : (extraKeys a).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_,lookup_distinct _,?_⟩,?_,?_⟩
  · exact List.nodup_range.map (fun _ _ h => Tag.permutation.inj h)
  · intro u hu v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact fun h => nomatch h
  · exact List.nodup_range.map (fun _ _ h => Tag.trash.inj h)
  · intro u hu v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    rcases List.mem_append.mp hu with hm|hm
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      exact fun h => nomatch h
    · obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hm
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact fun h => nomatch h

theorem distinct (gates : List (Gate FrR)) (a : ConstraintSystemMeta) :
    (gateKeys gates ++ extraKeys a).Nodup := by
  refine List.nodup_append.mpr ⟨gates_distinct gates,extra_distinct a,?_⟩
  intro u hu v hv
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  rcases List.mem_append.mp hv with hm|hm
  · rcases List.mem_append.mp hm with hn|hn
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hn
      exact fun h => nomatch h
    · obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hn
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
      exact fun h => nomatch h
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact fun h => nomatch h

end Record

#assert_axioms Record.blocks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.gates_distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.lookup_distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.extra_distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.distinct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
