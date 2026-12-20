import Midfall.Compiler.Opening.MapQueries
import Midfall.Compiler.Opening.Linear
import Midfall.Compiler.Opening.Rebuild

/-!
Restore every collector argument from the token computation. This
includes the query labels and physical commitment identities. The
result is an equality to the native query collector on the actual
trace, without a premise about its success.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Weights (Algebra Trace)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times resultSlot selectorSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open Direct.Structured (Bindings)

open Weights (atTrace)
variable {G : Type} {vk : VerifyingKey FrR G} {codec : G1Codec G} {generator : G}
    {tr : Trace G} {a : Algebra G} {inst : Array FrR} {k : Tail G} {es : Direct.Terms r}
    {p : Program} {o : CertOut} {l : Vm.Plan} {b : Bindings} {body : Source.Body}
    {before s : EvmState} {m : Memory} {pub : FrR} {e : Weights.Openings FrR}
variable [Group G]

theorem PointFacts.key (h : PointFacts codec generator vk tr a l k e s) :
    mapVK (pointMemory codec s) (imageVK vk l) = vk := by
  simp only [mapVK,imageVK,List.map_toArray,h.fixed,h.sigma,Array.toArray_toList]

theorem PointFacts.lookup (h : PointFacts codec generator vk tr a l k e s)
    (hd : Lengths tr a l e) (he : mapOpenings (name m) e = atTrace a) :
    (lookups l e.lookups).toArray.map (mapLookup (pointMemory codec s) (name m)) =
      a.lookupsEvaluated.getD 0 #[] := by
  apply Array.toList_inj.mp
  rw [Array.toList_map,List.toList_toArray]
  refine lookup_rebuild _ _ _ _ _ _ _ (congrArg Weights.Openings.lookups he) ?_ ?_ ?_ ?_
  · simpa only [lookupComms,List.map_map,Function.comp_def] using hd.helpers
  · simpa only [lookupComms,List.map_map,Function.comp_def] using h.multiplicities
  · simpa only [lookupComms,List.flatMap_map] using h.helpers
  · simpa only [lookupComms,List.map_map,Function.comp_def] using h.accumulators

theorem PointFacts.trash_array (h : PointFacts codec generator vk tr a l k e s)
    (he : mapOpenings (name m) e = atTrace a) :
    (trashImages l e.trash).toArray.map (mapTrash (pointMemory codec s) (name m)) =
      a.trashcansEvaluated.getD 0 #[] := by
  apply Array.toList_inj.mp
  rw [Array.toList_map,List.toList_toArray]
  exact trash_rebuild _ _ l _ _ (congrArg Weights.Openings.trash he) h.trash

theorem restore_for (ha : Addresses vk o e) (hn : Counts vk tr a inst e)
    (hp : PointFacts codec generator vk tr a o.out.plan k e s)
    {u : Rename G} (hx : u.x = a.x) (hpt : u.point = pointMemory codec s)
    (hev : u.eval = name m)
    (he : mapOpenings (name m) e = atTrace a) :
    (u.collector (image vk o.out.plan e)).queries =
      Verifier.collectQueries a.nbCommitted vk a.x #[#[1]] tr.adviceCommitments
        a.instanceEvals a.adviceEvals a.permutationsEvaluated a.lookupsEvaluated
        a.trashcansEvaluated a.fixedEvals a.permutationsCommon
        (u.query (linearImage o.out.plan)) := by
  have hl := hp.lookup (hn.lengths ha he) he
  have ht := hp.trash_array he
  have hi := congrArg Weights.Openings.inst he
  have ha' := congrArg Weights.Openings.advice he
  have hf := congrArg Weights.Openings.fixed he
  have hs' := congrArg Weights.Openings.sigma he
  have hsets := congrArg Weights.Openings.sets he
  have hprod := hp.products
  have hadv := hp.adv
  obtain ⟨ac,hac,_⟩ := hn.adv
  obtain ⟨_,hr⟩ := hn.rows
  obtain ⟨ie,hie⟩ := hr.inst
  obtain ⟨ae,hae⟩ := hr.adv
  obtain ⟨pe,hpe,_⟩ := hr.perm
  obtain ⟨le,hle,_⟩ := hr.lookup
  obtain ⟨te,hte,_⟩ := hr.trash
  simp [atTrace,mapOpenings,hie,hae,hpe] at hi ha' hf hs' hsets
  simp [advice,hac] at hadv
  simp [permutations,hpe] at hprod
  simp [hle] at hl
  simp [hte] at ht
  have h₀ : pointMemory codec s 0 = 1 := rfl
  simp only [Collector.queries,Rename.collector,image,hpt,hev,Rename.scale,hx,mul_one,hp.key,
    hr.committed,hac,hie,hae,hpe,hle,hte,hl,ht,mapPerm,List.map_toArray,hadv,hi,ha',hf,hs',
    hsets,hprod,Array.toArray_toList]
  simp [h₀]

theorem restore_queries (ha : Addresses vk o e) (hn : Counts vk tr a inst e)
    (hp : PointFacts codec generator vk tr a o.out.plan k e s)
    (hs : ScalarFacts m vk o tr a es k)
    (he : mapOpenings (name m) e = atTrace a) :
    let u := rename ⟨codec,m,pointMemory codec s⟩ vk o a.x
    (u.collector (image vk o.out.plan e)).queries =
      Verifier.collectQueries a.nbCommitted vk a.x #[#[1]] tr.adviceCommitments
        a.instanceEvals a.adviceEvals a.permutationsEvaluated a.lookupsEvaluated
        a.trashcansEvaluated a.fixedEvals a.permutationsCommon
        (Fold.linearQuery vk.fixedCommitments a.quotientLimbComs a.x tr.y a.xn
          a.splittingFactor es.toList o.out.plan.sortedSimple) := by
  rw [← linear_query ha hn hp hs]
  exact restore_for ha hn hp rfl rfl rfl he

theorem collector_success {qs : Array (Query Nat)}
    (h : (image vk o.out.plan e).queries = .ok qs)
    (ha : Addresses vk o e) (hn : Counts vk tr a inst e)
    (hp : PointFacts codec generator vk tr a o.out.plan k e s)
    (hs : ScalarFacts m vk o tr a es k)
    (he : mapOpenings (name m) e = atTrace a) :
    let u := rename ⟨codec,m,pointMemory codec s⟩ vk o a.x
    Verifier.collectQueries a.nbCommitted vk a.x #[#[1]] tr.adviceCommitments
        a.instanceEvals a.adviceEvals a.permutationsEvaluated a.lookupsEvaluated
        a.trashcansEvaluated a.fixedEvals a.permutationsCommon
        (Fold.linearQuery vk.fixedCommitments a.quotientLimbComs a.x tr.y a.xn
          a.splittingFactor es.toList o.out.plan.sortedSimple) = .ok (qs.map u.query) :=
  (restore_queries ha hn hp hs he).symm.trans (Rename.queries rfl h)

#assert_axioms collector_success [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
