import Midfall.Compiler.Opening.Initialize

/-!
A selector may be allocated but never used to label an identity. The
native collector elides its base. The emitted PCS code reads its actual
slot, whose folded coefficient is proved zero. The native and emitted
MSMs therefore represent the same group element.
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



open Direct.Structured (folded)

def activeCols (o : CertOut) (es : Direct.Terms r) : List Nat :=
  Fold.active (es.toList.map Prod.fst) o.out.plan.sortedSimple

def activeLin (vk : VerifyingKey FrR G) (o : CertOut) (es : Direct.Terms r) : Point :=
  (List.range (readAlgebraQuotientCount Features.solidity vk)).map (limb o) ++
    (activeCols o es).map (selector o.out.plan)

def activeRename (ι : Inputs G) (vk : VerifyingKey FrR G) (o : CertOut) (x : FrR)
    (es : Direct.Terms r) : Rename G :=
  { rename ι vk o x with
    bases := ((activeLin vk o es).map fun e => ι.point e.1).toArray
    scalars := ((activeLin vk o es).map fun e => e.2.eval ι.scalar).toArray
    labels := (List.replicate (readAlgebraQuotientCount Features.solidity vk) CommitmentLabel.noLabel ++
      (activeCols o es).map CommitmentLabel.fixed).toArray }

theorem ScalarFacts.unused (hs : ScalarFacts m vk o tr a es k) {i : Nat}
    (hi : i ∈ o.out.plan.sortedSimple) (hu : some i ∉ Fold.keys (es.toList.map Prod.fst)) :
    (wordAt (selectorSlot o.out.plan i)).eval m = 0 := by
  rw [hs.coeff i hi,folded]
  apply Fold.bucket_of_absent
  rw [Fold.keys_linear]
  exact hu

theorem ScalarFacts.trim (hs : ScalarFacts m vk o tr a es k) :
    Trim m (linPoint vk o) (activeLin vk o es) := by
  apply Trim.prepend
  suffices ∀ cols : List Nat, cols ⊆ o.out.plan.sortedSimple →
      Trim m (cols.map (selector o.out.plan))
        ((Fold.active (es.toList.map Prod.fst) cols).map (selector o.out.plan)) from
    this _ (List.Subset.refl _)
  intro cols hc
  induction cols with
  | nil => exact .nil
  | cons i cols ih =>
    have h := ih (fun _ hi => hc (List.mem_cons_of_mem _ hi))
    rw [List.map_cons,Fold.active,List.filter_cons]
    split
    · exact .keep _ h
    · rename_i hn
      exact .drop (hs.unused (hc List.mem_cons_self)
        (fun hi => hn (decide_eq_true hi))) h

theorem ScalarFacts.active (hs : ScalarFacts m vk o tr a es k) :
    (activeLin vk o es).map (fun e => e.2.eval m) =
      Fold.limbPowers a.xn a.splittingFactor (readAlgebraQuotientCount Features.solidity vk) ++
      Fold.coeffs (Fold.linearizationFold tr.y es.toList).1 (activeCols o es) := by
  rw [activeLin,List.map_append,hs.limbs,List.map_map,Fold.coeffs]
  congr 1
  apply List.map_congr_left
  intro j hj
  exact hs.coeff j (Fold.active_subset _ _ hj)

variable [Group G]

theorem PointFacts.active (hp : PointFacts codec generator vk tr a o.out.plan k e s)
    (ha : Addresses vk o e) (es : Direct.Terms r) :
    (activeLin vk o es).map (fun entry => pointMemory codec s entry.1) =
      a.quotientLimbComs.toList ++ (activeCols o es).map (Fold.fixedAt vk.fixedCommitments) := by
  rw [activeLin,List.map_append]
  congr 1
  · simpa only [slots,limb,List.map_map,Function.comp_def] using hp.limbs
  · rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    exact fixed_read hp.fixed (ha.2.2.2.1 j (Fold.active_subset _ _ hj))

theorem active_query (ha : Addresses vk o e) (hn : Counts vk tr a inst e)
    (hp : PointFacts codec generator vk tr a o.out.plan k e s)
    (hs : ScalarFacts m vk o tr a es k) :
    let u := activeRename ⟨codec,m,pointMemory codec s⟩ vk o a.x es
    u.query (linearImage o.out.plan) =
      Fold.linearQuery vk.fixedCommitments a.quotientLimbComs a.x tr.y a.xn
        a.splittingFactor es.toList (activeCols o es) := by
  simp only [Rename.query,linearImage,activeRename,rename,Rename.scale,mul_one,sourceLabel,
    Rename.ref,hs.result,hp.active ha,hs.active,Fold.linearQuery,hn.limbs]
  rfl

theorem collector_active {qs : Array (Query Nat)}
    (h : (image vk o.out.plan e).queries = .ok qs)
    (ha : Addresses vk o e) (hn : Counts vk tr a inst e)
    (hp : PointFacts codec generator vk tr a o.out.plan k e s)
    (hs : ScalarFacts m vk o tr a es k)
    (he : mapOpenings (name m) e = atTrace a) :
    let u := activeRename ⟨codec,m,pointMemory codec s⟩ vk o a.x es
    Verifier.collectQueries a.nbCommitted vk a.x #[#[1]] tr.adviceCommitments
        a.instanceEvals a.adviceEvals a.permutationsEvaluated a.lookupsEvaluated
        a.trashcansEvaluated a.fixedEvals a.permutationsCommon
        (Fold.linearQuery vk.fixedCommitments a.quotientLimbComs a.x tr.y a.xn
          a.splittingFactor es.toList (activeCols o es)) = .ok (qs.map u.query) := by
  rw [← active_query ha hn hp hs,← restore_for ha hn hp rfl rfl rfl he]
  exact Rename.queries rfl h

variable [PrimeOrderWith G r]

theorem interprets_active (ha : Addresses vk o e)
    (hp : PointFacts codec generator vk tr a o.out.plan k e s)
    (hv : Live codec generator vk o tr a es k before s) (pub : FrR) (p : Program) :
    let ι := p.inputs vk o codec s pub k
    Interprets ι (activeRename ι vk o a.x es) vk o p generator k := by
  let ι := p.inputs vk o codec s pub k
  have hm : ScalarMemory ι.scalar s pub k := full_memory _ _ _ _ _
  have hs := scalar_facts ha hm hv
  have h := interprets ha hp hv pub p
  refine ⟨⟨rfl,h.basis.identity,fun _ => rfl,_,hs.trim,rfl,rfl,?_⟩,h.rotates,h.x1,h.x2,
    h.x3,h.x4,h.n,h.q,h.inverses,h.fCom,h.base,h.pi⟩
  simp [activeRename,activeLin]

#assert_axioms collector_active [propext, Classical.choice, Quot.sound] native []
#assert_axioms interprets_active [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
