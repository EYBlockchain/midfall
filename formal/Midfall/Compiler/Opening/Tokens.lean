import Midfall.Compiler.Opening.Counts

/-!
Reading scalar address tokens yields precisely the verifier's complete
evaluation records, including public instances and simple selectors.
The argument uses the exact serialized order and the shape of every
variable-length record, with no assumption of distinct scalar values.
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

open Weights (Openings atTrace stream selectors publicEntries shape restrict_map setWords
  lookupWords evaluations spills publicValue memory)

variable {G : Type} {vk : VerifyingKey FrR G} {codec : G1Codec G} {generator : G}
    {tr : Trace G} {a : Algebra G} {inst : Array FrR} {k : Tail G} {es : Direct.Terms r}
    {p : Program} {o : CertOut} {l : Vm.Plan} {b : Bindings} {body : Source.Body}
    {before s : EvmState} {m : Memory} {pub : FrR} {e : Weights.Openings FrR}

def mapOpenings (f : FrR → FrR) (v : Openings FrR) : Openings FrR where
  inst := v.inst.map f
  advice := v.advice.map f
  fixed := v.fixed.map f
  sigma := v.sigma.map f
  sets := v.sets.map (mapSet f)
  lookups := v.lookups.map (mapEvals f)
  trash := v.trash.map fun z => ⟨f z.trashEval⟩

private theorem opt_map (f : FrR → FrR) (v : Option FrR) :
    (v.map f).toList = v.toList.map f := by cases v <;> rfl

theorem shape_tokens (f : FrR → FrR) (v : Openings FrR) :
    shape (mapOpenings f v) = shape v := by
  simp [shape,mapOpenings,Function.comp_def,setWords,mapSet,opt_map,lookupWords,mapEvals]

theorem stream_tokens (f : FrR → FrR) (cs : ConstraintSystem FrR) (v : Openings FrR) :
    stream cs (mapOpenings f v) = (stream cs v).map f := by
  simp [stream,mapOpenings,restrict_map,List.map_flatMap,List.flatMap_map,Function.comp_def,
    setWords,mapSet,opt_map,lookupWords,mapEvals]

theorem spills_tokens (ha : Addresses vk o e) (hm : ScalarMemory m s pub k) :
    ((spills vk o.out.plan).map (Nat.cast : Nat → FrR)).map (name m) =
      ((spills vk o.out.plan).map Direct.Structured.load).map (Term.eval (memory s)) := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro p hp
  obtain ⟨hq,hb⟩ := ha.1 p (List.mem_append_right _ hp)
  rw [Function.comp_apply,name_cast m (by omega) hb,hm.ordinary p hq]
  rfl

theorem tokens (ha : Addresses vk o e) (hc : Counts vk tr a inst e)
    (hs : Weights.stored s (pn o.out.plan.memory.reversedEvalsMptr) (evaluations vk a))
    (hm : ScalarMemory m s (publicValue vk a.x a.xn inst) k) :
    mapOpenings (name m) e = atTrace a := by
  symm
  refine Weights.stream_inj vk.cs hc.read.instWidth hc.read.fixedWidth
    (hc.shape.trans (shape_tokens _ _).symm) ?_ ?_ ?_
  · rw [stream_tokens,ha.2.2.2.2.1,spills_tokens ha hm]
    exact (Weights.block_read hs hc.count.symm).symm
  · rw [hc.read.publicValues,publicEntries,mapOpenings]
    dsimp only
    rw [restrict_map]
    change _ = (publicEntries vk.cs e).map _
    rw [ha.2.2.2.2.2.2,List.map_replicate,hm.two]
  · rw [hc.read.simple,selectors,mapOpenings]
    dsimp only
    rw [restrict_map]
    change _ = (selectors vk.cs e).map _
    rw [ha.2.2.2.2.2.1,List.map_replicate,hm.one]

theorem spill_canonical (hc : Counts vk tr a inst e)
    (hs : Weights.stored s (pn l.memory.reversedEvalsMptr) (evaluations vk a))
    {q : Nat} (hq : q ∈ spills vk l) :
    ∃ y : FrR, Direct.heap s q = frWord y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  have hi' : i < (evaluations vk a).length := hc.count.symm ▸ List.mem_range.mp hi
  exact ⟨_,hs i _ (List.getElem?_eq_getElem hi')⟩

theorem scalar_stored (hc : Counts vk tr a inst e)
    (hv : Live codec generator vk o tr a es k before s) :
    ∀ q ∈ scalarInputs vk o, ∃ y : FrR, Direct.heap s q = frWord y := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨_,hv.x⟩
      · exact ⟨_,hv.omega⟩
      · exact ⟨_,hv.omegaInv⟩
      · exact ⟨_,hv.x1⟩
      · exact ⟨_,hv.x2⟩
      · exact ⟨_,hv.x3⟩
      · exact ⟨_,hv.x4⟩
      · exact ⟨_,hv.quotient.split⟩
      · exact ⟨_,hv.quotient.factor⟩
      · exact ⟨_,hv.quotient.scalar⟩
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact ⟨_,hv.quotient.coefficient j hj⟩
  · exact spill_canonical hc hv.evaluations hq

#assert_axioms tokens [propext, Classical.choice, Quot.sound] native []
#assert_axioms scalar_stored [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
