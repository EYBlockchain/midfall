import Midfall.Compiler.Opening.Points

/-!
All decoded group inputs are tied to the transcript, verifying key or
pairing generator. The same facts initialize the target heap and
instantiate the commitment arrays of the native collector.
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

variable {G : Type} {vk : VerifyingKey FrR G} {codec : G1Codec G} {generator : G}
    {tr : Trace G} {a : Algebra G} {inst : Array FrR} {k : Tail G} {es : Direct.Terms r}
    {p : Program} {o : CertOut} {l : Vm.Plan} {b : Bindings} {body : Source.Body}
    {before s : EvmState} {m : Memory} {pub : FrR} {e : Weights.Openings FrR}
variable [Group G]

structure PointFacts (codec : G1Codec G) (generator : G) (vk : VerifyingKey FrR G)
    (tr : Trace G) (a : Algebra G) (l : Vm.Plan) (k : Tail G)
    (e : Weights.Openings FrR) (s : EvmState) : Prop where
  base : pointMemory codec s (header l .g1Base) = generator
  fCom : pointMemory codec s (pn l.memory.fComMptr) = k.fCom
  pi : pointMemory codec s (pn l.memory.piMptr) = k.pi
  fixed : (slots (fixedBase l) vk.fixedCommitments.size).map (pointMemory codec s) =
    vk.fixedCommitments.toList
  sigma : (slots (sigmaBase l vk.fixedCommitments.size) vk.permutation.commitments.size).map
    (pointMemory codec s) = vk.permutation.commitments.toList
  adv : (adviceSlots l).map (pointMemory codec s) = advice tr
  products : (slots (pn l.memory.permZCommsMptrBase) e.sets.length).map
    (pointMemory codec s) = permutations a
  multiplicities : (slots (pn l.memory.lookupMCommsMptrBase) e.lookups.length).map
    (pointMemory codec s) = (lookupComms a).map (·.multiplicities)
  helpers : (slots (pn l.memory.lookupHelperCommsMptrBase) (e.lookups.map (·.helperEvals.size)).sum).map
    (pointMemory codec s) = (lookupComms a).flatMap (·.helperPolys.toList)
  accumulators : (slots (pn l.memory.lookupZCommsMptrBase) e.lookups.length).map
    (pointMemory codec s) = (lookupComms a).map (·.accumulator)
  trash : (slots (pn l.memory.trashcanCommsMptrBase) e.trash.length).map
    (pointMemory codec s) = trashComms a
  limbs : (slots (pn l.memory.quotientLimbCommsMptrBase)
    (readAlgebraQuotientCount Features.solidity vk)).map
    (pointMemory codec s) = a.quotientLimbComs.toList
  seen : Observed codec s (pointInputs vk l e)

theorem point_facts (hc : G1CodecLaws codec)
    (ha : Addresses vk o e) (hn : Counts vk tr a inst e)
    (hd : Lengths tr a o.out.plan e)
    (hv : Live codec generator vk o tr a es k before s) :
    PointFacts codec generator vk tr a o.out.plan k e s := by
  have hp := ha.2.1
  simp only [pointInputs,List.forall_mem_append,List.forall_mem_cons] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb,hf,hp,_⟩,hfixed⟩,hs⟩,had⟩,hz⟩,hm⟩,hh⟩,hac⟩,ht⟩,hl⟩ := hp
  have h₀ := point_read hc hb hv.base
  have h₁ := point_read hc hf hv.fCom
  have h₂ := point_read hc hp hv.pi
  have h₃ := packed_slots hc Array.length_toList.symm hfixed hv.fixed
  have h₄ := packed_slots hc Array.length_toList.symm hs hv.sigma
  have h₅ := packed_advice hc hd had hv.advice
  have h₆ := packed_slots hc hd.products hz hv.products
  have h₇ := packed_slots hc (by rw [List.length_map,hd.lookups]) hm hv.multiplicities
  have h₈ := packed_slots hc (by
    rw [List.length_flatMap,hd.helpers]
    simp) hh hv.helpers
  have h₉ := packed_slots hc (by rw [List.length_map,hd.lookups]) hac hv.accumulators
  have h₁₀ := packed_slots hc hd.trash ht hv.trash
  have h₁₁ := packed_slots hc (hn.limbs.symm.trans Array.length_toList.symm) hl hv.limbs
  refine ⟨h₀,h₁,h₂,h₃.map,h₄.map,h₅.map,h₆.map,h₇.map,h₈.map,h₉.map,h₁₀.map,h₁₁.map,?_⟩
  simp only [Observed,pointInputs,List.forall_mem_append,List.forall_mem_cons]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_,?_,by simp⟩,h₃.seen⟩,h₄.seen⟩,h₅.seen⟩,h₆.seen⟩,
    h₇.seen⟩,h₈.seen⟩,h₉.seen⟩,h₁₀.seen⟩,h₁₁.seen⟩
  · rw [h₀,hv.base]
  · rw [h₁,hv.fCom]
  · rw [h₂,hv.pi]

#assert_axioms point_facts [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
