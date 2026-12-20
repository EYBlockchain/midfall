import Midfall.Compiler.Opening.Tokens

/-!
Decoding point cells recovers the individual native commitments. The
scatter uses the advice permutation from the generated layout. Lookup
helper counts come from the reader, including possible empty rows.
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

abbrev advice (tr : Trace G) := (tr.adviceCommitments.getD 0 #[]).toList

structure Lengths (tr : Trace G) (a : Algebra G) (l : Vm.Plan) (e : Weights.Openings FrR) :
    Prop where
  advice : l.meta_.adviceIndices.length = (Opening.advice tr).length
  products : e.sets.length = (permutations a).length
  lookups : e.lookups.length = (lookupComms a).length
  helpers : e.lookups.map (·.helperEvals.size) = (lookupComms a).map (·.helperPolys.size)
  trash : e.trash.length = (trashComms a).length

theorem Counts.lengths (h : Counts vk tr a inst e) (ha : Addresses vk o e)
    (he : mapOpenings (name m) e = Weights.atTrace a) :
    Lengths tr a o.out.plan e := by
  obtain ⟨ac,hac,hs⟩ := h.adv
  obtain ⟨_,hr⟩ := h.rows
  obtain ⟨pe,hp,hpn⟩ := hr.perm
  obtain ⟨le,hl,_,hh⟩ := hr.lookup
  obtain ⟨te,ht,_⟩ := hr.trash
  have hep := congrArg Weights.Openings.sets he
  have hel := congrArg Weights.Openings.lookups he
  have het := congrArg Weights.Openings.trash he
  constructor
  · rw [ha.2.2.1,advice,hac]
    simp [hs]
  · rw [h.products]
    simpa [mapOpenings,Weights.atTrace,hp,hpn] using congrArg List.length hep
  · simpa [mapOpenings,Weights.atTrace,hl,lookupComms] using congrArg List.length hel
  · have hu := congrArg (List.map fun t => t.helperEvals.size) hel
    simp [mapOpenings,Weights.atTrace,hl,mapEvals,Function.comp_def] at hu
    rw [hu,lookupComms,hl]
    simp only [List.map_map]
    apply List.map_congr_left
    intro ev hv
    exact hh ev hv
  · simpa [mapOpenings,Weights.atTrace,ht,trashComms] using congrArg List.length het

variable [Group G]

def Observed (codec : G1Codec G) (s : EvmState) (qs : List Nat) : Prop :=
  ∀ q ∈ qs, bytesAt s q 128 = codec.toEip (pointMemory codec s q)

structure Packed (codec : G1Codec G) (s : EvmState) (qs : List Nat) (xs : List G) : Prop where
  map : qs.map (pointMemory codec s) = xs
  seen : Observed codec s qs

theorem packed (hc : G1CodecLaws codec) {qs : List Nat} {xs : List G}
    (hn : qs.length = xs.length) (hp : ∀ q ∈ qs, 0 < q)
    (h : ∀ (i : Nat) q Q, qs[i]? = some q → xs[i]? = some Q → bytesAt s q 128 = codec.toEip Q) :
    Packed codec s qs xs := by
  have hq (i : Nat) (hi : i < qs.length) (hj : i < xs.length) :
      bytesAt s qs[i] 128 = codec.toEip xs[i] :=
    h _ _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
  constructor
  · apply List.ext_getElem
    · rw [List.length_map,hn]
    · intro i hi hj
      rw [List.getElem_map]
      exact point_read hc (hp _ (List.getElem_mem _)) (hq i _ hj)
  · intro q hm
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
    have hv := hq i hi (hn ▸ hi)
    rw [point_read hc (hp _ (List.getElem_mem _)) hv,hv]

theorem packed_slots (hc : G1CodecLaws codec) {p n : Nat} {xs : List G}
    (hn : n = xs.length) (hp : ∀ q ∈ slots p n, 0 < q) (h : g1Stored codec s p xs) :
    Packed codec s (slots p n) xs := by
  apply packed hc (by simp [slots,hn]) hp
  intro i q Q hi hx
  have hb : i < n := by
    obtain ⟨hl,_⟩ := List.getElem?_eq_some_iff.mp hi
    simpa [slots] using hl
  rw [slots,List.getElem?_map,List.getElem?_range hb,Option.map_some] at hi
  cases hi
  exact h i Q hx

theorem packed_advice (hc : G1CodecLaws codec) (hd : Lengths tr a l e)
    (hp : ∀ q ∈ adviceSlots l, 0 < q) (h : g1Advice codec s l tr) :
    Packed codec s (adviceSlots l) (advice tr) := by
  apply packed hc (by rw [adviceSlots,List.length_map,hd.advice]) hp
  intro i q Q hi hx
  rw [adviceSlots,List.getElem?_map] at hi
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hi
  rw [advice,Array.getElem?_toList] at hx
  exact h i j Q hj hx

#assert_axioms Counts.lengths [propext, Classical.choice, Quot.sound] native []
#assert_axioms packed_slots [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
