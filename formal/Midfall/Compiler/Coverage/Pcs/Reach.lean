import Midfall.Compiler.Coverage.Pcs.Kept
import Midfall.Compiler.Coverage.Pcs.Sizing

/-! Each supplied commitment has its own ordinary PCS query, including every lookup helper. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw Allocation.columns_lawful
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {a : PcsQuerySource} {d : Data}

open Allocation
variable {vk : Key} {n i j b : Nat} {cs : Array Nat}
  {m : VerifierMemoryLayout} {v : Halo2VerifyingKey}
  {q : QueryKey} {g : Nat → Allocation.Cell} {ys : List Nat}


variable {p : EcPoint} {ps : List EcPoint} {k : Nat} {z : IntermediateSets}
  {w : VerifierMemoryLayout} {ms : ConstraintSystemMeta} {xs : List TrackedG1}

def supplied (d : Data) : List EcPoint :=
  d.adviceComms ++ d.lookupMComms ++ d.permutationZComms ++ d.lookupHelperComms.flatten ++
    d.lookupZComms ++ d.trashcanComms

def Uses (s : Streams) (d : Data) (p : EcPoint) : Prop :=
  ∃ a ∈ s.pcs, address d (ref s a).1 = some p ∧
    (ref s a).1 ≠ none ∧ (ref s a).1 ≠ some (.instance_ 0 0)

theorem at_chunk (h : s.chunks[i]? = some j) : (i,j) ∈ s.indexed := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
  unfold Streams.indexed
  apply List.mem_iff_getElem.mpr
  refine ⟨i,by simp [hi],?_⟩
  rw [List.getElem_zip,List.getElem_range]

theorem from_chunk (h : s.chunks[i]? = some j) (ha : a ∈ lSources (i,j)) :
    a ∈ s.pcs := by
  have hx : a ∈ (s.indexed.map lSources).flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (at_chunk h),ha⟩
  simp only [pcs,List.mem_append]
  exact .inl (.inl (.inl (.inl (.inr hx))))

theorem adv_ref (h : Initial vk n b cs) (hi : i < (schedule vk b cs).adv) :
    ∃ q ∈ (schedule vk b cs).adviceQ, q.column = i := by
  obtain ⟨q,hq,he⟩ := List.mem_map.mp (h.key.queries.covers i (List.mem_range.mpr hi))
  exact ⟨_,List.mem_map_of_mem hq,he⟩

structure Sizes (s : Streams) (d : Data) : Prop where
  adv : d.adviceComms.length = s.adv
  mult : d.lookupMComms.length = s.chunks.length
  z : d.permutationZComms.length = s.sets
  helper : d.lookupHelperComms.map List.length = s.chunks
  acc : d.lookupZComms.length = s.chunks.length
  trash : d.trashcanComms.length = s.trash

theorem allocated_sizes (s : Streams) (v : Halo2VerifyingKey) (m : VerifierMemoryLayout) :
    Sizes s (result s v m) := by
  constructor <;> simp [result,points,takeIter,helpers]

theorem Sizes.reach (h : Sizes s d) (had : ∀ i, i < s.adv → ∃ q ∈ s.adviceQ, q.column = i)
    (hp : p ∈ supplied d) : Uses s d p := by
  simp only [supplied,List.mem_append,List.mem_flatten] at hp
  rcases hp with ((((ha|hm)|hz)|⟨hs,hhs,hi⟩)|hc)|ht
  · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨q,hq,he⟩ := had i ((List.getElem?_eq_some_iff.mp hi).choose.trans_eq h.adv)
    refine ⟨.advice q,?_,?_,by simp [ref],by simp [ref]⟩
    · simp only [pcs,List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem hq)))))))
    · simpa only [ref,address,he] using hi
  · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hm
    have hx := (List.getElem?_eq_some_iff.mp hi).choose.trans_eq h.mult
    exact ⟨.lookupMultiplicity i,from_chunk (List.getElem?_eq_getElem hx) (by simp [lSources]),
      hi,by simp [ref],by simp [ref]⟩
  · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hz
    have hx := (List.getElem?_eq_some_iff.mp hi).choose.trans_eq h.z
    exact ⟨.permutationZ i .cur,z_mem hx (by simp [zSources]),hi,
      by simp [ref],by simp [ref]⟩
  · obtain ⟨i,hx⟩ := List.mem_iff_getElem?.mp hhs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hi
    have he : s.chunks[i]? = some hs.length := by rw [← h.helper,List.getElem?_map,hx]; rfl
    have ha : PcsQuerySource.lookupHelper i j ∈ lSources (i,hs.length) := by
      simp [lSources,(List.getElem?_eq_some_iff.mp hj).choose]
    exact ⟨_,from_chunk he ha,by simp [ref,address,hx,hj],by simp [ref],by simp [ref]⟩
  · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hc
    have hx := (List.getElem?_eq_some_iff.mp hi).choose.trans_eq h.acc
    exact ⟨.lookupAccumulator i 0,from_chunk (List.getElem?_eq_getElem hx) (by simp [lSources]),
      hi,by simp [ref],by simp [ref]⟩
  · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ht
    have hx := (List.getElem?_eq_some_iff.mp hi).choose.trans_eq h.trash
    exact ⟨.trash i,by simp [pcs,hx],hi,by simp [ref],by simp [ref]⟩

end Pcs


#assert_axioms Pcs.at_chunk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.from_chunk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.adv_ref [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.allocated_sizes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Sizes.reach [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
