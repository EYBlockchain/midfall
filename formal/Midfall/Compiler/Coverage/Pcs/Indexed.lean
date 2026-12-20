import Midfall.Compiler.Coverage.Pcs.Place

/-! Every raw intermediate set is populated, rectangular and bounded by the query count. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
variable {α β : Type} {xs : List α} {ys : List β}
  {a : α} {b : β} {i n : Nat} {qs : List Query}
  {pts : List Int} {rs : List Row} {t : Index}
  {s : IntermediateSets} {c : CommitmentEntry}

attribute [local instance] ecTest ecLaw

structure Indexed (n : Nat) (s : IntermediateSets) : Prop where
  size : s.commitments.length ≤ n
  width : s.pointSets.length ≤ n
  rows : ∀ r ∈ s.pointSets, 0 < r.length ∧ r.length ≤ n
  aligned : ∀ c ∈ s.commitments, ∃ r, s.pointSets[c.setIndex]? = some r ∧ c.evals.length = r.length
  filled : ∀ i, i < s.pointSets.length → ∃ c ∈ s.commitments, c.setIndex = i

theorem Indexed.bounded (h : Indexed n s) : Bounded s := by
  intro c hc
  obtain ⟨_,he,_⟩ := h.aligned c hc
  exact (List.getElem?_eq_some_iff.mp he).choose

theorem key_size (h : Unique qs) {a : Row} (ha : a ∈ rows qs) :
    0 < (key a).length ∧ (key a).length ≤ qs.length := by
  have hv := fits h
  constructor
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,hc⟩ := List.mem_map.mp ((first_mem c _).mp hc)
    have hx : q ∈ onKey qs c := onKey_mem.mpr ⟨hq,hc⟩
    have hm : pos (rot qs) q.rotation ∈ (row qs c).2.1 :=
      List.mem_map.mpr ⟨q,hx,rfl⟩
    exact List.length_pos_of_mem ((tree_mem _ _).mpr hm)
  · have ht : (key a).Nodup :=
      (Midfall.LoweringV3.btreeSetFromList_pairwise_lt_of_nodup _ (hv.distinct a ha)).imp
        (fun hi => Nat.ne_of_lt hi)
    have hu : key a ⊆ List.range (firsts (rot qs)).length :=
      fun _ hi => List.mem_range.mpr (hv.bounded a ha _ ((tree_mem _ _).mp hi))
    have hx := ht.length_le_of_subset hu
    rw [List.length_range] at hx
    exact hx.trans ((first_le _).trans (by simp [rot]))

theorem entry_width (h : Fits rs pts) {r : Row} (he : r ∈ rs) :
    ∃ c, entry (build rs) r = .ok c ∧
      (key r,c.setIndex) ∈ build rs ∧ c.evals.length = (key r).length := by
  obtain ⟨hg,_,hc⟩ := table (t := []) rs ⟨by simp⟩ h.bounded
  have hi : key r ∈ (build rs).map Prod.fst := (hc _).mpr (.inl (List.mem_map_of_mem he))
  obtain ⟨⟨ix,j⟩,hj,hk⟩ := List.mem_map.mp hi
  change ix = key r at hk
  subst ix
  have hn := (catalog rs).one hj
  obtain ⟨a,ev,ha,hv,hl⟩ := aligned _ _ (h.sizes r he) (h.distinct r he)
  rcases r with ⟨c,is,vs⟩
  refine ⟨⟨j,c,ev⟩,?_,hj,hl⟩
  simp only [key] at hn
  simp only [entry,hn]
  exact consume (v := j) rfl (consume ha (consume hv rfl))

theorem indexed (h : Unique qs) :
    ∃ s, constructIntermediateSetsImpl qs = .ok s ∧ Indexed qs.length s := by
  let rs := rows qs
  let pts := firsts (rot qs)
  let t := build rs
  have hv := fits h
  obtain ⟨hg,hl,hm⟩ := table (t := []) rs ⟨by simp⟩ hv.bounded
  obtain ⟨ps,hp,hsize,hget⟩ := corresponding hg (catalog rs)
  have ok (r : Row) (hr : r ∈ rs) : ∃ c, entry t r = .ok c := by
    obtain ⟨c,hc,_⟩ := entry_width hv hr
    exact ⟨c,hc⟩
  obtain ⟨cs,hc,hwidth⟩ := traverse ok
  have hpair := mapped_pairs hc
  have hsmall : rs.length ≤ qs.length := by
    rw [show rs = rows qs from rfl,rows,List.length_map]
    exact (first_le _).trans (by simp [keys])
  have ht : ps.length ≤ qs.length := by rw [hsize]; exact hl.trans (by simpa)
  have witnessed (i : Nat) (hi : i < ps.length) :
      ∃ r ∈ rs, (key r,i) ∈ t := by
    obtain ⟨xs,he⟩ := (catalog rs).all (k := i) (hsize ▸ hi)
    have hx := (hm _).mp (List.mem_map_of_mem (f := Prod.fst) he)
    have hx' : xs ∈ rs.map key := hx.resolve_right (by simp)
    obtain ⟨r,hr,hk⟩ := List.mem_map.mp hx'
    exact ⟨r,hr,by rw [hk]; exact he⟩
  refine ⟨⟨cs,ps⟩,?_,hwidth.le.trans hsmall,ht,?_,?_,?_⟩
  · rw [impl]
    exact consume (first_pass h) (consume hc (consume hp rfl))
  · intro z hz
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hz
    obtain ⟨r,hr,hri⟩ := witnessed i (List.getElem?_eq_some_iff.mp hi).choose
    obtain ⟨y,hrel,hy⟩ := hget _ hri
    have he : y = z := Option.some.inj (hy.symm.trans hi)
    subst z
    rw [← List.Forall₂.length_eq hrel]
    exact key_size h hr
  · intro c hcs
    obtain ⟨r,hr,he⟩ := pair_mem_right hpair hcs
    obtain ⟨c',hc',hn,hl⟩ := entry_width hv hr
    cases Except.ok.inj (hc'.symm.trans he)
    obtain ⟨y,hrel,hy⟩ := hget _ hn
    exact ⟨y,hy,hl.trans (List.Forall₂.length_eq hrel)⟩
  · intro i hi
    obtain ⟨r,hr,hri⟩ := witnessed i hi
    obtain ⟨c,hcs,he⟩ := pair_mem_left hpair hr
    obtain ⟨c',hc',hn,_⟩ := entry_width hv hr
    cases Except.ok.inj (hc'.symm.trans he)
    exact ⟨c,hcs,congrArg Prod.snd (injective_on (catalog rs).primary hn hri rfl)⟩

end Pcs


#assert_axioms Pcs.Indexed.bounded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.key_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.entry_width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.indexed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
