import Midfall.Compiler.Coverage.Vm.Visit

/-! Evidence for why the original diagnostic precondition cannot be inferred from the public language. Changing only constraint labels preserves every independent C0 key check, both input profiles, and the verifier key's field digest. Erasing them forces the old lowering to reject every otherwise eligible nonempty stream. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Diagnostics


abbrev Labels := Gate FrR → Array String

def set (labels : Labels) (g : Gate FrR) : Gate FrR := {g with constraintNames := labels g}

def renamed (labels : Labels) (s : ConstraintSystem FrR) :=
  {s with gates := s.gates.map (set labels)}

def key (labels : Labels) (v : Key) : Key := {v with cs := renamed labels v.cs}

def erased : Labels := fun _ => #[]

def corrected : Labels := fun g => (gate g).constraintNames

variable {v : Key} {n b k : Nat} {s : ConstraintSystem FrR}
  {q : DeciderRequest.Input} {t : Decider.Target}
  {x : Release.Pinned.Request} {c : Codegen.Target}

theorem corrected_key (v : Key) : (key corrected v).cs = cs v.cs := rfl

theorem digest (l : Labels) (v : Key) : (key l v).transcriptRepr = v.transcriptRepr := rfl

theorem names_degree (l : Labels) (s : ConstraintSystem FrR) :
    (renamed l s).degree = s.degree := by
  simp only [ConstraintSystem.degree,renamed,← Array.foldl_toList,Array.toList_map,List.foldl_map]
  rfl

theorem domain (l : Labels) (h : Domain v) : Domain (key l v) := by
  have hw := h.wf
  refine ⟨h.k,?_,h.order,h.inverse,h.bary⟩
  exact ⟨(names_degree l v.cs).trans hw.csDegreeMatches,hw.chunkLenPositive,hw.domainConsistent,
    hw.permutationCommitmentsMatch,hw.fixedCommitmentsMatch,hw.singlePhase,
    hw.committedInstancesOn,hw.advicePhaseTotal,hw.challengePhaseTotal,hw.lookupChunkable,
    hw.fixedSelectorBound,hw.fixedQueriesBound,hw.simpleSelectorQueriesBound,
    hw.instanceRotZero,hw.instanceQueriesBound,hw.advicePhaseColumnOrder⟩

theorem same_polys (l : Labels) (s : ConstraintSystem FrR) :
    ((renamed l s).gates.toList.flatMap fun g => g.polys.toList) =
      (s.gates.toList.flatMap fun g => g.polys.toList) := by
  rw [renamed,Array.toList_map,List.flatMap_map]
  rfl

theorem same_terms (l : Labels) (s : ConstraintSystem FrR) :
    expressions (renamed l s) = expressions s := by
  rw [expressions,same_polys]
  rfl

theorem same_blind (l : Labels) (s : ConstraintSystem FrR) :
    blindCount (renamed l s) = blindCount s := by
  rw [blindCount,ConstraintSystem.blindingFactors,names_degree]
  rfl

theorem queries (l : Labels) (h : Queries s) : Queries (renamed l s) := by
  refine ⟨h.advice,h.two,h.single,h.noChallenges,h.inputs,h.inst,h.bounds,h.covers,h.unique,
    h.fixed,h.complete,h.separate,h.selectors,h.ordinary,?_,h.permutation,h.distinct⟩
  intro g hg
  rw [renamed,Array.toList_map] at hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact h.targets a ha

theorem terms (l : Labels) (h : Nodes s) : Nodes (renamed l s) := by
  rw [Nodes,same_terms]
  intro e he
  have ht := h e he
  clear he
  induction e <;> simp only [Term] at ht ⊢ <;> first | exact ht | tauto

theorem dimensions (l : Labels) (h : Dimensions s k n b) : Dimensions (renamed l s) k n b := by
  refine ⟨h.degree,h.advice,h.fixed,?_,?_,?_,?_,h.opened,h.permutation,h.lookups,h.lookupShapes,
    h.trash,h.trashShapes,?_,h.publicSize,h.rotations⟩
  · rw [same_terms]; exact h.totalWeight
  · rw [same_terms]; exact h.depth
  · rw [renamed,Array.size_map]; exact h.gates
  · rw [same_polys]; exact h.equations
  · rw [same_blind]; exact h.blind

theorem circuit (l : Labels) (h : Circuit v n) : Circuit (key l v) n := by
  obtain ⟨b,hd⟩ := h.bounded
  exact ⟨domain l h.domain,queries l h.queries,terms l h.terms,b,dimensions l hd⟩

theorem labels_base (l : Labels) (h : BaseAdvertised c x) :
    BaseAdvertised c {x with key := key l x.key} := by
  exact ⟨circuit l h.circuit,⟨h.setup.full,h.setup.sum,h.setup.equation⟩,h.legal⟩

theorem labels_wide (l : Labels) (h : Advertised t q) :
    Advertised t {q with key := key l q.key} := by
  refine ⟨circuit l h.circuit,?_,h.carried,h.legal⟩
  have hs := h.setup
  rw [Represents] at hs ⊢
  dsimp only
  cases hq : q.setup with
  | none => trivial
  | some a =>
    rcases a with ⟨xs,p⟩
    rw [hq] at hs
    obtain ⟨s,hp,hw⟩ := hs
    exact ⟨s,hp,hw.full,hw.sum,hw.equation⟩

theorem absent (h : Circuit v n) : ¬ lawful (key erased v).cs := by
  intro hl
  obtain ⟨b,hb⟩ := h.bounded
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos hb.equations.1
  obtain ⟨g,hg,hp⟩ := List.mem_flatMap.mp he
  have ha : set erased g ∈ (key erased v).cs.gates.toList := by
    rw [key,renamed,Array.toList_map]
    exact List.mem_map.mpr ⟨_,hg,rfl⟩
  have hk : g.polys.size ≤ 0 := hl _ ha
  have hm := List.length_pos_of_mem hp
  rw [Array.length_toList] at hm
  omega

theorem obstruction (h : Circuit v n) (f : FieldCtx FrR) (a : ConstraintSystemMeta) (d : Data) :
    Circuit (key erased v) n ∧
    (∃ ex, quotientIdentityParts f (key erased v).cs a d = .error ex) ∧
    lawful (cs (key erased v).cs) :=
  ⟨circuit erased h,original_rejects (absent h),applied _⟩

end Diagnostics

#assert_axioms Diagnostics.corrected_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.digest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.names_degree [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.domain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.same_polys [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.same_terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.same_blind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.queries [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.dimensions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.circuit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.labels_base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.labels_wide [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.absent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.obstruction [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

