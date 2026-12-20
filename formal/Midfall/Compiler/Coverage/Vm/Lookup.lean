import Midfall.Compiler.Coverage.Vm.Permutation

/-! Total execution of the complete parallel lookup family, including optional common prefixes, scalar and vector chunks, and the final accumulator equation. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Callback

open Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {v : Key} {n b k : Nat} {cs : Array Nat}
  {l : LogupBatchedArgument FrR} {chunk : LogupChunkedArgument FrR}
  {ev : Evaluator FrR} {a : ConstraintSystemMeta} {d : Data} {δ : FrR}

variable {c : ConstraintSystem FrR} {e : Expression FrR} {f : Vm.Frame}
  {m : VerifierMemoryLayout} {x : Halo2VerifyingKey} {q : Column}
  {y z : Expression FrR} {term : FrR}
  {α β γ : Type} {i : Nat} {r₀ : Int}
variable {P : Evaluator FrR → Prop} {t : Evaluator FrR} {x₀ : E FrR α}
  {k₀ : α → E FrR β} {es : List (Expression FrR)} {xs : List α}

theorem max_parallel (h : Initial v n b cs) (m : ConstraintSystemMeta) :
    Total (Context v.cs a d δ) (structuredLookupMaxParallel m) := by
  intro ev he
  obtain ⟨u,hu,_⟩ := parallel h he.cs m
  exact ⟨u,ev,hu,he⟩

theorem shared_rows {g : Array (Array (Expression FrR))} (hr : Reads c a d)
    (hg : ∀ row ∈ g.toList, ∀ y ∈ row.toList, Term c y) (s β m : String) :
    Produces (Context c a d δ) (evRun
      (lookupSharedPrefixFPlusBeta (g.toList.map Array.toList) s β m)) :=
  Produces.run (shared_ok hr (List.forall_mem_map.mpr hg) s β m)

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4096 in
theorem lookup (h : Initial v n b cs) (hs : Sources v.cs a d)
    (ptr : Nat) (f : StructuredFold) (base : Nat) :
    Produces (Context v.cs a d δ) (structuredLookupLoopBlock ptr f base) := by
  rw [structuredLookupLoopBlock]
  refine Produces.empty.bind fun _ => ?_
  apply Produces.observe
  intro st0 h0
  apply Produces.conditional
  · exact fun _ => .pure _
  intro _
  refine (Produces.run (max_parallel h _)).bind fun _ => ?_
  push_lines
  apply Produces.observe
  intro st1 h1
  rw [h1.cs]
  refine Produces.lift h.key.domain.wf.csDegreeMatches ?_
  apply Produces.bind
  · apply Produces.fold
    rintro ⟨arg,i⟩ hx j
    have hl : arg ∈ v.cs.lookups.toList := List.fst_mem_of_mem_zipIdx hx
    obtain ⟨ch,hc,hs'⟩ := chunked h hl
    obtain ⟨hsel,ht,hg⟩ := lookup_terms h.key.terms hl hs'
    refine Produces.lift hc ?_
    apply Produces.observe
    intro st hv
    have hi : i < st.ev.data.lookupEvals.length := by
      rw [hv.data,hs.lookup]
      exact idx hx
    refine Produces.lift (indexed hi _ _) ?_
    push_lines
    apply Produces.bind
    · apply Produces.fold
      rintro ⟨⟨g,e⟩,k⟩ hw r
      have hm : g ∈ ch.inputExpressionChunks.toList :=
        List.of_mem_zip (List.fst_mem_of_mem_zipIdx hw) |>.1
      have hrows := hg g hm
      have hpos : 0 < g.toList.length := by rw [Array.length_toList]; exact (hs'.width g hm).1
      push_lines
      apply Produces.conditional
      · intro _
        push_lines
        exact .pure _
      intro _
      apply Produces.conditional
      · intro _
        refine (Produces.run reset_ok).bind fun _ => ?_
        refine Produces.lift (indexed hpos _ _) ?_
        refine (Produces.run (compress_ok hs.reads (hrows _ (List.getElem_mem _)) _)).bind ?_
        rintro ⟨_,_⟩
        push_lines
        exact .pure _
      intro _
      refine (Produces.run reset_ok).bind fun _ => ?_
      refine (shared_rows hs.reads hrows _ _ _).bind ?_
      intro shared
      lift_lets
      intro tail mid jp
      have hj : ∀ y, Produces (Context v.cs a d δ) (jp y) := by
        intro y
        unfold jp
        push_lines
        apply Produces.conditional
        all_goals
          intro _
          push_lines
          apply Produces.conditional
          all_goals intro _; push_lines; exact .pure _
      split
      · exact (Produces.lines _).bind hj
      · apply Produces.bind
        · apply Produces.map
          rintro ⟨row,i⟩ hx
          have hr : row ∈ g.toList := List.fst_mem_of_mem_zipIdx hx
          refine (Produces.run (compress_ok hs.reads (hrows row hr) _)).bind ?_
          rintro ⟨_,_⟩
          push_lines
          exact Produces.line _
        intro _
        exact hj ()
    intro j'
    push_lines
    lift_lets
    intro jp
    have hj : ∀ y, Produces (Context v.cs a d δ) (jp y) := by
      intro y
      unfold jp
      refine (Produces.run reset_ok).bind fun _ => ?_
      refine (Produces.run (evaluate_ok hs.reads hsel)).bind ?_
      rintro ⟨_,_⟩
      push_lines
      refine (Produces.run (compress_ok hs.reads ht _)).bind ?_
      rintro ⟨_,_⟩
      push_lines
      exact .pure _
    split
    · exact (Produces.pure _).bind hj
    · push_lines
      exact (Produces.pure _).bind hj
  intro _
  push_lines
  exact Produces.observe fun _ _ => .pure _

end Callback

end Qvm

#assert_axioms Qvm.Callback.max_parallel [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.shared_rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.lookup [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

