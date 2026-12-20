import Midfall.Compiler.Coverage.Vm.Family
import Midfall.Compiler.Coverage.Pcs.Presence

/-! Every indexed read in the three native family emitters resolves to an allocated record. These facts refer to the original circuit, independently of diagnostic label completion. -/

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

structure Sources (c : ConstraintSystem FrR) (a : ConstraintSystemMeta) (d : Data) : Prop where
  reads : Reads c a d
  perm : a.permutationColumns = c.permutation.columns.toList
  sigma : ∀ q ∈ a.permutationColumns, ∃ w, hashMapGet d.permutationEvals q = some w
  lookup : d.lookupEvals.length = c.lookups.toList.length
  trash : d.trashcanEvals.length = c.trashcans.toList.length

attribute [local instance] Allocation.columns_lawful

theorem get_sigma {ys : List (Column × α)} (hq : q ∈ ys.map Prod.fst) :
    ∃ w, hashMapGet ys q = some w := by
  obtain ⟨y,hy,hh⟩ := List.mem_map.mp hq
  have hf : (ys.find? fun y => y.1 == q).isSome = true :=
    List.find?_isSome.mpr ⟨y,hy,beq_iff_eq.mpr hh⟩
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hf
  exact ⟨z.2,by rw [hashMapGet,hz]; rfl⟩

theorem sources (h : Initial v n b cs) (x : Halo2VerifyingKey)
    (m : VerifierMemoryLayout) (k : Nat) :
    Sources v.cs (input (schedule v b cs) x m k).meta_ (input (schedule v b cs) x m k).data := by
  let s := schedule v b cs
  let d := Allocation.result s x m
  refine ⟨reads h x m k,rfl,?_,?_,?_⟩
  · intro q hq
    have hd : d.permutationEvals.map Prod.fst = s.columns := Allocation.domain ..
    exact get_sigma (ys := d.permutationEvals) (hd.symm ▸ hq)
  · have hl : d.lookupEvals.map (fun t => t.2.1.length) = cs.toList := Pcs.l_widths ..
    change d.lookupEvals.length = _
    rw [← List.length_map (f := fun t : Allocation.LookupResult => t.2.1.length),hl,
      Array.length_toList,Array.length_toList,h.length]
  · change (Allocation.tPart s (Allocation.cells m)).length = _
    rw [Allocation.tPart,Allocation.span,List.length_map,List.length_range,Array.length_toList]
    rfl

theorem idx {xs : List α} {y : α} (h : (y,i) ∈ xs.zipIdx) : i < xs.length := by
  simpa only [Nat.zero_add] using (List.mem_zipIdx h).2.1

theorem indexed {xs : List α} (h : i < xs.length) (line : Nat) (msg : String) :
    atQ xs i line msg = .ok xs[i] := LoweringV3.listGetMut_eq_ok _ _ _ h

theorem trash_terms {q : TrashArgument FrR} (ht : Nodes c) (hq : q ∈ c.trashcans.toList) :
    Term c q.selector ∧ ∀ e ∈ q.constraintExpressions.toList, Term c e := by
  have h : ∀ e ∈ q.selector :: q.constraintExpressions.toList, Term c e :=
    fun e he => ht _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,hq,he⟩))
  exact List.forall_mem_cons.mp h

theorem lookup_terms (ht : Nodes c) (hl : l ∈ c.lookups.toList) (hs : Chunked l chunk) :
    Term c chunk.selector ∧ (∀ e ∈ chunk.tableExpressions.toList, Term c e) ∧
      ∀ g ∈ chunk.inputExpressionChunks.toList, ∀ row ∈ g.toList, ∀ e ∈ row.toList, Term c e := by
  have h : ∀ e ∈ (l.selector :: l.tableExpressions.toList) ++
      l.inputExpressions.toList.flatMap Array.toList, Term c e :=
    fun e he => ht _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨l,hl,he⟩)))
  rw [List.forall_mem_append,List.forall_mem_cons] at h
  rw [hs.selector,hs.table]
  exact ⟨h.1.1,h.1.2,fun g hg row hr e he =>
    h.2 e (List.mem_flatMap.mpr ⟨row,(hs.groups g hg).rows hr,he⟩)⟩

end Callback

end Qvm

#assert_axioms Qvm.Callback.get_sigma [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.sources [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.idx [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.indexed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.trash_terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.lookup_terms [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

