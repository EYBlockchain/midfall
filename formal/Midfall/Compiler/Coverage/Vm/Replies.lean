import Midfall.Compiler.Coverage.Vm.Geometry
import Midfall.Compiler.Coverage.SyntaxQvm
import Midfall.Compiler.Coverage.SyntaxNoHelpers

/-! The arithmetic fallback emits whole native callback lists. Their shape satisfies the source and scope validators and excludes every optional helper. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Writes

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Direct (Tree Write)
open Direct.Structured (Bindings Output asTree covered)
open Vm (Term)

open Direct.Structured
open Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {v : Key} {n b a i j d k : Nat} {cs : Array Nat} {B : Bindings}
  {δ : FrR} {s : Streams} {l : Vm.Plan} {O : Output} {x y z : Vm.Term}
  {α β : Type} {xs : List α} {ys : List β}


open Vm.Execution (vkBase ySlot mainSlot resultSlot)
open PlanNew (pn)
open Flow (Origin ofInput pn_offset selBase tmpBase stackBase)
variable {cfg : VerifierMemoryLayoutConfig} {site : Flow.Site}


open Midfall.Generator.QuotientFold

theorem Suitable.guards_ok (h : Suitable l B O) (hs : Storage l B d) :
    ∀ t ∈ O.guards, Shape 321 (asTree t) :=
  fun _ ht => (h.guards _ ht).shape hs.inputs

theorem Suitable.replies (h : Suitable l B O) (hs : Storage l B d) (hd : 1 ≤ d) :
    Syntax.Qvm.Valid (Syntax.Qvm.replies l O) := by
  have put {ts : Array Vm.Term} (ht : Reader.Produced B 400 ts) :
      Valid (2^40) (ts.toList.map (Callback.horner (mainSlot l) (ySlot l))) :=
    (lines (hs.main hd).1 hs.batch.1 (fun _ hh => (ht _ hh).shape hs.inputs)
      (by decide)).mono (by decide)
  exact ⟨put h.permutation.1,put h.lookup.1,put h.trash.1⟩

theorem no_marker (ls : List Write) (s : String) (h : 'q' ∈ s.toList) :
    blockContains (ls.map Write.text) s = false := by
  simp only [blockContains,List.any_eq_false,List.forall_mem_map,Syntax.no_marker _ _ h]
  simp

theorem no_call (l : Vm.Plan) (O : Output) (s : String) (h : 'q' ∈ s.toList) :
    (Callback.blocks l O).anyLineContains s = false := by
  simp only [Callback.blocks,Callback.lines,QuotientComputationBlocks.anyLineContains,
    List.any_cons,List.any_nil,no_marker _ s h,Bool.or_self]

theorem helpers (l : Vm.Plan) (O : Output) :
    (Callback.blocks l O).helperFlags = quotientHelperFlagsDefault := by
  rw [QuotientComputationBlocks.helperFlags,no_call _ _ _ (by decide +kernel),
    no_call _ _ _ (by decide +kernel),no_call _ _ _ (by decide +kernel)]
  rfl

theorem related {c : PartialCtx}
    (hi : c.quotientInlineComputations = (Callback.blocks l O).inlineComputations)
    (hp : c.quotientNativePermutationComputation =
      (Callback.blocks l O).nativePermutationComputation)
    (hl : c.quotientNativeLookupComputation = (Callback.blocks l O).nativeLookupComputation)
    (hn : c.quotientNativeIdentityComputations = (Callback.blocks l O).nativeIdentityComputations)
    (ht : c.quotientPostVmComputations = (Callback.blocks l O).postVmComputations) :
    Syntax.Qvm.Match c (Syntax.Qvm.replies l O) :=
  ⟨hi,hp,hl,hn,ht⟩

#assert_axioms Suitable.guards_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Suitable.replies [propext, Classical.choice, Quot.sound] native []
#assert_axioms no_marker [propext, Classical.choice, Quot.sound] native []
#assert_axioms no_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms related [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

