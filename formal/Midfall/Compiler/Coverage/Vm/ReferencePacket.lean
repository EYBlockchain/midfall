import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.ReferenceBody

/-! One generator certification item advances the cursor by exactly its encoded size. Identity sites execute the arithmetic interpreter first and then reread the source expression from its updated memory. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

namespace Ref

open Midfall.Generator.QuotientCertify

variable {m n t : QuotientRefMemory} {x y : QVMFr} {p : QuotientMem}
  {d a base j k pc fuel : Nat} {pre post : List Nat}
  {ops ops' : List Arithmetic.Op} {u : Arithmetic.Op} {pool : List Word256}
  {xs ys zs : List QVMFr} {v : FrR} {f : Vm.Frame} {e : Direct.Expr FrR}
  {g r₀ : QuotientExpr}

variable {q : QuotientProgramPlan} {sf : SelectorFoldPlan}
  {i : QuotientIdentity} {parts : QuotientIdentityParts} {item : QuotientProgramItem}
  {items : List QuotientProgramItem} {a : QuotientProgramBuild} {rows : Gates}
  {key : Key} {w : Arithmetic.Candidate}

def Advance (q : QuotientProgramPlan) (a : QuotientProgramBuild) (base : Nat)
    (item : QuotientProgramItem) : Prop :=
  ∀ (pre post : List Nat) (items : List QuotientProgramItem) (j : Nat) (m : QuotientRefMemory),
    ∃ n,
      let part := bytes (packet q.selectorFold base item)
      let bs := pre ++ (part ++ post)
      certifyItemWalk.go q a bs (item :: items) j pre.length m =
        certifyItemWalk.go q a bs items (j+1) (pre ++ part).length n

theorem identity (hp : Placed a.consts base (values i.expr))
    (he : i.expr = tree f e)
    (ht : Vm.targetOk q i (Selector.name q.sortedSimple (Selector.slot i)) = true) :
    Advance q a base (.identity i) := by
  intro pre post items j m
  obtain ⟨x,n,h,hv⟩ := identity_test hp he m
  let op := Arithmetic.fold q.selectorFold i
  let ops := Arithmetic.emit base i.expr
  change Sequence a.consts ops [] [x] m n at h
  have hs := h.segment pre post op (is_fold ..)
  have hf := fold_exact (pre ++ bytes ops) post ht
  dsimp only at hf
  have hl := length (pre ++ bytes ops) post op
  rw [List.append_assoc] at hf hl
  refine ⟨n,?_⟩
  have hpart : bytes (packet q.selectorFold base (.identity i)) =
      bytes ops ++ op.bytes := by
    rw [packet,bytes_append]
    simp [ops,op,bytes]
  dsimp only
  rw [hpart,List.append_assoc (bytes ops),certifyItemWalk.go,hs]
  simp only [wrapError,bind,Except.bind,slice,h.identity,hv,faultToString,
    bne_self_eq_false,Bool.false_eq_true,ite_false]
  rw [hf,hl]
  simp only [List.length_append,Nat.add_assoc]

theorem permutation (q : QuotientProgramPlan) (a : QuotientProgramBuild) (base : Nat) :
    Advance q a base .nativePermutation := by
  intro pre post items j m
  refine ⟨m,?_⟩
  have hx : bytes (packet q.selectorFold base .nativePermutation) =
      Arithmetic.Op.permutation.bytes := by simp [packet,bytes]
  dsimp only
  rw [hx,certifyItemWalk.go,List.drop_left,length]
  simp only [Arithmetic.Op.bytes,Arithmetic.Op.payload,List.cons_append,List.nil_append,
    Arithmetic.Op.code,bne_self_eq_false,Bool.false_eq_true,ite_false,List.length_append]

theorem lookup (q : QuotientProgramPlan) (a : QuotientProgramBuild) (base : Nat) :
    Advance q a base .nativeLookup := by
  intro pre post items j m
  refine ⟨m,?_⟩
  have hx : bytes (packet q.selectorFold base .nativeLookup) =
      Arithmetic.Op.lookup.bytes := by simp [packet,bytes]
  dsimp only
  rw [hx,certifyItemWalk.go,List.drop_left,length]
  simp only [Arithmetic.Op.bytes,Arithmetic.Op.payload,List.cons_append,List.nil_append,
    Arithmetic.Op.code,bne_self_eq_false,Bool.false_eq_true,ite_false,List.length_append]

theorem advance (h : Evidence key f rows parts) (hq : q = choice f.meta_ parts)
    (hi : item ∈ q.items) (hp : Placed a.consts base (constants item)) :
    Advance q a base item := by
  rw [hq,h.exact.items] at hi
  rcases List.mem_append.mp hi with hg | ht
  · obtain ⟨i,hii,rfl⟩ := List.mem_map.mp hg
    obtain ⟨_,e,_,_,he⟩ := h.linked.callback hii
    refine identity hp he ?_
    rw [hq,← package_eq]
    have hgate : i ∈ parts.allIdentities := List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hii))
    exact h.linked.sizes.target f.meta_ 0 [] hgate
  · rcases marker_type _ ht with rfl | rfl
    · exact permutation q a base
    · exact lookup q a base

end Ref

end Emit

end Qvm

#assert_axioms Qvm.Emit.Ref.identity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.permutation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.advance [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

