import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.ReferenceLoop

/-! Agreement of the seeded reference interpreter and the generator’s expression oracle, including mutation of the cache. Every generated selector site has a planned gap and its exact two bytes encode that gap. -/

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

theorem interpret (hp : Placed pool base (values (tree f e))) (m : QuotientRefMemory)
    (xs : List QVMFr) :
    ∃ x n, Preserved m n ∧ Replay (tree f e) x n ∧
      Sequence pool (Arithmetic.emit base (tree f e)) xs (x :: xs) m n := by
  induction e generalizing base m xs with
  | constant v =>
    exact ⟨v.val,m,.refl _,.constant v m,(Step.konst hp).one⟩
  | simpleSelector _ =>
    exact ⟨(1 : FrR).val,m,.refl _,.constant 1 m,(Step.konst hp).one⟩
  | slot u =>
    have h := read_ok m (Vm.alloc f u)
    exact ⟨_,_,h.1,h.2,(Step.load ..).one⟩
  | negated e ih =>
    obtain ⟨x,n,hx,hv,hs⟩ := ih hp m xs
    exact ⟨_,n,hx,hv.neg,hs.append Step.neg.one⟩
  | sum g r ih jh | product g r ih jh =>
    simp only [tree,Vm.toExpr,values] at hp
    obtain ⟨x,n,hx,hv,hs⟩ := ih hp.left m xs
    obtain ⟨y,t,hy,hw,ht⟩ := jh hp.right n (x :: xs)
    have hr := hv.weaken hy
    have hs' := hs.append ht
    first
    | exact ⟨_,t,hx.trans hy,hr.add hw,hs'.append Step.add.one⟩
    | exact ⟨_,t,hx.trans hy,hr.mul hw,hs'.append Step.mul.one⟩

theorem is_fold (sf : SelectorFoldPlan) (i : QuotientIdentity) :
    ((Arithmetic.fold sf i).code == qOpFoldMain ||
      (Arithmetic.fold sf i).code == qOpFoldSelector) = true := by
  rw [Arithmetic.fold]
  cases i.target <;> rfl

theorem fold_exact (pre post : List Nat)
    (h : Vm.targetOk q i (Selector.name q.sortedSimple (Selector.slot i)) = true) :
    let op := Arithmetic.fold q.selectorFold i
    checkFold (pre ++ (op.bytes ++ post)) pre.length op.code i q = .ok () := by
  dsimp only
  rw [Arithmetic.fold]
  cases he : i.target with
  | main => rw [checkFold,he]; rfl
  | selector u =>
    simp only [Vm.targetOk,he,decide_eq_true_eq] at h
    obtain ⟨gap,hg⟩ := Option.isSome_iff_exists.mp h.2.2.2.1
    have heq : gap / 256 * 256 + gap % 256 = gap := by omega
    rw [checkFold,he,later,hg]
    change (if u != u then _ else if gap / 256 * 256 + gap % 256 != gap
      then _ else Except.ok ()) = _
    simp only [heq,bne_self_eq_false,Bool.false_eq_true,ite_false]

theorem identity_test (hp : Placed pool base (values i.expr))
    (he : i.expr = tree f e) (m : QuotientRefMemory) :
    ∃ x n, Sequence pool (Arithmetic.emit base i.expr) [] [x] m n ∧
      evalQuotientExpr i.expr n = .ok (x,n) := by
  rw [he] at hp ⊢
  obtain ⟨x,n,_,hr,h⟩ := interpret hp m []
  exact ⟨x,n,h,hr _ (.refl _)⟩

theorem slice (pre post : List Nat) (ops : List Arithmetic.Op) :
    ((pre ++ (bytes ops ++ post)).drop pre.length).take
      ((pre ++ bytes ops).length - pre.length) = bytes ops := by
  rw [List.drop_left,List.length_append,Nat.add_sub_cancel_left,List.take_left]

end Ref

end Emit

end Qvm

#assert_axioms Qvm.Emit.Ref.interpret [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.is_fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.fold_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.identity_test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.slice [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

