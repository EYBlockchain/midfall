import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.ReferenceMemory

/-! The PRNG-backed reference interpreter over the arithmetic fragment. Every step runs in its actual byte context with exactly the encoded width. Folds and native markers are excluded from expression bodies. -/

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


structure Step (pool : List Word256) (u : Arithmetic.Op)
    (xs ys : List QVMFr) (m n : QuotientRefMemory) : Prop where
  body : (u.code == qOpFoldMain || u.code == qOpFoldSelector) = false
  pure : (u.code == qOpNativePermutation || u.code == qOpNativeLookup ||
    u.code == qOpNativeIdentity) = false
  runs : ∀ pre post : List Nat,
    evalQuotientIdentityStep (pre ++ (u.bytes ++ post)) pool pre.length u.code xs m =
      .ok ⟨ys,u.bytes.length,Check.op_width u,n⟩

theorem Step.konst (hp : Placed pool base [frWord v]) :
    Step pool (.lit base) xs (v.val :: xs) m m := by
  obtain ⟨a,b,rfl,rfl⟩ := hp
  refine ⟨rfl,rfl,?_⟩
  intro pre post
  change (do
    let slot ← readU16 (pre ++ qOpPushConst :: (Arithmetic.two a.length ++ post)) (pre.length+1)
    let y ← constAt (a ++ frWord v :: b) slot pre.length
    Except.ok (IdentityStep.mk (y :: xs) 3 (by decide) m)) = _
  rw [two_after]
  simp only [bind,Except.bind,read_const]
  rfl

theorem Step.load (pool : List Word256) (p : QuotientMem) (xs : List QVMFr)
    (m : QuotientRefMemory) :
    Step pool (.load p) xs ((read m p).1 :: xs) m (read m p).2 := by
  cases p with
  | literal a =>
    refine ⟨rfl,rfl,?_⟩
    intro pre post
    change (do
      let ptr ← readU32 (pre ++ qOpPushMemLiteral :: (Arithmetic.four a ++ post)) (pre.length+1)
      let (v,n) := m.literal ptr
      Except.ok (IdentityStep.mk (v :: xs) 5 (by decide) n)) = _
    rw [four_after]
    rfl
  | token t =>
    refine ⟨rfl,rfl,?_⟩
    intro pre post
    change (do
      let token ← byteAt (pre ++ qOpPushMemToken :: t :: post) (pre.length+1)
      let (v,n) := m.token token 0
      Except.ok (IdentityStep.mk (v :: xs) 2 (by decide) n)) = _
    rw [first_after]
    rfl
  | tokenOffset t a =>
    refine ⟨rfl,rfl,?_⟩
    intro pre post
    let bs := pre ++ qOpPushMemTokenOffset :: t :: (Arithmetic.four a ++ post)
    change (do
      let token ← byteAt bs (pre.length+1)
      let ptr ← readU32 bs (pre.length+2)
      let (v,n) := m.token token ptr
      Except.ok (IdentityStep.mk (v :: xs) 6 (by decide) n)) = _
    dsimp only [bs]
    rw [first_after,four_offset]
    rfl

theorem Step.add : Step pool .add (y :: x :: xs) (qvmFrAdd x y :: xs) m m :=
  ⟨rfl,rfl,fun _ _ => rfl⟩

theorem Step.mul : Step pool .mul (y :: x :: xs) (qvmFrMul x y :: xs) m m :=
  ⟨rfl,rfl,fun _ _ => rfl⟩

theorem Step.neg : Step pool .neg (x :: xs) (qvmFrNeg x :: xs) m m :=
  ⟨rfl,rfl,fun _ _ => rfl⟩

inductive Sequence (pool : List Word256) : List Arithmetic.Op → List QVMFr → List QVMFr →
    QuotientRefMemory → QuotientRefMemory → Prop
  | nil {xs : List QVMFr} {m : QuotientRefMemory} : Sequence pool [] xs xs m m
  | cons {u : Arithmetic.Op} {ops : List Arithmetic.Op} {xs ys zs : List QVMFr}
      {m n t : QuotientRefMemory} : Step pool u xs ys m n →
      Sequence pool ops ys zs n t → Sequence pool (u :: ops) xs zs m t

theorem Step.one (h : Step pool u xs ys m n) : Sequence pool [u] xs ys m n :=
  .cons h .nil

theorem Sequence.append (h : Sequence pool ops xs ys m n)
    (h' : Sequence pool ops' ys zs n t) :
    Sequence pool (ops ++ ops') xs zs m t := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h (ih h')

end Ref

end Emit

end Qvm

#assert_axioms Qvm.Emit.Ref.Step.konst [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Step.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Step.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Step.mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Step.neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Step.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Sequence.append [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

