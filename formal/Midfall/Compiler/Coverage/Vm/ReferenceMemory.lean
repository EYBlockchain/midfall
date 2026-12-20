import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Accepted

/-! The certification interpreter lazily derives memory from its seed. A miss adds one entry to the cache and preserves every previously observed value even when distinct addresses wrap to the same key. No assumption on the hash, seed or prior cache is needed. -/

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


def Preserved (m n : QuotientRefMemory) : Prop :=
  ∀ d a x, quotientRefMemoryCacheGet m d a = some x →
    quotientRefMemoryCacheGet n d a = some x

theorem Preserved.refl (m : QuotientRefMemory) : Preserved m m := fun _ _ _ h => h

theorem Preserved.trans (h : Preserved m n) (h' : Preserved n t) : Preserved m t :=
  fun _ _ _ hx => h' _ _ _ (h _ _ _ hx)

theorem inserted (x : QVMFr) (h : quotientRefMemoryCacheGet m d a = none) :
    Preserved m { m with cache := (d % 256,a % 2^32,x) :: m.cache } := by
  intro c b y hy
  have hn : ¬(d % 256 == c % 256 && a % 2^32 == b % 2^32) = true := by
    intro he
    obtain ⟨he₁,he₂⟩ := Bool.and_eq_true_iff.mp he
    unfold quotientRefMemoryCacheGet at hy h
    rw [eq_of_beq he₁,eq_of_beq he₂] at h
    rw [h] at hy
    cases hy
  simp only [quotientRefMemoryCacheGet,List.find?_cons,Bool.eq_false_of_ne_true hn]
  exact hy

theorem derive (m : QuotientRefMemory) (d a : Nat) :
    Preserved m (m.derive d a).2 ∧
    quotientRefMemoryCacheGet (m.derive d a).2 d a = some (m.derive d a).1 := by
  rw [QuotientRefMemory.derive]
  cases he : quotientRefMemoryCacheGet m d a with
  | some v => exact ⟨Preserved.refl _,he⟩
  | none =>
    refine ⟨inserted _ he,?_⟩
    simp [quotientRefMemoryCacheGet]

def Replay (g : QuotientExpr) (x : QVMFr) (m : QuotientRefMemory) : Prop :=
  ∀ n, Preserved m n → evalQuotientExpr g n = .ok (x,n)

theorem Replay.weaken (h : Replay g x m) (he : Preserved m n) : Replay g x n :=
  fun _ ht => h _ (he.trans ht)

theorem Replay.constant (v : FrR) (m : QuotientRefMemory) :
    Replay (.const (frWord v)) v.val m := by
  intro n _
  rw [evalQuotientExpr,Vm.constant_read]
  rfl

theorem Replay.add (h : Replay g x m) (h' : Replay r₀ y m) :
    Replay (.add g r₀) (qvmFrAdd x y) m := by
  intro n hn
  simp only [evalQuotientExpr,h n hn,h' n hn,bind,Except.bind]

theorem Replay.mul (h : Replay g x m) (h' : Replay r₀ y m) :
    Replay (.mul g r₀) (qvmFrMul x y) m := by
  intro n hn
  simp only [evalQuotientExpr,h n hn,h' n hn,bind,Except.bind]

theorem Replay.neg (h : Replay g x m) : Replay (.neg g) (qvmFrNeg x) m := by
  intro n hn
  rw [evalQuotientExpr,h n hn]
  rfl

def domain : QuotientMem → Nat
  | .literal _ => 0
  | .token t | .tokenOffset t _ => 1+t

def address : QuotientMem → Nat
  | .literal a | .tokenOffset _ a => a
  | .token _ => 0

def read (m : QuotientRefMemory) (p : QuotientMem) := m.derive (domain p) (address p)

theorem eval_load (m : QuotientRefMemory) (p : QuotientMem) :
    evalQuotientExpr (.mem p) m = .ok (read m p) := by cases p <;> rfl

theorem read_ok (m : QuotientRefMemory) (p : QuotientMem) :
    Preserved m (read m p).2 ∧ Replay (.mem p) (read m p).1 (read m p).2 := by
  have hx := derive m (domain p) (address p)
  refine ⟨hx.1,?_⟩
  intro n hn
  rw [eval_load]
  change Except.ok (n.derive (domain p) (address p)) = _
  rw [QuotientRefMemory.derive,hn _ _ _ hx.2]
  rfl

end Ref

end Emit

end Qvm

#assert_axioms Qvm.Emit.Ref.Preserved.refl [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Preserved.trans [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.inserted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.derive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Replay.weaken [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Replay.constant [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Replay.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Replay.mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Replay.neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.eval_load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.read_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

