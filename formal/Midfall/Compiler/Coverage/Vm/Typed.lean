import Midfall.Compiler.Coverage.Vm.Ready

/-! The QVM PLONK visitor and the Direct visitor agree on a single expression for every source term. This covers selector erasure, scaling, and full signed-rotation lookups. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

variable {v : Key} {n b j k : Nat} {cs : Array Nat} {s : Streams}
  {u : Slot} {f : Vm.Frame} {m l : VerifierMemoryLayout} {d : Data}
  {x y : Halo2VerifyingKey} {rows : Gates}

variable {e : Expression FrR} {z : Direct.Expr FrR}

def nodes : Direct.Expr FrR → Nat
  | .constant _ | .simpleSelector _ | .slot _ => 1
  | .negated e => 1 + nodes e
  | .sum a b | .product a b => 1 + nodes a + nodes b

def depth : Direct.Expr FrR → Nat
  | .constant _ | .simpleSelector _ | .slot _ => 1
  | .negated e => 1 + depth e
  | .sum a b | .product a b => 1 + max (depth a) (depth b)

theorem depth_pos (z : Direct.Expr FrR) : 0 < depth z := by cases z <;> simp [depth]

structure Typed (v : Key) (f : Vm.Frame) (e : Expression FrR) (z : Direct.Expr FrR) : Prop where
  direct : Direct.lower v.cs e = some z
  vm : ∀ δ : FrR, quotientExprFromPlonkExpr (frFieldCtx δ).repr f.meta_ f.data e =
    .ok (Vm.toExpr (Vm.alloc f) z)
  reads : ∀ u ∈ Vm.slots z, u ∈ querySlots v.cs
  count : nodes z = weight e
  stack : depth z = height e

abbrev parsed (f : Vm.Frame) (δ : FrR) (e : Expression FrR) :=
  quotientExprFromPlonkExpr (frFieldCtx δ).repr f.meta_ f.data e

theorem scalar (δ a : FrR) : feToU256 ((frFieldCtx δ).repr a) = .ok (frWord a) :=
  by simp only [frFieldCtx,feToU256_frToRepr]

set_option maxHeartbeats 900000 in
theorem typed (hr : Ready v f) (he : Term v.cs e) : ∃ z, Typed v f e z := by
  induction e with
  | constant x =>
    refine ⟨.constant x,rfl,?_,by simp [Vm.slots],rfl,rfl⟩
    intro δ
    change (feToU256 ((frFieldCtx δ).repr x) >>= fun w => Except.ok (QuotientExpr.const w)) = _
    rw [scalar]; rfl
  | selector | challenge => exact False.elim he
  | advice q =>
    change _ ∧ Site _ _ _ _ at he
    have hs := advice_slot (v := v) he.2
    refine ⟨.slot (.advice q.columnIndex q.rotation.int),?_,?_,?_,rfl,rfl⟩
    · rw [Direct.lower,he.2.resolve]; rfl
    · intro δ; exact (hr.at hs).1
    · simpa [Vm.slots] using hs
  | «instance» q =>
    rw [Term] at he
    have hs := instance_slot (v := v) he
    refine ⟨.slot (.instanceCol q.columnIndex q.rotation.int),?_,?_,?_,rfl,rfl⟩
    · rw [Direct.lower,he.resolve]; rfl
    · intro δ; exact (hr.at hs).1
    · simpa [Vm.slots] using hs
  | fixed q =>
    rw [Term] at he
    cases hass : v.cs.hasSimpleSelectorCol q.columnIndex with
    | false =>
      have hs := fixed_slot (v := v) he hass
      refine ⟨.slot (.fixed q.columnIndex q.rotation.int),?_,?_,?_,rfl,rfl⟩
      · rw [Direct.lower,he.resolve,hass]; rfl
      · intro δ; exact (hr.at hs).1
      · simpa [Vm.slots] using hs
    | true =>
      refine ⟨.simpleSelector q.columnIndex,?_,?_,by simp [Vm.slots],rfl,rfl⟩
      · rw [Direct.lower,he.resolve,hass]; rfl
      · intro δ; exact simple_query hr he hass
  | negated a ih =>
    obtain ⟨x,hx⟩ := ih he
    refine ⟨.negated x,?_,?_,hx.reads,?_,?_⟩
    · rw [Direct.lower,hx.direct]; rfl
    · intro δ
      change (parsed f δ a >>= fun w => Except.ok (QuotientExpr.neg w)) = _
      unfold parsed
      rw [hx.vm]; rfl
    · rw [nodes,hx.count,weight]
    · rw [depth,hx.stack,height]
  | scaled a k ih =>
    obtain ⟨x,hx⟩ := ih he
    refine ⟨.product x (.constant k),?_,?_,?_,?_,?_⟩
    · rw [Direct.lower,hx.direct]; rfl
    · intro δ
      change (parsed f δ a >>= fun w =>
        feToU256 ((frFieldCtx δ).repr k) >>= fun c => Except.ok (QuotientExpr.mul w (.const c))) = _
      unfold parsed
      rw [hx.vm,scalar]; rfl
    · simpa [Vm.slots] using hx.reads
    · rw [nodes,nodes,hx.count,weight]; omega
    · have hh := depth_pos x
      rw [depth,depth,height,← hx.stack]; omega
  | sum a b iha ihb =>
    rw [Term] at he
    obtain ⟨x,hx⟩ := iha he.1
    obtain ⟨y,hy⟩ := ihb he.2
    refine ⟨.sum x y,?_,?_,?_,?_,?_⟩
    · rw [Direct.lower,hx.direct,hy.direct]; rfl
    · intro δ
      change (parsed f δ a >>= fun x => parsed f δ b >>= fun y => Except.ok (QuotientExpr.add x y)) = _
      unfold parsed
      rw [hx.vm,hy.vm]; rfl
    · rw [Vm.slots,List.forall_mem_append]; exact ⟨hx.reads,hy.reads⟩
    · rw [nodes,hx.count,hy.count,weight]
    · rw [depth,hx.stack,hy.stack,height]
  | product a b iha ihb =>
    rw [Term] at he
    obtain ⟨x,hx⟩ := iha he.1
    obtain ⟨y,hy⟩ := ihb he.2
    refine ⟨.product x y,?_,?_,?_,?_,?_⟩
    · rw [Direct.lower,hx.direct,hy.direct]; rfl
    · intro δ
      change (parsed f δ a >>= fun x => parsed f δ b >>= fun y => Except.ok (QuotientExpr.mul x y)) = _
      unfold parsed
      rw [hx.vm,hy.vm]; rfl
    · rw [Vm.slots,List.forall_mem_append]; exact ⟨hx.reads,hy.reads⟩
    · rw [nodes,hx.count,hy.count,weight]
    · rw [depth,hx.stack,hy.stack,height]


end Qvm

#assert_axioms Qvm.depth_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.scalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.typed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

