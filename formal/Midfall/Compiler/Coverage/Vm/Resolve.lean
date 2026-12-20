import Midfall.Compiler.Coverage.Schedule.Gates

/-! The physical gate descriptor reads pointers as unbounded natural numbers. Serialized VM packets still use the separate bounded symbolic frame. This distinction allows public-input arenas beyond a 32-bit absolute offset. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm


open Schedule (Can)
open Vk.Relative (Located)

variable {v : Key} {n b k : Nat} {cs : Array Nat} {f : Vm.Frame}
  {m : VerifierMemoryLayout} {e : Expression FrR}

structure Resolvable (v : Key) (f : Vm.Frame) : Prop where
  simple : ∀ q ∈ v.cs.fixedQueries.toList,
    f.meta_.simpleSelectorCols.contains q.1.index = v.cs.hasSimpleSelectorCol q.1.index
  read : ∀ u ∈ querySlots v.cs, Can (Vm.lookup f u)

theorem Ready.resolvable (h : Ready v f) : Resolvable v f := by
  refine ⟨h.simple,?_⟩
  intro u hu
  obtain ⟨p,hp,_⟩ := h.read _ hu
  exact ⟨_,hp⟩

theorem resolvable_absolute (h : Initial v n b cs) (x : Halo2VerifyingKey)
    (hm : Located m) (k : Nat) :
    Resolvable v (input (schedule v b cs) x m k) := by
  refine ⟨selector_flag h x m k,?_⟩
  intro u hu
  rcases index h hu with ⟨j,hj⟩ | rfl
  · exact ⟨_,literal_lookup hj x hm k⟩
  · exact ⟨_,public_lookup ..⟩

theorem Resolvable.parse (hr : Resolvable v f) (δ : FrR) (he : Term v.cs e) :
    Can (parsed f δ e) := by
  induction e with
  | constant x =>
    change Can (feToU256 ((frFieldCtx δ).repr x) >>= fun w => Except.ok (QuotientExpr.const w))
    exact Can.fixed (scalar ..) ⟨_,rfl⟩
  | selector | challenge => exact False.elim he
  | advice q =>
    rw [Term] at he
    exact hr.read _ (advice_slot he.2)
  | «instance» q => exact hr.read _ (instance_slot he)
  | fixed q =>
    rw [Term] at he
    cases h : v.cs.hasSimpleSelectorCol q.columnIndex with
    | false => exact hr.read _ (fixed_slot he h)
    | true =>
      have hs : f.meta_.simpleSelectorCols.contains q.columnIndex = true := by
        obtain ⟨w,hw,hi,_⟩ := mem_site he
        rw [← hi,hr.simple w hw,hi,h]
      change Can (f.env.fixed q.columnIndex q.rotation.int)
      rw [DataQuotientExpressionEnv.env]
      simp only [hs,ite_true]
      exact ⟨_,rfl⟩
  | negated a ih =>
    change Can (parsed f δ a >>= fun x => Except.ok (QuotientExpr.neg x))
    exact Can.next (ih he) fun _ _ => ⟨_,rfl⟩
  | scaled a k ih =>
    change Can (parsed f δ a >>= fun x =>
      feToU256 ((frFieldCtx δ).repr k) >>= fun c => Except.ok (QuotientExpr.mul x (.const c)))
    exact Can.next (ih he) fun _ _ => Can.fixed (scalar ..) ⟨_,rfl⟩
  | sum a b ih jh =>
    change Can (parsed f δ a >>= fun x => parsed f δ b >>= fun y => Except.ok (QuotientExpr.add x y))
    exact Can.next (ih he.1) fun _ _ => Can.next (jh he.2) fun _ _ => ⟨_,rfl⟩
  | product a b ih jh =>
    change Can (parsed f δ a >>= fun x => parsed f δ b >>= fun y => Except.ok (QuotientExpr.mul x y))
    exact Can.next (ih he.1) fun _ _ => Can.next (jh he.2) fun _ _ => ⟨_,rfl⟩

theorem Resolvable.gates (hr : Resolvable v f) (δ : FrR) (ht : Nodes v.cs) :
    Can ((polys (Diagnostics.cs v.cs).gates.toList).mapM (parsed f δ)) := by
  rw [polys]
  simp only [Gate.polynomials,Diagnostics.equations]
  apply Can.map
  intro e he
  obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp he
  exact hr.parse δ (ht.gate hg he)

end Qvm

#assert_axioms Qvm.Ready.resolvable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.resolvable_absolute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Resolvable.parse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Resolvable.gates [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
