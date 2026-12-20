import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Body
import Midfall.Compiler.Coverage.Vm.Reflexive

/-! A compositional proof for the typed arithmetic compiler. The final bytecode decodes to an exact stack computation in the original order. Extension of the constant pool on either side leaves that computation unchanged. -/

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

variable {n j k i x t pc fuel : Nat} {xs ys zs bs pre post : List Nat}
  {pool : List Word256} {keys : Vm.Keys} {op : Arithmetic.Op} {ops ops' : List Arithmetic.Op}
  {v : FrR} {e : Direct.Expr FrR} {f : Vm.Frame} {p : QuotientMem}


open Midfall.CheckedGenerator.Direct (Expr)

def Placed (pool : List Word256) (base : Nat) (vs : List Word256) : Prop :=
  ∃ pre post, pre.length = base ∧ pool = pre ++ (vs ++ post)

variable {u w : List Word256}

theorem Placed.all (pool : List Word256) : Placed pool 0 pool :=
  ⟨[],[],rfl,by simp⟩

theorem Placed.left (h : Placed pool n (u ++ w)) : Placed pool n u := by
  obtain ⟨a,b,ha,rfl⟩ := h
  exact ⟨a,w ++ b,ha,by rw [List.append_assoc u]⟩

theorem Placed.right (h : Placed pool n (u ++ w)) : Placed pool (n+u.length) w := by
  obtain ⟨a,b,ha,rfl⟩ := h
  exact ⟨a ++ u,b,by rw [List.length_append,ha],by simp [List.append_assoc]⟩

theorem Placed.head (h : Placed pool n [frWord v]) (hb : pool.length ≤ 65536) :
    Encodes pool keys (.lit n) (.pushConst n v) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  simp only [List.length_append,List.length_cons,List.length_nil] at hb
  exact literal (by omega) v

def Supports (f : Vm.Frame) (keys : Vm.Keys) (e : Expr FrR) : Prop :=
  ∀ u ∈ Vm.slots e, Vm.fits (Vm.alloc f u) = true ∧ memKey (Vm.alloc f u) ∈ keys

theorem footprint (f : Vm.Frame) (e : Expr FrR) :
    Vm.footprint f e = (Vm.slots e).map (memKey ∘ Vm.alloc f) := by
  unfold Vm.footprint leafKeys
  induction e <;> simp only [Vm.toExpr,QuotientExpr.memLeaves,Vm.slots,List.map_append,
    List.map_cons,List.map_nil,Function.comp_apply, *]

theorem supports (h : Vm.resolved f e = true) : Supports f (Vm.footprint f e) e := by
  intro u hu
  rw [footprint]
  exact ⟨(Vm.resolved_sound h _ hu).2,List.mem_map.mpr ⟨u,hu,rfl⟩⟩

def Produces (pool : List Word256) (keys : Vm.Keys) (ops : Bytecode) (v : Vm.Term) : Prop :=
  ∃ ds, Body pool keys ops ds ∧ ∀ st, run ds st = some (v :: st)

variable {a b : Vm.Term}

theorem Produces.literal (h : Placed pool n [frWord v]) (hb : pool.length ≤ 65536) :
    Produces pool keys [.lit n] (.lit v) :=
  ⟨_,Body.one (h.head hb),fun _ => rfl⟩

theorem Produces.load (hf : Vm.fits p = true) (hk : memKey p ∈ keys) :
    Produces pool keys [.load p] (.load (memKey p)) := by
  refine ⟨_,Body.one (memory hf hk),?_⟩
  intro st
  rw [run_cons,push_effect]
  rfl

theorem Produces.negate (h : Produces pool keys ops a) :
    Produces pool keys (ops ++ [.neg]) (.neg a) := by
  obtain ⟨ds,hd,he⟩ := h
  refine ⟨_,hd.append (Body.one neg),?_⟩
  intro st
  rw [run_append,he]
  rfl

theorem Produces.sum (h : Produces pool keys ops a) (hh : Produces pool keys ops' b) :
    Produces pool keys (ops ++ ops' ++ [.add]) (.add a b) := by
  obtain ⟨ds,hd,he⟩ := h
  obtain ⟨es,hf,hg⟩ := hh
  refine ⟨_,(hd.append hf).append (Body.one add),?_⟩
  intro st
  rw [run_append,run_append,he,Option.bind_some,hg]
  rfl

theorem Produces.product (h : Produces pool keys ops a) (hh : Produces pool keys ops' b) :
    Produces pool keys (ops ++ ops' ++ [.mul]) (.mul a b) := by
  obtain ⟨ds,hd,he⟩ := h
  obtain ⟨es,hf,hg⟩ := hh
  refine ⟨_,(hd.append hf).append (Body.one mul),?_⟩
  intro st
  rw [run_append,run_append,he,Option.bind_some,hg]
  rfl

abbrev tree (f : Vm.Frame) (e : Expr FrR) := Vm.toExpr (Vm.alloc f) e

theorem produced (hp : Placed pool n (values (tree f e))) (hb : pool.length ≤ 65536)
    (hs : Supports f keys e) :
    Produces pool keys (emit n (tree f e)) (Vm.symbolic (Vm.alloc f) e) := by
  unfold tree at hp ⊢
  induction e generalizing n with
  | constant v => exact Produces.literal hp hb
  | simpleSelector _ => exact Produces.literal hp hb
  | slot u =>
    have hm := hs u List.mem_cons_self
    exact Produces.load hm.1 hm.2
  | negated e ih => exact (ih hp hs).negate
  | sum a b ih ik =>
    rw [Vm.toExpr,values] at hp
    rw [Supports,Vm.slots,List.forall_mem_append] at hs
    exact (ih hp.left hs.1).sum (ik hp.right hs.2)
  | product a b ih ik =>
    rw [Vm.toExpr,values] at hp
    rw [Supports,Vm.slots,List.forall_mem_append] at hs
    exact (ih hp.left hs.1).product (ik hp.right hs.2)

theorem accepted (hp : Placed pool n (values (tree f e))) (hb : pool.length ≤ 65536)
    (hs : Vm.resolved f e = true) :
    Vm.checkRow f e (bytes (emit n (tree f e))) pool = true := by
  obtain ⟨ds,hd,he⟩ := produced hp hb (supports hs)
  rw [Vm.checkRow,hs,Vm.check,hd.execute (he []),Bool.true_and]
  exact reflexive _

end Emit

end Qvm

#assert_axioms Qvm.Emit.Placed.all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Placed.left [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Placed.right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Placed.head [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.footprint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.supports [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Produces.literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Produces.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Produces.negate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Produces.sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Produces.product [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.produced [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.accepted [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

