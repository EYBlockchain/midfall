import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Atoms

/-! Concatenation, byte alignment, scan boundaries, decoding, and execution for complete arithmetic segments. All reads use the final constant table and all stack effects are compositional. -/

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


abbrev Bytecode := List Arithmetic.Op
abbrev Decoded := List Vm.Op
abbrev Stack := List Vm.Term

def bytes (ops : Bytecode) := ops.flatMap Arithmetic.Op.bytes

def run (ds : Decoded) (xs : Stack) : Option Stack :=
  ds.foldlM (fun st o => o.run st) xs

def Body (pool : List Word256) (keys : Vm.Keys) (ops : Bytecode) (ds : Decoded) : Prop :=
  List.Forall₂ (Encodes pool keys) ops ds

variable {ds es : Decoded} {u w : Stack}

theorem bytes_cons (op : Arithmetic.Op) (ops : Bytecode) :
    bytes (op :: ops) = op.bytes ++ bytes ops := List.flatMap_cons

theorem bytes_append (ops ops' : Bytecode) :
    bytes (ops ++ ops') = bytes ops ++ bytes ops' := List.flatMap_append

theorem capacity (ops : Bytecode) : ops.length ≤ (bytes ops).length := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [bytes_cons,Arithmetic.Op.bytes,List.length_append,List.length_cons,List.length_cons]
    omega

theorem run_cons (o : Vm.Op) (ds : Decoded) (u : Stack) :
    run (o :: ds) u = (o.run u).bind (run ds) := List.foldlM_cons

theorem run_append (ds es : Decoded) (u : Stack) :
    run (ds ++ es) u = (run ds u).bind (run es) := List.foldlM_append

theorem Body.one {o : Vm.Op} (h : Encodes pool keys op o) :
    Body pool keys [op] [o] := .cons h .nil

theorem Body.append (h : Body pool keys ops ds) (hh : Body pool keys ops' es) :
    Body pool keys (ops ++ ops') (ds ++ es) := by
  induction h with
  | nil => exact hh
  | cons ho _ ih => exact .cons ho ih

theorem Body.width (h : Body pool keys ops ds) : Octets (bytes ops) := by
  induction h with
  | nil => exact by simp [Octets,bytes]
  | cons ho _ ih => exact ho.width.append ih

theorem Body.decode (h : Body pool keys ops ds) (pre : List Nat) (hf : ops.length ≤ fuel) :
    Vm.decode (pre ++ bytes ops) pool fuel pre.length = some ds := by
  induction h generalizing pre fuel with
  | nil => cases fuel <;> simp [Vm.decode,bytes]
  | @cons o v os vs ho h ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hx := ih (pre ++ o.bytes) (Nat.le_of_succ_le_succ hf)
      rw [List.length_append,ho.length,List.append_assoc] at hx
      have hn : pre.length ≠ (pre ++ bytes (o :: os)).length := by
        have hw := capacity (o :: os)
        rw [List.length_cons] at hw
        rw [List.length_append]
        omega
      rw [Vm.decode,ite_eq_right hn,bytes_cons,ho.decode]
      simp [hx]

def Stops (pool : List Word256) (post : List Nat) :=
  ∀ pre : List Nat, Vm.decodeOp (pre ++ post) pool pre.length = none

theorem Body.scan (h : Body pool keys ops ds) (pre : List Nat)
    (hs : Stops pool post) (hf : ops.length ≤ fuel) :
    Vm.scan (pre ++ (bytes ops ++ post)) pool fuel pre.length =
      pre.length + (bytes ops).length := by
  induction h generalizing pre fuel with
  | nil =>
    have he : bytes [] = [] := rfl
    rw [he,List.nil_append,List.length_nil,Nat.add_zero]
    cases fuel with
    | zero => rfl
    | succ => rw [Vm.scan,hs]
  | @cons o v os vs ho h ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hx := ih (pre ++ o.bytes) (Nat.le_of_succ_le_succ hf)
      rw [List.length_append,ho.length,List.append_assoc,Nat.add_assoc] at hx
      rw [Vm.scan,bytes_cons,List.append_assoc,ho.decode,List.length_append,ho.length]
      exact hx

theorem Body.walk (h : Body pool keys ops ds) (pre : List Nat) (hr : run ds u = some w) :
    Vm.walk (pre ++ bytes ops) pool keys ds pre.length u = some w := by
  induction h generalizing pre u with
  | nil =>
    cases hr
    simp [Vm.walk,bytes]
  | @cons o v os vs ho h ih =>
    rw [run_cons] at hr
    obtain ⟨st,hv,hr⟩ := Option.bind_eq_some_iff.mp hr
    have hx := ih (pre ++ o.bytes) hr
    rw [List.length_append,ho.length,List.append_assoc] at hx
    have ht : pre.length + v.width ≤ (pre ++ (o.bytes ++ bytes os)).length := by
      simp [ho.length]
    have he : (pre ++ (o.bytes ++ bytes os)).getD pre.length 0 = v.code := by
      rw [Arithmetic.Op.bytes,List.cons_append,code_at,ho.code]
    rw [bytes_cons,Vm.walk,ite_eq_left ⟨ht,he,ho.operands ..⟩,hv]
    exact hx

theorem Body.execute {t : Vm.Term} (h : Body pool keys ops ds)
    (hr : run ds [] = some [t]) : Vm.execute (bytes ops) pool keys = some t := by
  have hd := h.decode [] (capacity ops)
  have hw := h.walk [] hr
  simp only [List.nil_append,List.length_nil] at hd hw
  have hb : (bytes ops).all (· < 256) = true :=
    List.all_eq_true.mpr fun i hi => decide_eq_true (h.width i hi)
  rw [Vm.execute,ite_eq_left hb,hd]
  change Vm.result _ _ _ ds = _
  rw [Vm.result,hw]

end Emit

end Qvm

#assert_axioms Qvm.Emit.bytes_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.bytes_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.capacity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.run_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.run_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Body.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Body.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Body.width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Body.decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Body.scan [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Body.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Body.execute [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

