import Midfall.Compiler.Coverage.Vm.Operands

/-! The arithmetic emitter records precisely those opcodes occurring in
the byte stream. No fused arm or specialized limb operation is selected. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Qvm

open Midfall Midfall.Generator Midfall.Lowering
open PlanNew QuotientBuilder
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientEvaluator
open Coverage.Qvm.Emit (Octets exact_bytes)
open Direct (Write)
open Source (Body Toks)
open YulSemantics (Stmt Literal)
open YulSemantics.EVM

set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

variable {xs ys : List Nat} {x k : Nat} {p : QuotientProgram} {q : QuotientProgramPlan}

theorem mem_insert (k x : Nat) (xs : List Nat) :
    k ∈ natSortAsc.insertNat x xs ↔ k = x ∨ k ∈ xs := by
  induction xs with
  | nil => simp [natSortAsc.insertNat]
  | cons y ys ih =>
    rw [natSortAsc.insertNat]
    split
    · exact List.mem_cons
    · rw [List.mem_cons,ih,List.mem_cons,or_left_comm]

theorem mem_sort (k : Nat) (xs : List Nat) : k ∈ natSortAsc xs ↔ k ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [natSortAsc,mem_insert,ih,List.mem_cons]

theorem mem_push (k x : Nat) (xs : List Nat) :
    k ∈ pushUniqueU8 xs x ↔ k ∈ xs ∨ k = x := by
  rw [pushUniqueU8]
  split
  · rename_i h
    obtain ⟨y,hy,e⟩ := List.any_eq_true.mp h
    have he := eq_of_beq e
    apply Iff.symm
    apply or_iff_left_of_imp
    intro eq
    rw [eq,← he]
    exact hy
  · rw [mem_sort,List.mem_append,List.mem_singleton]

theorem mem_fold (k : Nat) (xs ys : List Nat) :
    k ∈ xs.foldl pushUniqueU8 ys ↔ k ∈ ys ∨ k ∈ xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,mem_push,List.mem_cons,or_assoc]

theorem used (h : Octets xs) (k : Nat) :
    usedHas (qvmBytesOfNats (xs.foldl pushUniqueU8 [])) k = true ↔ k ∈ xs := by
  have ho : Octets (xs.foldl pushUniqueU8 []) := by
    intro n hn
    exact h _ ((mem_fold n _ _).mp hn |>.resolve_left (List.not_mem_nil))
  rw [usedHas,exact_bytes ho,List.contains_iff_mem,mem_fold,or_iff_right List.not_mem_nil]

def allowed : List Nat :=
  [qOpPushConst,qOpPushMemLiteral,qOpPushMemToken,qOpPushMemTokenOffset,
    qOpAdd,qOpMul,qOpNeg,qOpFoldMain,qOpFoldSelector,qOpNativeIdentity,
    qOpNativePermutation,qOpNativeLookup]

theorem allowed_code (op : Arithmetic.Op) : op.code ∈ allowed := by
  cases op with
  | load u => cases u <;> rw [Arithmetic.Op.code] <;> decide +kernel
  | _ => rw [Arithmetic.Op.code]; decide +kernel

theorem used_ops (q : QuotientProgramPlan) (k : Nat) :
    usedHas (Arithmetic.build q).usedOps k = true ↔
      k ∈ (Arithmetic.program q.selectorFold 0 q.items).map Arithmetic.Op.code := by
  have ha : Octets allowed := by unfold Octets; decide +kernel
  apply used
  intro n hn
  obtain ⟨op,_,rfl⟩ := List.mem_map.mp hn
  exact ha _ (allowed_code op)

theorem inactive (q : QuotientProgramPlan) (k : Nat) (hx : k ∉ allowed) :
    usedHas (Arithmetic.build q).usedOps k = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [used_ops] at h
  obtain ⟨op,_,rfl⟩ := List.mem_map.mp h
  exact hx (allowed_code op)

structure Disabled (p : QuotientProgram) : Prop where
  pushMemU16 : p.opUsage.pushMemU16 = false
  pushConstU8 : p.opUsage.pushConstU8 = false
  addConstU8 : p.opUsage.addConstU8 = false
  mulConstU8 : p.opUsage.mulConstU8 = false
  addConst : p.opUsage.addConst = false
  mulConst : p.opUsage.mulConst = false
  addMemU16 : p.opUsage.addMemU16 = false
  mulMemU16 : p.opUsage.mulMemU16 = false
  addMulMemMemConstU8 : p.opUsage.addMulMemMemConstU8 = false
  addMulConstU8MemU16 : p.opUsage.addMulConstU8MemU16 = false
  addMulMemMem : p.opUsage.addMulMemMem = false
  runAddMulMemMemConstU8 : p.opUsage.runAddMulMemMemConstU8 = false
  runAddMulConstU8MemU16 : p.opUsage.runAddMulConstU8MemU16 = false
  affineSum : p.opUsage.affineSum = false
  lin7 : p.opUsage.lin7 = false
  bilin7Row : p.opUsage.bilin7Row = false
  bilin7Pairwise : p.opUsage.bilin7Pairwise = false
  modarith7 : p.opUsage.modarith7 = false
  pow5 : p.opUsage.pow5 = false

theorem disabled (h : p.opUsage = quotientOpcodeUsage (Arithmetic.build q).usedOps) :
    Disabled p := by
  constructor <;> rw [h] <;> apply inactive <;> decide +kernel

#assert_axioms mem_insert [propext] native []
#assert_axioms mem_sort [propext] native []
#assert_axioms mem_push [propext, Quot.sound] native []
#assert_axioms mem_fold [propext, Quot.sound] native []
#assert_axioms used [propext, Quot.sound] native []
#assert_axioms allowed_code [propext, Quot.sound] native []
#assert_axioms used_ops [propext, Quot.sound] native []
#assert_axioms inactive [propext, Quot.sound] native []
#assert_axioms disabled [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
