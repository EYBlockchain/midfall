import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Arrange

/-! No truncation during constant or address encoding. The exact VM readers recover every 16- and 32-bit field, in arbitrary instruction context. -/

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


def Octets (bs : List Nat) := ∀ b ∈ bs, b < 256

theorem Octets.append (h : Octets xs) (hy : Octets ys) : Octets (xs ++ ys) :=
  List.forall_mem_append.mpr ⟨h,hy⟩

theorem Octets.cons (h : Octets xs) (hy : x < 256) : Octets (x :: xs) :=
  List.forall_mem_cons.mpr ⟨hy,h⟩

theorem two_width (h : n < 65536) : Octets (Arithmetic.two n) := by
  simp only [Octets,Arithmetic.two,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true, and_true]
  omega

theorem four_width (h : n < 2^32) : Octets (Arithmetic.four n) := by
  exact (two_width (show n / 65536 < 65536 by omega)).append
    (two_width (Nat.mod_lt _ (by decide)))

private theorem byte_array (xs : List Nat) (acc : Bytes) :
    bytesToNats (xs.foldl (fun (a : Bytes) (n : Nat) => a.push n.toUInt8) acc) =
      bytesToNats acc ++ xs.map (fun n => n % 256) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    simp only [bytesToNats,ByteArray.push,Array.toList_push,List.map_append,
      List.map_cons,List.map_nil,List.append_assoc]
    rfl

theorem exact_bytes (h : Octets bs) : bytesToNats (qvmBytesOfNats bs) = bs := by
  rw [qvmBytesOfNats,byte_array]
  change bs.map (fun x => x % 256) = bs
  exact (List.map_congr_left (g := id) (fun n hn => Nat.mod_eq_of_lt (h n hn))).trans
    (List.map_id _)

theorem exact_size (h : Octets bs) : (qvmBytesOfNats bs).size = bs.length := by
  have he := congrArg List.length (exact_bytes h)
  rw [bytesToNats,List.length_map,Array.length_toList] at he
  exact he

theorem first (pre : List Nat) (x : Nat) (post : List Nat) :
    byteAt (pre ++ x :: post) pre.length = .ok x := by
  rw [byteAt,List.drop_left]

theorem later (pre post : List Nat) (k : Nat) :
    (pre ++ post).drop (pre.length + k) = post.drop k := by
  rw [← List.drop_drop,List.drop_left]

theorem read_two (pre : List Nat) (n : Nat) (post : List Nat) :
    readU16 (pre ++ (Arithmetic.two n ++ post)) pre.length = .ok n := by
  simp only [readU16,byteAt,List.drop_left,later]
  change Except.ok (n / 256 * 256 + n % 256) = Except.ok (ε := QVMFault) n
  congr 1
  omega

theorem read_four (pre : List Nat) (n : Nat) (post : List Nat) :
    readU32 (pre ++ (Arithmetic.four n ++ post)) pre.length = .ok n := by
  simp only [readU32,byteAt,List.drop_left,later]
  let x := n / 65536
  let y := n % 65536
  change Except.ok ((((x / 256 * 256 + x % 256) * 256 + y / 256) * 256 + y % 256)) =
    Except.ok (ε := QVMFault) n
  dsimp [x,y]
  congr 1
  omega

theorem read_const (u w : List Word256) (v : FrR) (pc : Nat) :
    constAt (u ++ frWord v :: w) u.length pc = .ok v.val := by
  rw [constAt,List.drop_left]
  exact Vm.constant_read v

theorem code_at (pre : List Nat) (x : Nat) (post : List Nat) :
    (pre ++ x :: post).getD pre.length 0 = x := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (le_refl _),Nat.sub_self]
  rfl

end Emit

end Qvm

#assert_axioms Qvm.Emit.Octets.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Octets.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.two_width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.four_width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.exact_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.exact_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.first [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.later [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.read_two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.read_four [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.read_const [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.code_at [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

