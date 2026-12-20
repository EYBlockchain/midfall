import Midfall.Compiler.Coverage.Vm.Fetch

/-! Concrete word arithmetic for VM program counters, stack pointers, selector offsets and byte extraction. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Midfall.Lowering (FrR)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}

open Direct.Structured (Bindings Output asTree covered)
open Direct (Tree Write)
variable {α β γ : Formal.Algebra} {X Y : Vm.Term} {B : Bindings} {O : Output}

open Midfall.Generator (PlannedQuotient QuotientProgram Halo2VerifyingKey)
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator (PartialCtx)
open Writes (Storage)
open Evaluator (offset spanWords stream)
variable {l : Vm.Plan} {g : PlannedQuotient} {m : Nat}

open YulSemantics.EVM (b2w)
variable {i j : Nat}

theorem nat_word (hi : i < 2^256) : (word i).toNat = i := by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]

theorem word_nat (q : U256) : word q.toNat = q := BitVec.ofNat_toNat ..

theorem add (i j : Nat) : word i + word j = word (i+j) := (BitVec.ofNat_add ..).symm

theorem sub (i j : Nat) : word (i+j) - word j = word i := by
  rw [← add,add_sub_cancel_right]

theorem scale (i : Nat) : word i <<< 5 = word (32*i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_mul_mod,show (2:Nat)^5 = 32 from rfl,Nat.mul_comm]

theorem shift {q : U256} (i : Nat) : q >>> i = word (q.toNat / 2^i) := by
  rw [← Nat.shiftRight_eq_div_pow,← BitVec.toNat_ushiftRight,word_nat]

theorem mask {q : U256} {n : Nat} (hn : n ≤ 256) :
    q &&& word (2^n-1) = word (q.toNat % 2^n) := by
  apply BitVec.eq_of_toNat_eq
  have he : 2^n ≤ (2:Nat)^256 := Nat.pow_le_pow_right (by decide) hn
  rw [BitVec.toNat_and,nat_word (by omega),Nat.and_two_pow_sub_one_eq_mod,
    nat_word ((Nat.mod_lt _ (by positivity)).trans_le he)]

theorem ult (hi : i < 2^256) (hj : j < 2^256) :
    b2w ((word i).ult (word j)) = if i < j then 1 else 0 := by
  simp only [b2w,BitVec.ult_iff_toNat_lt,nat_word hi,nat_word hj]

theorem word_inj (hi : i < 2^256) (hj : j < 2^256) :
    word i = word j ↔ i = j := by
  refine ⟨fun h => ?_,congrArg _⟩
  simpa only [nat_word hi,nat_word hj] using congrArg BitVec.toNat h

theorem word_ne (hi : i < 2^256) (hn : i ≠ 0) : word i ≠ 0 :=
  fun h => hn ((word_inj hi (by decide : 0 < 2^256)).mp h)

theorem compare (hi : i < 2^256) (hj : j < 2^256) :
    b2w (word i = word j) = if i = j then 1 else 0 := by
  simp only [b2w,decide_eq_true_eq,word_inj hi hj]

theorem zero (q : U256) : b2w (q = 0) = if q = 0 then 1 else 0 := by
  simp only [b2w,decide_eq_true_eq]

theorem Contents.high {ds : List Nat} (h : Contents l g) (hr : Region l g)
    (hf : Fetched g i ds) (hp : 0 < ds.length) (hn : ds.length ≤ 32) :
    chip l i >>> (8 * (32 - ds.length)) = word (be ds) := by
  rw [shift,Nat.pow_mul,show (2:Nat)^8 = 256 from rfl,h.decode hr hf hp hn]

#assert_axioms nat_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms word_nat [propext, Classical.choice, Quot.sound] native []
#assert_axioms add [propext, Classical.choice, Quot.sound] native []
#assert_axioms sub [propext, Classical.choice, Quot.sound] native []
#assert_axioms scale [propext, Classical.choice, Quot.sound] native []
#assert_axioms shift [propext, Classical.choice, Quot.sound] native []
#assert_axioms mask [propext, Classical.choice, Quot.sound] native []
#assert_axioms ult [propext, Classical.choice, Quot.sound] native []
#assert_axioms word_inj [propext, Classical.choice, Quot.sound] native []
#assert_axioms word_ne [propext, Classical.choice, Quot.sound] native []
#assert_axioms compare [propext, Classical.choice, Quot.sound] native []
#assert_axioms zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Contents.high [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

