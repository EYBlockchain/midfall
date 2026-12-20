import Midfall.Compiler.Constructor.Profile
import Midfall.Compiler.Opening.Records

/-!
Contiguous scratch windows of EVM words. The predicates below describe
actual bytes at the call site, including every 32-byte network-order
limb. They compose across mstore and mcopy and split at any word.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Constructor

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop Outcome)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord
  bytesOfWords bytesNatBE katG1GenWords katG1DoubleWords katG1NegWords katG2GenWords
  katOffSubgroupWords)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Source (Body Verifier)
open Midfall.CheckedGenerator.Opening (Frame Outside bytesAt_add bytesAt_take bytesAt_size)

theorem words_snoc (xs : List Nat) (x : Nat) :
    bytesOfWords (xs ++ [x]) = bytesOfWords xs ++ bytesNatBE x 32 := by
  rw [bytesOfWords, List.foldl_append, List.foldl_cons, List.foldl_nil, bytesAppend_eq_append]
  rfl

theorem words_single (x : Nat) : bytesOfWords [x] = bytesNatBE x 32 := by
  rw [← List.nil_append [x], words_snoc, show bytesOfWords [] = ByteArray.empty by rfl,
    ByteArray.empty_append]

theorem words_append (xs ys : List Nat) :
    bytesOfWords (xs ++ ys) = bytesOfWords xs ++ bytesOfWords ys := by
  induction ys using List.reverseRecOn with
  | nil =>
    rw [List.append_nil, show bytesOfWords [] = ByteArray.empty by rfl,ByteArray.append_empty]
  | append_singleton ys y ih =>
    rw [← List.append_assoc, words_snoc, ih, words_snoc, ByteArray.append_assoc]

theorem words_size (xs : List Nat) : (bytesOfWords xs).size = 32*xs.length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [words_snoc, ByteArray.size_append, ih, bytesNatBE_size,List.length_append]
    simp [Nat.mul_add]

theorem zeros_add (a b : Nat) : zeros (a+b) = zeros a ++ zeros b := by
  rw [zeros,List.replicate_add,words_append]
  rfl

theorem zeros_size (n : Nat) : (zeros n).size = 32*n := by
  rw [zeros, words_size, List.length_replicate]

structure Span (s : EvmState) (p : Nat) (xs : List Nat) : Prop where
  bytes : bytesAt s p (32*xs.length) = bytesOfWords xs

variable {s t u : EvmState} {p q n k x : Nat} {xs ys : List Nat}

theorem Span.empty (s : EvmState) (p : Nat) : Span s p [] := ⟨rfl⟩

theorem Span.of_bytes (h : bytesAt s p n = bytesOfWords xs) : Span s p xs := by
  have he : n = 32*xs.length := by rw [← words_size, ← h, bytesAt_size]
  exact ⟨he ▸ h⟩

theorem Span.get (h : Span s p xs) (hn : 32*xs.length = n) :
    bytesAt s p n = bytesOfWords xs := hn ▸ h.bytes

theorem Span.append (hx : Span s p xs) (hy : Span s (p+32*xs.length) ys) :
    Span s p (xs ++ ys) := by
  constructor
  rw [List.length_append,Nat.mul_add,bytesAt_add,hx.bytes,hy.bytes,words_append]

theorem Span.split (h : Span s p (xs ++ ys)) :
    Span s p xs ∧ Span s (p+32*xs.length) ys := by
  have hw := h.bytes
  rw [List.length_append,Nat.mul_add,words_append] at hw
  have hx := bytesAt_take s p (32*xs.length + 32*ys.length) 0 (32*xs.length) (by omega)
  have hy := bytesAt_take s p (32*xs.length + 32*ys.length) (32*xs.length)
    (32*ys.length) (le_refl _)
  rw [hw,Nat.add_zero,Lowering.bytesTake_append_left (a := bytesOfWords xs) (i := 0) (n := 32*xs.length) (by rw [words_size]; omega),
    bytesTake_whole_of_size (words_size xs)] at hx
  rw [hw,Lowering.bytesTake_append_right (a := bytesOfWords xs) (i := 32*xs.length) (by rw [words_size]),words_size,Nat.sub_self,
    bytesTake_whole_of_size (words_size ys)] at hy
  exact ⟨⟨(Option.some.inj hx).symm⟩,⟨(Option.some.inj hy).symm⟩⟩

theorem Span.head (h : Span s p (x :: xs)) : Span s p [x] ∧ Span s (p+32) xs :=
  Span.split (xs := [x]) (ys := xs) h

theorem Span.read (h : Span s p [x]) (hx : x < 2^256) :
    loadWord s.memory p = word x := by
  have hb : bytesAt s p 32 = bytesNatBE x 32 := (h.get rfl).trans (words_single x)
  have hr : readBytes s.memory p 32 = (bytesNatBE x 32).data.toList := by
    simpa [bytesAt] using congrArg Array.toList (congrArg ByteArray.data hb)
  rw [LoweringV3.loadWord_eq_wordFrom_readBytes,hr]
  exact LoweringV3.ModexpGeneral.wordFrom_bytesNatBE x hx

theorem Span.outside (h : Span s p xs) (hout : Outside s t q n)
    (hd : p+32*xs.length ≤ q ∨ q+n ≤ p) : Span t p xs :=
  ⟨(hout.bytes hd).trans h.bytes⟩

theorem Span.preserve (h : Span s p xs) (hm : t.memory = s.memory) : Span t p xs := by
  constructor
  rw [bytesAt,hm]; exact h.bytes

theorem Span.zeros (h : Span s p (List.replicate n 0)) : bytesAt s p (32*n) = Constructor.zeros n :=
  h.get (by rw [List.length_replicate])

theorem outside_join (h : Outside s t p n) (g : Outside t u (p+n) k) :
    Outside s u p (n+k) := by
  intro i hi
  exact (g i (by omega)).trans (h i (by omega))

#assert_axioms words_append [propext, Quot.sound] native []
#assert_axioms Span.split [propext, Classical.choice, Quot.sound] native []
#assert_axioms Span.read [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
