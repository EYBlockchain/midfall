import Midfall.Compiler.Constructor.Span

/-!
The generated wide-MSM test uses a positive number of all-zero
records. Prove the concrete byte parser, membership and complete
fold for arbitrary length. No MSM proof oracle is required.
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


open Midfall.Yul (g1MsmPairs? g1MsmPairBytes g1Bytes frBytes g1PointMsmValid
  g1MsmValidInput g1MsmOutput fpOps affineAdd affineSmul)

theorem zeros_take {n i k : Nat} (h : i+k ≤ n) :
    bytesTake (zeros n) (32*i) (32*k) = some (zeros k) := by
  rw [show n = i+(k+(n-(i+k))) by omega,zeros_add,
    Lowering.bytesTake_append_right (by rw [zeros_size]),zeros_size,Nat.sub_self,
    zeros_add,Lowering.bytesTake_append_left (by rw [zeros_size]; omega)]
  exact bytesTake_whole_of_size (zeros_size k)

set_option maxRecDepth 100000 in
theorem zero_point : Yul.g1Of? (zeros 4) = some (0,0) := by decide

set_option maxRecDepth 100000 in
theorem zero_back : Yul.g1PointBytes (0,0) = zeros 4 := by decide

set_option maxRecDepth 100000 in
theorem zero_scalar : bytesToNatBE (zeros 1) = 0 := by decide

def zeroRecord : (Nat × Nat) × Nat := ((0,0),0)

theorem parse_zero_records {n i k : Nat} (h : i+5*k ≤ n)
    (acc : List ((Nat × Nat) × Nat)) :
    g1MsmPairs?.go (zeros n) (32*i) k acc =
      some (acc.reverse ++ List.replicate k zeroRecord) := by
  induction k generalizing i acc with
  | zero => simp [g1MsmPairs?.go]
  | succ k ih =>
    have hp := zeros_take (n := n) (i := i) (k := 4) (by omega)
    have hq := zeros_take (n := n) (i := i+4) (k := 1) (by omega)
    rw [Nat.mul_add] at hq
    rw [g1MsmPairs?.go, show Yul.g1Bytes = 32*4 by rfl,show Yul.frBytes = 32*1 by rfl,
      hp,hq]
    dsimp only
    rw [zero_point,zero_scalar,show Yul.g1MsmPairBytes = 32*5 by rfl,← Nat.mul_add]
    dsimp only
    rw [ih (by omega),List.replicate_succ,List.reverse_cons,List.append_assoc]
    rfl

theorem wide_pairs {n : Nat} (hn : 0 < n) :
    g1MsmPairs? (zeros (5*n)) = some (List.replicate n zeroRecord) := by
  rw [g1MsmPairs?,zeros_size,show Yul.g1MsmPairBytes = 160 by rfl,
    ite_eq_right (by simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne]; omega),
    show 32*(5*n)/160 = n by omega]
  exact parse_zero_records (i := 0) (by omega) []

theorem wide_valid (n : Nat) :
    (List.replicate n zeroRecord).all (fun pr => g1PointMsmValid pr.1) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.all_cons,ih]
    rfl

theorem wide_result (n : Nat) :
    (List.replicate n zeroRecord).foldl
      (fun ac pr => affineAdd fpOps ac (affineSmul fpOps pr.2 pr.1)) (0,0) = (0,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    exact ih

theorem wide_msm {n : Nat} (hn : 0 < n) :
    g1MsmValidInput (zeros (5*n)) = true ∧ g1MsmOutput (zeros (5*n)) = some (zeros 4) := by
  rw [g1MsmValidInput,g1MsmOutput,wide_pairs hn]
  dsimp only
  rw [wide_valid,ite_eq_left rfl,wide_result,zero_back]
  exact ⟨rfl,rfl⟩

#assert_axioms wide_msm [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
