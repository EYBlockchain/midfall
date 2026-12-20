import Midfall.Compiler.Opening.Curve

/-!
The symbolic heap and the real EIP-2537 parser agree at every successive
160-byte record. Reads use the pre-call memory, even when the output
overlaps an input.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (Value Locals bindings modulus restore get update)
open Midfall.CheckedGenerator.Vm.Execution (Opcode Expr Stmt Block Code arguments)
open Midfall.LoweringV2 (callsOf)
open Midfall.Yul.Bridge (hits honestOf ofOutcome toYulReq)


theorem bytesAt_size (s : EvmState) (p n : Nat) : (bytesAt s p n).size = n := by
  simp [bytesAt,ByteArray.size,readBytes]
open Midfall.LoweringV3.PcsRows (readBytes_append bytesToNatBE_readBytes_32)
open Midfall.Yul (g1MsmPairs? g1MsmPairBytes g1Bytes frBytes)
open Vm.Execution (r_bound)

theorem bytesAt_add (s : EvmState) (p m n : Nat) :
    bytesAt s p (m+n) = bytesAt s p m ++ bytesAt s (p+m) n := by
  unfold bytesAt
  rw [readBytes_append]
  apply ByteArray.ext
  simp

theorem bytesAt_take (s : EvmState) (p n k m : Nat) (h : k+m ≤ n) :
    bytesTake (bytesAt s p n) k m = some (bytesAt s (p+k) m) := by
  rw [show n = k+(m+(n-(k+m))) by omega,bytesAt_add,
    Lowering.bytesTake_append_right (by rw [bytesAt_size]),bytesAt_size,Nat.sub_self,
    bytesAt_add,Lowering.bytesTake_append_left (by rw [bytesAt_size]; omega)]
  exact bytesTake_whole_of_size (bytesAt_size _ _ _)

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {ι : Inputs G} {s t : EvmState} {h : Heap} {p n k off : Nat} {qs : Point}

theorem msm_records (c : Curve ι.codec) (hr : Ready ι s t h)
    (hb : off + k*160 ≤ n) (hs : msmPoints h k (p+off) = some qs)
    (acc : List ((Nat × Nat) × Nat)) :
    ∃ vs : List (Record G), weighted vs = sumPoint ι qs ∧
      g1MsmPairs?.go (bytesAt t p n) off k acc =
        some (acc.reverse ++ vs.map (encodeRecord ι.codec)) := by
  induction k generalizing off qs acc with
  | zero =>
    rw [msmPoints] at hs
    cases hs
    exact ⟨[],rfl,by simp [g1MsmPairs?.go]⟩
  | succ k ih =>
    rw [msmPoints] at hs
    obtain ⟨xs,hxs,hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨w,hw,hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨a,ha,hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨ys,hys,hs⟩ := Option.bind_eq_some_iff.mp hs
    cases hs
    rw [Nat.add_assoc] at hys
    let Q := sumPoint ι xs
    let v : Record G := (Q,a.eval ι.scalar)
    obtain ⟨vs,hval,hgo⟩ := ih (off := off+160) (by omega) hys
      (encodeRecord ι.codec v :: acc)
    refine ⟨v::vs, ?_, ?_⟩
    · rw [sumPoint_append,sumPoint_scaled,weighted,hval]
    have hpb : bytesTake (bytesAt t p n) off g1Bytes = some (ι.codec.toEip Q) := by
      change bytesTake (bytesAt t p n) off 128 = _
      rw [bytesAt_take _ _ _ _ _ (by omega),hr.point hxs]
    have hsb : bytesTake (bytesAt t p n) (off+g1Bytes) frBytes =
        some (bytesAt t (p+off+128) 32) := by
      change bytesTake (bytesAt t p n) (off+128) 32 = _
      rw [bytesAt_take _ _ _ _ _ (by omega),Nat.add_assoc]
    have hword : bytesToNatBE (bytesAt t (p+off+128) 32) = (a.eval ι.scalar).val := by
      unfold bytesAt
      rw [bytesToNatBE_readBytes_32,hr.load hw,← Value.canonical_eval ha,frWord_toNat r_bound]
    rw [g1MsmPairs?.go,hpb,hsb]
    dsimp only
    rw [c.decode,hword]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at hgo
    exact hgo

theorem msm_records_full (c : Curve ι.codec) (hr : Ready ι s t h)
    (hlen : n > 0) (hm : n%160 = 0) (hs : msmPoints h (n/160) p = some qs) :
    Yul.g1MsmRelation.validInput (bytesAt t p n) = true ∧
    Yul.g1MsmRelation.output (bytesAt t p n) = some (ι.codec.toEip (sumPoint ι qs)) := by
  obtain ⟨vs,hv,hgo⟩ := msm_records (p := p) (n := n) (off := 0) (k := n/160)
    c hr (by omega) hs []
  have hp : g1MsmPairs? (bytesAt t p n) = some (vs.map (encodeRecord ι.codec)) := by
    rw [g1MsmPairs?,bytesAt_size,ite_eq_right (by
      simp [show g1MsmPairBytes = 160 from rfl,hm,Nat.ne_of_gt hlen])]
    exact hgo
  rw [← hv]
  exact c.msm hp

theorem add_record {rs : Point} (c : Curve ι.codec) (hr : Ready ι s t h)
    (hq : pointAt h p = some qs) (hs : pointAt h (p+128) = some rs) :
    Yul.g1AddRelation.validInput (bytesAt t p 256) = true ∧
    Yul.g1AddRelation.output (bytesAt t p 256) =
      some (ι.codec.toEip (sumPoint ι (qs ++ rs))) := by
  rw [show (256 : Nat) = 128+128 from rfl,bytesAt_add,hr.point hq,hr.point hs,
    sumPoint_append,← bytesAppend_eq_append]
  exact accepted_add (c.add _ _)

#assert_axioms msm_records_full [propext, Classical.choice, Quot.sound] native []
#assert_axioms add_record [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
