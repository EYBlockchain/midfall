import Midfall.Compiler.CarriedExample.Native
import Midfall.Compiler.Backend.ExampleNative
import Midfall.Compiler.Decider.Wire

/-! The method arguments do not depend on placement, optimizer choice,
or the deployed evaluator. The two calldata strings agree up to their
last word, the scalar multiplying the inverse generator. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.CarriedExample

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM Midfall.CheckedGenerator

local instance wireG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance wireG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.Lowering

private def repacked : Option Bytes := do
  let l ← Solidity.callLayout (input .qvm)
  (repackProof (p := r) (RepackedProofLayoutPlan.fromProofLayout l)
    Backend.Example.env.g1 proof).toOption

def payload := repacked.getD Bytes.empty

set_option maxRecDepth 8192 in
theorem payload_size : payload.size = 800 := by decide +kernel

private theorem repack : repacked = some payload := by
  have h := payload_size
  unfold payload at *
  cases e : repacked with
  | none => rw [e] at h; contradiction
  | some c => rfl

def calldata (b : Bool) : Bytes :=
  encodeCalldataRaw payload ((instances b).toList.map frWord)

private def fixed : List Word256 := ((instances true).toList.take 11).map frWord

def last (b : Bool) := frWord (if b then (-1 : Fr r) else 1)

private theorem instanceWords (b : Bool) :
    (instances b).toList.map frWord = fixed ++ [last b] := by
  cases b <;> decide +kernel

def common : Bytes :=
  let head := bytesToNats fnSigVerifyProof ++ toU256BeBytes 0x40 ++
    toU256BeBytes (0x40 + 0x20 + payload.size) ++ toU256BeBytes payload.size
  bytesFromNats (head ++ bytesToNats payload ++ (toU256BeBytes 12 ++
    fixed.flatMap fun w => toU256BeBytes w.toNat))

theorem split (b : Bool) : calldata b = common ++ wordToBytesBE (last b) := by
  unfold calldata encodeCalldataRaw Generator.encodeCalldata common
  rw [instanceWords]
  have hf : fixed.length = 11 := by decide +kernel
  simp only [List.length_append,hf,List.length_singleton,List.flatMap_append,
    List.flatMap_singleton,← List.append_assoc]
  rw [bytesFromNats_append,bytesFromNats_toU256BeBytes]
  rfl

theorem size (b : Bool) : (calldata b).size = 1316 := by
  have hs : (fixed.flatMap fun w => toU256BeBytes w.toNat).length = 352 := by
    have gen : ∀ xs : List Word256,
        (xs.flatMap fun w => toU256BeBytes w.toNat).length = 32 * xs.length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons,List.length_append,toU256BeBytes_length,ih,List.length_cons]
        omega
    rw [gen,show fixed.length = 11 by decide +kernel]
  rw [split,ByteArray.size_append]
  have hw : (wordToBytesBE (last b)).size = 32 := by cases b <;> decide +kernel
  simp only [common,bytesFromNats_size,List.length_append,bytesToNats_length,
    toU256BeBytes_length,payload_size,hs,hw]
  rfl

theorem distinct : calldata true ≠ calldata false := by
  intro e
  rw [split,split] at e
  have h := congrArg (fun bs => ByteArray.data bs |>.toList) e
  simp only [ByteArray.data_append,Array.toList_append,List.append_cancel_left_eq] at h
  exact (by decide +kernel :
    (wordToBytesBE (last true)).data.toList ≠ (wordToBytesBE (last false)).data.toList) h

private theorem some_ok {α ε : Type} {x : Except ε α} {a : α}
    (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | ok v => exact congrArg Except.ok (Option.some.inj h)
  | error _ => contradiction

variable {budget : Nat} {t : Decider.Target} {job : Decider.Build} {v : Source.Verifier}

theorem encoded (h : Decider.Built budget (input t) t job v) (b : Bool) :
    job.encode (input t) proof (instances b) = .ok (calldata b) := by
  have hl : Solidity.callLayout (input .qvm) = some job.out.out.plan.proofLayout := h.layout
  have hp := repack
  simp only [repacked,hl,Backend.Example.env_eq,Option.bind_eq_bind,Option.bind_some] at hp
  have hr := some_ok hp
  change repackThenEncode (p := r) 12
    (RepackedProofLayoutPlan.fromProofLayout job.out.out.plan.proofLayout)
    Backend.Example.input.E.g1 proof (instances b) = _
  unfold repackThenEncode
  rw [hr]
  simp [Except.mapError,bind,Except.bind,(instanceShape b).1,calldata]

theorem method (h : Decider.Built budget (input t) t job v) (b : Bool) :
    Runtime.Method (calldata b) :=
  h.method_of_encoding Backend.codec.toG1CodecLaws (encoded h b)

theorem raw (h : Decider.Built budget (input t) t job v) (b : Bool) :
    Decider.Raw (input t) job.out (calldata b) ↔ b = true :=
  (Decider.encoded (gi := input t) (out := job.out) h.engine.wire Backend.codec.toG1CodecLaws
    (instanceShape b).1 (encoded h b)).symm.trans (verdict t b)

/-- A concrete backend for the two calls in any correctly installed
context. The source decides both verdicts on the proved raw bytes. -/
theorem replay (h : Decider.Built budget (input t) t job v)
    {C : Decider.Context} (hi : Decider.Installed job.out t.pin C)
    (hw : C.world.callvalue = 0) (b : Bool) :
    Solidity.Exact (Solidity.fresh C.world (calldata b))
      (Decider.Run Backend.product Backend.gas job.files C (calldata b)) (b = true) := by
  rw [← raw h b]
  exact h.runtime ⟨Backend.holds,Backend.codec,Backend.functional⟩
    (Decider.can_sample _ _) hi hw (method h b)

#assert_axioms payload_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms split [propext, Classical.choice, Quot.sound] native []
#assert_axioms size [propext, Classical.choice, Quot.sound] native []
#assert_axioms distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms encoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms method [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms replay [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.CarriedExample

