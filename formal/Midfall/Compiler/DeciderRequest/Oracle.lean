import Midfall.Compiler.DeciderRequest.Deploy
import Midfall.Compiler.Ceremony.Oracle

/-! An executable public-pairing oracle boundary on the exact frame required by a binary request. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.DeciderRequest

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2
open Midfall.Yul
open Request (Codec Octets pack unpack)
local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Decider (Build Target Files)
variable {q : Input} {bs : Bytes} {t : Target} {fuel maxK : Nat}
  {job : Build} {f : Option Bytes} {files : Files}

variable {gi gj : Model} {u : Target}

variable {frame : Bytes} {oracle : Bytes → Option Bytes}

theorem ceremony_frame (h : frameOf bs = some (some frame)) :
    ∃ x : Ceremony.Input, Ceremony.frameOf (Ceremony.encode x) = some frame := by
  obtain ⟨q,_,he⟩ := Option.map_eq_some_iff.mp h
  cases hs : q.setup with
  | none => rw [Input.frame_test hs] at he; cases he
  | some a =>
    rcases a with ⟨xs,p⟩
    rw [Input.frame_public hs .qvm,Option.some.injEq] at he
    let x := q.publicInput .qvm xs p
    refine ⟨x.ceremony,?_⟩
    rw [Ceremony.frame_encode]
    exact congrArg some ((Compact.Public.frame_eq x.sums_ok).symm.trans he)

theorem frame_valid (h : frameOf bs = some (some frame)) :
    frame.size = 768 ∧ pairingValidInput frame = true := by
  obtain ⟨_,hf⟩ := ceremony_frame h
  exact ⟨Ceremony.frame_size hf,Ceremony.frame_valid hf⟩

theorem response_iff (product : PairingProduct) (h : frameOf bs = some (some frame)) :
    pairingOutput product frame = some Ceremony.success ↔ product frame = true := by
  obtain ⟨_,hf⟩ := ceremony_frame h
  exact Ceremony.response_iff hf

/-- An oracle is asked for one EIP-2537 result on a ceremony request and
is never called for a disposable public test request. The entire reply
must be the 32-byte, big-endian encoding of one. -/
def approved (oracle : Bytes → Option Bytes) : Option Bytes → Bool
  | none => true
  | some f => decide (oracle f = some Ceremony.success)

/-- Correctness is required only for the positive reply on the exact
public frame. No property of the evaluator or compiler is assumed. -/
def Sound (bs : Bytes) (oracle : Bytes → Option Bytes) : Prop :=
  ∀ f, frameOf bs = some (some f) → oracle f = some Ceremony.success →
    pairingOutput Backend.product f = some Ceremony.success

theorem approved_ok (hs : Sound bs oracle) (hf : frameOf bs = some f)
    (ok : approved oracle f = true) : Positive f := by
  cases f with
  | none => trivial
  | some frame =>
    rw [approved,decide_eq_true_eq] at ok
    exact (response_iff _ hf).mp (hs frame hf ok)

theorem approved_iff (hf : frameOf bs = some f) :
    approved (pairingOutput Backend.product) f = true ↔ Positive f := by
  cases f with
  | none => exact iff_of_true rfl trivial
  | some frame =>
    rw [approved,decide_eq_true_eq,Positive]
    exact response_iff _ hf

def reviewed (maxK fuel : Nat) (bs : Bytes) (t : Target)
    (oracle : Bytes → Option Bytes) : Option Build := do
  let (f,j) ← bounded maxK fuel bs t
  if approved oracle f then some j else none

theorem reviewed_iff : reviewed maxK fuel bs t oracle = some job ↔
    ∃ f, bounded maxK fuel bs t = some (f,job) ∧ approved oracle f = true := by
  constructor
  · intro h
    obtain ⟨⟨f,j⟩,hp,he⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at he
    split at he
    · rename_i ho
      cases he
      exact ⟨_,hp,ho⟩
    contradiction
  · rintro ⟨f,hp,ho⟩
    simp [reviewed,hp,ho]

theorem reviewed_ok (h : reviewed maxK fuel bs t oracle = some job)
    (hs : Sound bs oracle) :
    ∃! gi, Certified fuel bs t gi job ∧ gi.vk.domain.k ≤ maxK := by
  obtain ⟨f,hp,ho⟩ := reviewed_iff.mp h
  exact bounded_correct hp (approved_ok hs (generated_frame (bounded_ok hp)) ho)

#assert_axioms ceremony_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms frame_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms response_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms approved_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms approved_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms reviewed_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms reviewed_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.DeciderRequest

