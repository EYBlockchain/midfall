import MidfallSecurity.Assembly.Headline
import Midfall.Spec.Setting

/-!
# Two separate targets for the Reference verifier

T2 consumes a complete honest opening. A producer should establish those
premises on its own outputs. A Rust refinement must also relate failures
and the conversion to calldata. These are different obligations.
-/
set_option autoImplicit false
noncomputable section
namespace Midfall.RepairPlan.Reference
open Midfall Midfall.Halo2 Midfall.Reference Midfall.Spec
open Midfall.Security Midfall.Security.Assembly Midfall.Security.Completeness
open Midfall.Security.Abstract Classical
open Midfall.Assumptions (r)
variable (S : Setting) (H : Hash) (I : GenInput)
    (C : Circuit (Fr r)) (τ : Fr r) (N : ℕ)

local notation "F" => Features.of I.render

/-- A relation for the plain, single-phase producer example. Bind usable
    advice cells to the assignment, allowing separate blinding rows. -/
def Produced (inst : Array (Fr r)) (w : Assignment (Fr r)) (out : Option Bytes) : Prop :=
  ∃ h : Honest C N,
    let ms := honestMsgs (P := S.pairing) h τ
    let ch := Abs.challenges H S.E F S.vk inst ms
    out = some (msgsWire S.E ms) ∧
    (∀ c < C.cs.numAdviceColumns, ∀ i < C.usable, (h.advice c).eval (C.ω ^ i) = w.advice c i) ∧
    IdentitiesHold S.E F S.vk h ch inst ∧ NoFailurePoint S.E F S.vk h ch inst

def Accepted (inst : Array (Fr r)) (out : Option Bytes) : Prop :=
  ∃ π, out = some π ∧
    verify (Gₜ := S.Gₜ) S.E H F S.params S.vk inst π = .ok ()

theorem produced_accepts (hE : EnvOk S.E F) (hd : DeltaOf S.E C)
    (hs : SrsOf (P := S.pairing) τ S.params)
    (hk : KeyOf (P := S.pairing) C F τ N S.vk)
    (inst : Array (Fr r)) (w : Assignment (Fr r)) (out : Option Bytes)
    (hn : inst.size < 2^31) (ho : Produced S H I C τ N inst w out) :
    Accepted S H I inst out := by
  obtain ⟨h, hw, _, hi, hf⟩ := ho
  exact ⟨_, hw, t2_headline (gamePending (P := S.pairing)) S.E H F S.params S.vk τ N C
    inst h hE hd hs hk hn hi hf⟩

/-- An actual producer and a finite uniform coin space are release inputs.
    A failed construction or a missing output counts against the cap. -/
abbrev Prover (seeds : ℕ) :=
  Array (Fr r) → Assignment (Fr r) → Fin seeds → Option Bytes

structure ProducerSpec {seeds : ℕ} (make : Prover seeds) (cap : ℕ) : Prop where
  plain : C.ChallengeFree
  existsInput : ∃ inst w, inst.size = I.ni ∧ C.Satisfied #[] inst w
  fits : I.ni ≤ C.n
  short : I.ni < 2^31
  useful : cap < seeds
  failures : ∀ inst w, inst.size = I.ni → C.Satisfied #[] inst w →
    (Finset.univ.filter fun i => ¬ Produced S H I C τ N inst w (make inst w i)).card ≤ cap

theorem failure_count {seeds cap : ℕ} (make : Prover seeds)
    (spec : ProducerSpec S H I C τ N make cap)
    (hE : EnvOk S.E F) (hd : DeltaOf S.E C) (hs : SrsOf (P := S.pairing) τ S.params)
    (hk : KeyOf (P := S.pairing) C F τ N S.vk)
    (inst : Array (Fr r)) (w : Assignment (Fr r)) (hi : inst.size = I.ni)
    (hw : C.Satisfied #[] inst w) :
    (Finset.univ.filter fun i => ¬ Accepted S H I inst (make inst w i)).card ≤ cap := by
  refine le_trans (Finset.card_le_card ?_) (spec.failures inst w hi hw)
  apply Finset.monotone_filter_right
  intro i _ hn ho
  exact hn (produced_accepts S H I C τ N hE hd hs hk inst w _ (hi ▸ spec.short) ho)

/-- Non-vacuity control. With the same profile and key there must be
    an actual satisfying input and a successful seed for the producer. -/
theorem producer_witness {seeds cap : ℕ} (make : Prover seeds)
    (spec : ProducerSpec S H I C τ N make cap)
    (hE : EnvOk S.E F) (hd : DeltaOf S.E C) (hs : SrsOf (P := S.pairing) τ S.params)
    (hk : KeyOf (P := S.pairing) C F τ N S.vk) :
    ∃ inst w i, inst.size = I.ni ∧ C.Satisfied #[] inst w ∧
      Accepted S H I inst (make inst w i) := by
  obtain ⟨inst, w, hi, hw⟩ := spec.existsInput
  have hf := failure_count S H I C τ N make spec hE hd hs hk inst w hi hw
  by_contra hn
  have hall : ∀ i, ¬ Accepted S H I inst (make inst w i) :=
    fun i ha => hn ⟨inst, w, i, hi, hw, ha⟩
  have hc : seeds ≤ cap := by simpa [hall] using hf
  exact Nat.not_le_of_gt spec.useful hc

/-- Observations for one fixed Rust build, key and configuration. The outer
    option records termination. The adapter must justify each fault mapping. -/
structure RustAPI where
  verify : Array (Fr r) → Bytes → Option (Except Fault Unit)
  repack : Array (Fr r) → Bytes → Option (Option Bytes)
  accumulator : Array (Fr r) → Option Bool

def Carried (api : RustAPI) (ni : ℕ) (cd : Bytes) : Prop :=
  ∃ π inst, inst.size = ni ∧ api.verify inst π = some (.ok ()) ∧
    api.repack inst π = some (some cd) ∧ api.accumulator inst = some true

structure RustRefines (api : RustAPI) : Prop where
  verdict : ∀ inst π, api.verify inst π =
    some (verify (Gₜ := S.Gₜ) S.E H F S.params S.vk inst π)
  bytes : ∀ inst π, api.repack inst π =
    some (repack (Gₜ := S.Gₜ) S.E H F S.vk inst π)
  acc : ∀ inst, api.accumulator inst =
    some (decide (accumulatorOk S.E S.params S.vk I.config.accumulator inst))

/-- This transport theorem does not instantiate the Rust API. -/
theorem carried_iff (api : RustAPI) (h : RustRefines S H I api) (cd : Bytes) :
    Carried api I.ni cd ↔ S.RustAccepts H I cd := by
  simp only [Carried, Setting.RustAccepts, Midfall.Reference.Accepts, h.verdict,
    h.bytes, h.acc, Option.some.injEq, decide_eq_true_eq]

#print axioms produced_accepts
#print axioms failure_count
#print axioms producer_witness
#print axioms carried_iff
end Midfall.RepairPlan.Reference
end
