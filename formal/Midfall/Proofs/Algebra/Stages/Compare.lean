import Midfall.Proofs.Algebra.Stages.Parts

/-!
# Midfall.Proofs.Algebra.Stages.Compare: part 2 from the comparison with the Reference

## Purpose
A typed program is two functions: the accumulator's early check (`acc`) and everything from the
transcript to the two inputs of the pairing (`main`). Its verdict `Program.Tacc` is the
contract's last step: the batching with the accumulator and one pairing check. This file proves
part 2 (`Part2Sound`, `Part2Complete`) for every program that agrees with the Reference stage by
stage (`Agrees`). Layer: algebra (SPEC §10), part 2.

## Main definitions
* `PairIn G`: the two G1 inputs of the pairing.
* `Program F G`: the two functions.
* `batchT`, `checkT`: the batching with the accumulator and the pairing check.
* `Program.Tacc`: the typed verdict.
* `Agrees`: the comparisons V1 to V6 in five fields. Each names the event it lets through.

## Main statements
* `part2Sound_of_agrees`, `part2Complete_of_agrees`: part 2 from `Agrees`.

## Proof strategy
Soundness: an accepting typed run has the Reference's two points (or A1 holds). Without an
accumulator the typed check is `DualMSM.check`. With one, the typed check is the batched
equation; either both of Rust's equations hold, and Rust accepts, or the event A3 holds by
definition. Completeness: Rust's two equations give the batched one
(`batchedPairingCheck_of_both`), unless the challenge is in the domain (A2).

## Assumptions
None: the exclusions A1, A2, A3 appear as disjuncts, exactly where `Agrees` lets them in.

## Not covered
`Agrees` for the program of a plan: `agrees_gen` (`Midfall/Proofs/Algebra/Main.lean`), from
`stageAgrees_of` (`Stages/Glue/Agrees.lean`) and `Stages/Entry/Accumulator.lean`.

## References
docs/STAGES.md §4; `Midfall/Spec/Exclusions.lean` §2 and §3.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering

/-- The two G1 inputs of the final pairing: `lhs` is paired with `[τ]₂`, `rhs` with `-[1]₂`. -/
structure PairIn (G : Type) where
  /-- `PAIRING_LHS_MPTR`; Rust's `DualMSM.left`. -/
  lhs : G
  /-- `PAIRING_RHS_MPTR`; Rust's `DualMSM.right`. -/
  rhs : G

/-- **A typed program**: what the generated code computes on public inputs and messages. `none`
    is a rejection. -/
structure Program (F G : Type) where
  /-- The accumulator's early check (`VkLoading.yul:117-131`), before the transcript: its two
      points, `some none` when the configuration has no accumulator. -/
  acc : Array F → Option (Option (G × G))
  /-- From the transcript to the opening block: the two inputs of the pairing. -/
  main : Array F → List (Msg F G) → Option (PairIn G)

section
variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The batching with the accumulator** (`FinalPairing.yul:14-64`): each side of the proof plus
    `α` times the side of the accumulator, `α` hashed from the four points. Without an
    accumulator the two points are unchanged. -/
def batchT (H : Hash) (g1 : G1Codec G₁) : Option (G₁ × G₁) → PairIn G₁ → PairIn G₁
  | none, k => k
  | some (AL, AR), k =>
      let α : Fr p := batchAlpha H g1 k.lhs k.rhs AL AR
      ⟨k.lhs * gsmul α AL, k.rhs * gsmul α AR⟩

/-- **The pairing check** (`FinalPairing.yul:79`), in Rust's orientation. -/
def checkT (params : ParamsVerifierKZG G₁ G₂) (k : PairIn G₁) : Prop :=
  rustPairingCheck params k.lhs k.rhs

/-- **The typed verdict**: both functions succeed and the batched points pass the check. -/
def Program.Tacc (T : Program (Fr p) G₁) (H : Hash) (g1 : G1Codec G₁)
    (params : ParamsVerifierKZG G₁ G₂) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) : Prop :=
  ∃ a k, T.acc inst = some a ∧ T.main inst ms = some k ∧
    checkT params (batchT (p := p) H g1 a k)

/-- **The program agrees with the Reference** (V1 to V6), on `ni` public inputs and messages of
    kinds `K`. -/
structure Agrees (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (K : List WireSlot) (T : Program (Fr p) G₁) : Prop where
  /-- V1, V2, V4, V5, V6, soundness: if `main` succeeds, the Rust run reaches the same two
      points, or the lookup inversion panics (A1). -/
  main_sound : ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (k : PairIn G₁),
    inst.size = ni → ms.map Msg.slot = K → T.main inst ms = some k →
    (∃ g, prepareMsgs (Gₜ := Gₜ) E H F vk inst ms = .ok g ∧
      g.left.eval = k.lhs ∧ g.right.eval = k.rhs) ∨ A1Msgs E H F vk inst ms
  /-- The same, completeness: if the Rust run reaches its two points, `main` computes them, or the
      evaluation challenge is in the domain (A2). -/
  main_complete : ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (g : DualMSM (Fr p) G₁ G₂ Gₜ), inst.size = ni → ms.map Msg.slot = K →
    prepareMsgs (Gₜ := Gₜ) E H F vk inst ms = .ok g →
    T.main inst ms = some ⟨g.left.eval, g.right.eval⟩ ∨ A2Msgs E H F vk inst ms
  /-- V3: without an accumulator the early check does nothing. -/
  acc_none : acc = none → ∀ inst : Array (Fr p), inst.size = ni → T.acc inst = some none
  /-- V3: with an accumulator, the early check passes exactly when Rust reads an accumulator
      from the public inputs, and its points are the evaluations of the two sides. -/
  acc_some : ∀ enc, acc = some enc → ∀ (inst : Array (Fr p)) (o : Option (G₁ × G₁)),
    inst.size = ni →
    (T.acc inst = some o ↔ ∃ a : KzgAcc (Fr p) G₁ G₂ Gₜ, readAcc E.g1 vk enc inst = some a ∧
      o = some (a.lhs.eval (selfVkFixedBases (P := P) vk),
        a.rhs.eval (selfVkFixedBases (P := P) vk)))
  /-- V3: on an accumulator read from the public inputs, Rust's check is its pairing equation
      (every base name is found). -/
  acc_check : ∀ enc, acc = some enc → ∀ (inst : Array (Fr p)) (a : KzgAcc (Fr p) G₁ G₂ Gₜ),
    inst.size = ni → readAcc E.g1 vk enc inst = some a →
    (KzgAcc.check a params (selfVkFixedBases (P := P) vk) = .ok true ↔
      rustPairingCheck params (a.lhs.eval (selfVkFixedBases (P := P) vk))
        (a.rhs.eval (selfVkFixedBases (P := P) vk)))

/-- The Rust verdict on messages, from the final points and their check. -/
theorem verifyMsgs_ok_of (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (g : DualMSM (Fr p) G₁ G₂ Gₜ)
    (hg : prepareMsgs (Gₜ := Gₜ) E H F vk inst ms = .ok g)
    (hc : rustPairingCheck params g.left.eval g.right.eval) :
    verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () := by
  have hb := (dualMSM_check_iff g params).mpr hc
  unfold verifyMsgs
  rw [hg]
  show (do unless DualMSM.check g params do throw (Fault.error Error.opening) :
    Except Fault Unit) = .ok ()
  rw [hb]
  rfl

/-- **Part 2, soundness, from `Agrees`.**

    In words: if the typed program accepts public inputs and messages of the scheduled kinds,
    then Rust accepts them and the accumulator, or the lookup inversion panics (A1), or the
    batched pairing cancels (A3).

    Where the exclusions enter: A1 only through `Agrees.main_sound`; A3 only here, when the
    batched equation holds and Rust's two equations do not both hold. -/
theorem part2Sound_of_agrees (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (K : List WireSlot) (T : Program (Fr p) G₁)
    (h : Agrees E H F params vk ni acc K T) :
    Part2Sound E H F params vk ni acc K (T.Tacc H E.g1 params) := by
  intro inst ms hn hk ⟨a, k, ha, hm, hchk⟩
  rcases h.main_sound inst ms k hn hk hm with ⟨g, hg, hl, hr⟩ | h1
  · cases acc with
    | none =>
        have := h.acc_none rfl inst hn
        rw [ha] at this
        cases this
        refine .inl ⟨verifyMsgs_ok_of E H F params vk inst ms g hg ?_, trivial⟩
        rw [hl, hr]; exact hchk
    | some enc =>
        obtain ⟨A, hA, rfl⟩ := (h.acc_some enc rfl inst a hn).mp ha
        by_cases hboth : rustPairingCheck params k.lhs k.rhs ∧
            rustPairingCheck params (A.lhs.eval (selfVkFixedBases (P := P) vk))
              (A.rhs.eval (selfVkFixedBases (P := P) vk))
        · refine .inl ⟨verifyMsgs_ok_of E H F params vk inst ms g hg ?_, A, hA, ?_⟩
          · rw [hl, hr]; exact hboth.1
          · exact (h.acc_check enc rfl inst A hn hA).mpr hboth.2
        · refine .inr (.inr ?_)
          simp only [PairingCancelsOn, hg, hA, hl, hr]
          exact ⟨hchk, hboth⟩
  · exact .inr (.inl h1)

/-- **Part 2, completeness, from `Agrees`.**

    In words: if Rust accepts public inputs and messages of the scheduled kinds, and the
    accumulator, then the typed program accepts them, or the evaluation challenge is in the
    domain (A2).

    Where the exclusion enters: only through `Agrees.main_complete`. -/
theorem part2Complete_of_agrees (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (K : List WireSlot) (T : Program (Fr p) G₁)
    (h : Agrees E H F params vk ni acc K T) :
    Part2Complete E H F params vk ni acc K (T.Tacc H E.g1 params) := by
  intro inst ms hn hk hok hacc
  obtain ⟨g, hg, hc⟩ := prepareMsgs_of_verifyMsgs_ok E H F params vk inst ms hok
  have hK := (dualMSM_check_iff g params).mp hc
  rcases h.main_complete inst ms g hn hk hg with hm | h2
  · left
    cases acc with
    | none => exact ⟨none, _, h.acc_none rfl inst hn, hm, hK⟩
    | some enc =>
        obtain ⟨A, hA, hAc⟩ := hacc
        have hAp := (h.acc_check enc rfl inst A hn hA).mp hAc
        exact ⟨_, _, (h.acc_some enc rfl inst _ hn).mpr ⟨A, hA, rfl⟩, hm,
          batchedPairingCheck_of_both params _ _ _ _ _ hK hAp⟩
  · exact .inr h2

end

end Midfall.Proofs.Algebra.Stages
