import Midfall.Compiler.Transcript.Advice

/-! The transcript boot block in native verifier order. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
  {b : Bundle} {cd : Bytes} {ms : List (Msg FrR G₁)} {iw : Array Word256} {inst : Array FrR}

variable {E : VerifierEnv r G₁ G₂ Gₜ} {vk : VerifyingKey FrR G₁}
  {t u v : Transcript} {tr : VerifierTrace FrR G₁}


def feed (xs : List FrR) : TranscriptM PUnit :=
  forIn xs PUnit.unit fun x _ => do
    tmCommon hashableFr x
    pure (.yield PUnit.unit)

theorem feed_ok (xs : List FrR) (t : Transcript) :
    (feed xs).run t =
      .ok (PUnit.unit, { t with state := absorb hashableFr t.state xs }) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [feed, List.forIn_cons]
    exact ih (t.common hashableFr x)

private theorem array_one {A : Type} (x : A) : #[x].toList = [x] := rfl

def absorbIdentity (g1 : G1Codec G₁) : TranscriptM PUnit :=
  forIn (committedShape (G₁ := G₁)).toList PUnit.unit fun row _ => do
    forIn row PUnit.unit fun com _ => do
      tmCommon (hashableG1 g1) com
      pure (.yield PUnit.unit)
    pure (.yield PUnit.unit)

omit [Module (ZMod r) (Additive G₁)] in
theorem absorb_identity (g1 : G1Codec G₁) (t : Transcript) :
    (absorbIdentity g1).run t = .ok (PUnit.unit, t.common (hashableG1 g1) 1) := by
  simp only [absorbIdentity, committedShape, ← Array.forIn_toList, List.forIn_cons,
    array_one, List.forIn_nil]
  rfl

def absorbPublic (inst : Array FrR) : TranscriptM PUnit :=
  forIn (instanceShape inst).toList PUnit.unit fun row _ => do
    forIn row PUnit.unit fun col _ => do
      tmCommon (hashableFr (p := r)) (Nat.cast col.size)
      forIn col PUnit.unit fun x _ => do
        tmCommon (hashableFr (p := r)) x
        pure (.yield PUnit.unit)
      pure (.yield PUnit.unit)
    pure (.yield PUnit.unit)

theorem absorb_public (inst : Array FrR) (t : Transcript) :
    (absorbPublic inst).run t = .ok (PUnit.unit, { t with
      state := absorb hashableFr t.state ((inst.size : FrR)::inst.toList) }) := by
  simp only [absorbPublic, instanceShape, ← Array.forIn_toList, List.forIn_cons,
    array_one, List.forIn_nil]
  have hp := feed_ok inst.toList (t.common (hashableFr (p := r)) (Nat.cast inst.size))
  unfold feed at hp
  simp only [StateT.run, tmCommon, StateT.bind, StateT.get, StateT.set, StateT.pure, bind,
    Except.bind, pure, Except.pure] at hp ⊢
  rw [hp]
  rfl

def boot (g1 : G1Codec G₁) (vk : VerifyingKey FrR G₁) (inst : Array FrR) (t : Transcript) :=
  let a := t.common hashableFr vk.transcriptRepr
  let b := a.common (hashableG1 g1) 1
  { b with state := absorb hashableFr b.state ((inst.size : FrR)::inst.toList) }

omit [Module (ZMod r) (Additive G₁)] in
theorem boot_eq {u₁ u₂ u₃ : Transcript} {g1 : G1Codec G₁} {a b c : PUnit}
    (h₀ : vk.hashInto.run t = .ok (a, u₁))
    (h₁ : (absorbIdentity g1).run u₁ = .ok (b, u₂))
    (h₂ : (absorbPublic inst).run u₂ = .ok (c, u₃)) : u₃ = boot g1 vk inst t := by
  cases h₀
  rw [absorb_identity] at h₁
  cases h₁
  rw [absorb_public] at h₂
  cases h₂
  rfl

#assert_axioms boot_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
