import Midfall.Compiler.FamilyShape

/-! Checked VM compiler through quotient arithmetic and folding. This stage
checks callback positions and arities. The callback and VM Yul code require
their own semantic proofs before the compiler can be released. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

open Midfall.Generator.Certified Midfall.LoweringV2

def validate {G : Type} (vk : VerifyingKey FrR G) (l : Plan) : Bool :=
  match l.quotient, compileGates vk.cs vk.cs.gates.toList with
  | some q, some rows =>
    pinned l.vk q && checkStream (frame l) rows q && schedule l rows q && arities vk l
  | _, _ => false

structure Certificate {G : Type} (vk : VerifyingKey FrR G) (l : Plan)
    (q : PlannedQuotient) (rows : Rows) (c a : Nat) : Prop extends GateCertificate vk l q rows c a where
  ordered : schedule l rows q = true
  sizes : arities vk l = true

theorem validate_iff {G : Type} (vk : VerifyingKey FrR G) (l : Plan) :
    validate vk l = true ↔ ∃ q rows c a, Certificate vk l q rows c a := by
  constructor
  · unfold validate
    split
    · rename_i q rows hq hr
      simp only [Bool.and_eq_true]
      rintro ⟨⟨⟨hp, hs⟩, ho⟩, hn⟩
      obtain ⟨c, a, hi⟩ := (pinned_iff _ _).mp hp
      exact ⟨q, rows, c, a, ⟨hq, hr, hi, hs⟩, ho, hn⟩
    · intro h; contradiction
  · rintro ⟨q, rows, c, a, h⟩
    simp only [validate, h.plan, h.generated, Bool.and_eq_true]
    exact ⟨⟨⟨(pinned_iff _ _).mpr ⟨c, a, h.image⟩, h.stream⟩, h.ordered⟩, h.sizes⟩

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ] [DecidableEq G₂]

def compile (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) : Option CertOut := do
  let o ← (compileVm fuel gi).toOption
  if validate gi.vk o.out.plan then some o else none

theorem compile_iff (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (o : CertOut) :
    compile fuel gi = some o ↔
    compileVm fuel gi = .ok o ∧ ∃ q rows c a, Certificate gi.vk o.out.plan q rows c a := by
  rw [← validate_iff]
  constructor
  · intro h
    obtain ⟨o', he, hv⟩ := Option.bind_eq_some_iff.mp h
    split at hv
    · rename_i hg
      cases hv
      refine ⟨?_, hg⟩
      cases hco : compileVm fuel gi <;> simp_all [Except.toOption]
    · contradiction
  · rintro ⟨hc, hv⟩
    simp [compile, hc, Except.toOption, hv]

theorem compile_ok {fuel : Nat} {gi : GenInput r G₁ G₂ Gₜ} {o : CertOut}
    (h : compile fuel gi = some o) :
    VmPost gi o ∧ ∃ q rows c a, Certificate gi.vk o.out.plan q rows c a := by
  obtain ⟨hco, hcert⟩ := (compile_iff _ _ _).mp h
  exact ⟨compileVm_ok hco, hcert⟩

#assert_axioms validate_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms compile_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms compile_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
