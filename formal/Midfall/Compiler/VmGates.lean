import Midfall.Compiler.Image

/-! Bind actual VM plan, final VK image and the ported verifier gate vector
to the same successful generation. Native callbacks still have their own
execution obligations. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

open Midfall.Generator.Certified Midfall.LoweringV2

abbrev Plan := LoweringPlan Unit Unit
def frame (l : Plan) : Frame := ⟨l.meta_, l.data⟩

def validateGates {G : Type} (vk : VerifyingKey FrR G) (l : Plan) : Bool :=
  match l.quotient, compileGates vk.cs vk.cs.gates.toList with
  | some q, some rows => pinned l.vk q && checkStream (frame l) rows q
  | _, _ => false

structure GateCertificate {G : Type} (vk : VerifyingKey FrR G) (l : Plan)
    (q : PlannedQuotient) (rows : Rows) (c a : Nat) : Prop where
  plan : l.quotient = some q
  generated : compileGates vk.cs vk.cs.gates.toList = some rows
  image : PayloadAt l.vk q c a
  stream : checkStream (frame l) rows q = true

theorem validateGates_iff {G : Type} (vk : VerifyingKey FrR G) (l : Plan) :
    validateGates vk l = true ↔ ∃ q rows c a, GateCertificate vk l q rows c a := by
  constructor
  · unfold validateGates
    split
    · rename_i q rows hq hr
      intro h
      obtain ⟨hp, hs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨c, a, hi⟩ := (pinned_iff _ _).mp hp
      exact ⟨q, rows, c, a, hq, hr, hi, hs⟩
    · intro h; contradiction
  · rintro ⟨q, rows, c, a, h⟩
    simp only [validateGates, h.plan, h.generated]
    exact Bool.and_eq_true_iff.mpr ⟨(pinned_iff _ _).mpr ⟨c, a, h.image⟩, h.stream⟩

/-- Every interpreted site in this key implements its component of the very
gate vector that can be substituted into the native verifier. -/
theorem GateCertificate.correct {G : Type} {vk : VerifyingKey FrR G} {l : Plan}
    {q : PlannedQuotient} {rows : Rows} {c a : Nat}
    (h : GateCertificate vk l q rows c a) (m : Memory) (args : Arguments r) :
    let read := readSlot (alloc (frame l)) m
    let gates := evalRows read rows
    native vk args (values vk.cs read) =
      withGates vk args (values vk.cs read) (.ok gates.toArray) ∧
    ∀ (pre : List Packet) (p : Packet) (post : List Packet) (i : QuotientIdentity),
      packets q = pre ++ p :: post → p.item = .identity i →
        ∃ b e, rows[i.meta_.globalIndex]? = some (b, e) ∧ targetOk q.plan i b = true ∧
          let mem := memOfρ (raw m) (footprint (frame l) e)
          let bs := slice l.vk.runtimeBytes (1 + 32*a + prefixSize q pre) p.body.length
          gates[i.meta_.globalIndex]? = some (b, e.eval read) ∧
          evalQuotientIdentity bs q.build.consts mem = .ok ((e.eval read).val, mem) := by
  refine ⟨native_gates_correct vk args _ h.generated, ?_⟩
  intro pre p post i ord hi
  obtain ⟨b, e, he, ht, hall⟩ := interpreted h.image h.stream ord hi
  exact ⟨b, e, he, ht, (hall m).2, (hall m).1⟩

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ] [DecidableEq G₂]

def compileGatesVm (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) : Option CertOut := do
  let o ← (compileVm fuel gi).toOption
  if validateGates gi.vk o.out.plan then some o else none

theorem compileGatesVm_ok {fuel : Nat} {gi : GenInput r G₁ G₂ Gₜ} {o : CertOut}
    (h : compileGatesVm fuel gi = some o) :
    VmPost gi o ∧ ∃ q rows c a, GateCertificate gi.vk o.out.plan q rows c a := by
  obtain ⟨o', he, hv⟩ := Option.bind_eq_some_iff.mp h
  split at hv
  · rename_i hg
    cases hv
    refine ⟨compileVm_ok (fuel := fuel) ?_, (validateGates_iff _ _).mp hg⟩
    cases hco : compileVm fuel gi <;> simp_all [Except.toOption]
  · contradiction

#assert_axioms validateGates_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms GateCertificate.correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms compileGatesVm_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
