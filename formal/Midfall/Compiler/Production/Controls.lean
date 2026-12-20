import Midfall.Compiler.Production.Poseidon

/-! Closed negative tests on the exact Poseidon public setup. Both
mutations are well-encoded group inputs with the original key and basis
length. A forged affirmative record only reaches the conditional state. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Production

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
local instance poseidonControlsG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance poseidonControlsG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace PublicTest.Poseidon

private def onePoint : Ceremony.Point :=
  ⟨(g2foldFrame (g2foldExp 1)).1,Ceremony.readG2_point _⟩

/-- Valid point, valid group, wrong public setup. -/
def swapped : Ceremony.Input := {input with point := onePoint}

/-- Different full-size public test basis. Its sum is still the correct
generator, so it is the pairing test that catches this change. -/
def wrongBasis : Ceremony.Input := {input with basis := Compact.testBasis g1zGen 6}

private theorem different : Backend.F1.request.sG2 ≠ g2foldExp 1 := by decide +kernel

theorem changed : input.point.bytes ≠ swapped.point.bytes := by
  intro h
  exact different (g2foldToEip_injective (closed_setup.point.symm.trans h))

theorem changed_point_rejected :
    aligned (header input) (header swapped) = false ∧
    Backend.product swapped.frame = false ∧
    pairingOutput Backend.product swapped.frame = some (wordToBytesBE 0) :=
  ⟨scaled_mismatch (y := swapped) closed_setup.point rfl different,
   changed_point (t := g2foldExp 1) concrete closed_setup.point rfl closed_setup.valid.1 rfl changed⟩

theorem wrong_basis_rejected :
    aligned (header input) (header wrongBasis) = true ∧
    wrongBasis.basis.foldl (· * ·) 1 = g1zGen ∧
    Backend.product wrongBasis.frame = false ∧
    pairingOutput Backend.product wrongBasis.frame = some (wordToBytesBE 0) := by
  have hm := Compact.test_matches g1zGen 6 wrongBasis.key.domain.getOmega
  have hk : wrongBasis.key.domain.n = 64 := Backend.F1.domain_size.1
  have hf : Full wrongBasis := ⟨(Compact.test_length g1zGen 6).trans hk.symm,closed_setup.full.domain⟩
  have ht : srsTauCommitment wrongBasis.basis wrongBasis.key.domain.getOmega = g1zGen := hm.tau
  refine ⟨aligned_iff.mpr ⟨closed_setup.full,hf,le_rfl,rfl⟩,hm.base,
    changed_basis concrete closed_setup.point closed_setup.point closed_setup.valid.1 ?_⟩
  intro he
  have hx := (product_iff concrete closed_setup.point).mp closed_setup.valid.1
  have hy : multiple (g2foldExp 1) = g1zGen := congrArg Additive.toMul (pairing_base g1zGen)
  exact different (multiple_injective (hx.symm.trans (he.trans (ht.trans hy.symm))))

private theorem reject_changed_query {x : Ceremony.Input}
    (h : Backend.product x.frame = false) :
    pairCheck (Ceremony.encode x) deciderBytes (some input.frame) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨z,_,hz,_,_,_,he⟩ := pairCheck_iff.mp ok
  cases Ceremony.injective hz
  have hp := closed_setup.valid.1
  rw [Option.some.inj he] at hp
  exact Bool.false_ne_true (h.symm.trans hp)

theorem mismatched_keys :
    pairCheck (Ceremony.encode swapped) deciderBytes (some input.frame) = false ∧
    pairCheck (Ceremony.encode wrongBasis) deciderBytes (some input.frame) = false :=
  ⟨reject_changed_query changed_point_rejected.2.1,
    reject_changed_query wrong_basis_rejected.2.2.1⟩

theorem switched_frame :
    matchesReply .publicTest endpoint (some input.frame) (report swapped) = false ∧
    matchesReply .publicTest endpoint (some input.frame) (report wrongBasis) = false := by
  rw [report_eq,report_eq]
  refine ⟨substitution (changed_bytes changed),substitution ?_⟩
  intro h
  have hp := closed_setup.valid.1
  rw [h] at hp
  exact Bool.false_ne_true (wrong_basis_rejected.2.2.1.symm.trans hp)

theorem replies :
    matchesReply .publicTest endpoint (some input.frame) none = false ∧
    matchesReply .publicTest endpoint none (report input) = false ∧
    matchesReply .publicTest endpoint (some input.frame)
      (some ⟨.publicTest,endpoint,input.frame,none⟩) = false ∧
    matchesReply .publicTest endpoint (some input.frame)
      (some ⟨.publicTest,endpoint,input.frame,some Bytes.empty⟩) = false ∧
    matchesReply .publicTest endpoint (some input.frame)
      (some ⟨.publicTest,endpoint,input.frame,some (wordToBytesBE 0)⟩) = false ∧
    matchesReply .ceremony endpoint (some input.frame) (report input) = false ∧
    matchesReply .publicTest "other" (some input.frame) (report input) = false := by
  refine ⟨missing _ _ _,no_query,absent,malformed (by decide),negative,separate _ _ _,?_⟩
  rw [report_eq,record]
  exact changed_endpoint (by decide)

private theorem not_observed {x : Ceremony.Input} {s : G2fold}
    (hs : x.Represents s) (h : Backend.product x.frame = false) :
    assess .publicTest endpoint (some x.frame) (report x) = .conditional ∧
    (∀ p, Law p → ¬Observed p (report x)) := by
  refine ⟨conditional_iff.mpr (matches_iff.mpr
      ⟨_,rfl,x.frame_size,by decide,report_eq _⟩),?_⟩
  intro p law
  have bad : p x.frame = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    exact Bool.false_ne_true (h.symm.trans ((Ceremony.Input.oracle_iff hs law).mp he))
  rw [report_eq,record]
  exact forged bad

/-- A forged positive report can have matching syntax. No observation
of any implementation obeying the law can justify it on this input. -/
theorem fabricated :
    assess .publicTest endpoint (some swapped.frame) (report swapped) = .conditional ∧
    (∀ p, Law p → ¬Observed p (report swapped)) :=
  not_observed (s := g2foldExp 1) (x := swapped) rfl changed_point_rejected.2.1

end PublicTest.Poseidon

#assert_axioms PublicTest.Poseidon.changed [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Poseidon.changed_point_rejected [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Poseidon.wrong_basis_rejected [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Poseidon.mismatched_keys [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Poseidon.switched_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Poseidon.replies [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Poseidon.fabricated [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Production

