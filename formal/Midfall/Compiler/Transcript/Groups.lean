import Midfall.Compiler.Transcript.Pass

/-! Extract the exact sequence of commitments from the two lookup passes,
permutation products and trash arguments, including empty groups. -/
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


abbrev Multiplicity (G : Type) := Logup.CommittedMultiplicities G × LogupChunkedArgument FrR

def helperGroup {G : Type} (item : Logup.Committed G) :=
  item.helperPolys.toList ++ [item.accumulator]

private theorem singles {A B : Type} (f : A → B) (xs : List A) :
    xs.map f = xs.flatMap (fun x => [f x]) := by
  induction xs <;> simp [*]

theorem products_pass {out : Array (Permutation.Committed G₁)}
    (hd : 3 ≤ vk.csDegree) (he : (parseTracePermutations E vk 1).run t = .ok (out,u)) :
    Pass (hashableG1 E.g1) t
      ((out.map (·.permutationProductCommitments)).getD 0 #[]).toList u := by
  simp only [parseTracePermutations, List.range_one, List.foldlM_cons, List.foldlM_nil,
    bind_pure] at he
  obtain ⟨pc, _, hpc, hr⟩ := run_bind_ok he
  cases hr
  simp only [Permutation.readProductCommitments, show vk.csDegree - 2 > 0 by omega,
    ↓reduceIte] at hpc
  obtain ⟨ps, _, hp, hr⟩ := run_bind_ok hpc
  cases hr
  simpa using (Pass.many hp)

theorem trash_pass {out : Array (Array (Trash.Committed G₁))}
    (he : (parseTraceTrashcans E vk 1).run t = .ok (out,u)) :
    Pass (hashableG1 E.g1) t ((out.getD 0 #[]).toList.map (·.trashCommitment)) u := by
  simp only [parseTraceTrashcans, List.range_one, List.foldlM_cons, List.foldlM_nil,
    bind_pure] at he
  obtain ⟨cs, _, hcs, hr⟩ := run_bind_ok he
  cases hr
  change Pass _ _ (cs.toList.map (·.trashCommitment)) _
  have h₀ : cs.toList.map (·.trashCommitment) = cs.toList.flatMap (fun c => [c.trashCommitment]) :=
    singles _ _
  rw [h₀]
  apply Pass.foldEmpty _ hcs
  intro arg _ acc out a b h
  obtain ⟨q, _, hq, hp⟩ := run_bind_ok h
  cases hp
  rw [Trash.readCommitted] at hq
  obtain ⟨_, _, hq, h⟩ := run_bind_ok hq
  cases h
  exact ⟨_, rfl, .single hq⟩

theorem multiplicities_pass {out : Array (Array (Multiplicity G₁))}
    (he : (parseTraceLookupMultiplicities E vk 1).run t = .ok (out,u)) :
    ∃ row, out = #[row] ∧ Pass (hashableG1 E.g1) t (row.toList.map (·.1.multiplicities)) u := by
  simp only [parseTraceLookupMultiplicities, List.range_one, List.foldlM_cons, List.foldlM_nil,
    bind_pure] at he
  obtain ⟨cs, _, hcs, hr⟩ := run_bind_ok he
  cases hr
  refine ⟨cs,rfl,?_⟩
  have h₀ : cs.toList.map (·.1.multiplicities) =
      cs.toList.flatMap (fun c => [c.1.multiplicities]) := singles _ _
  rw [h₀]
  apply Pass.foldEmpty _ hcs
  intro arg _ acc out a b h
  obtain ⟨chunked, _, h₁, hm⟩ := run_bind_ok h
  obtain ⟨_, rfl⟩ := lift_run_ok_iff.mp h₁
  obtain ⟨q, _, hq, hp⟩ := run_bind_ok hm
  cases hp
  rw [Logup.readMultiplicities] at hq
  obtain ⟨_, _, hq, h⟩ := run_bind_ok hq
  cases h
  exact ⟨_, rfl, .single hq⟩

theorem lookup_pass {row : Array (Multiplicity G₁)} {out : Array (Array (Logup.Committed G₁))}
    (he : (parseTraceLookupCommitments E #[row]).run t = .ok (out,u)) :
    Pass (hashableG1 E.g1) t ((out.getD 0 #[]).toList.flatMap helperGroup) u ∧
      (out.getD 0 #[]).toList.map (·.multiplicities) = row.toList.map (·.1.multiplicities) := by
  simp only [parseTraceLookupCommitments, List.foldlM_cons,
    List.foldlM_nil, bind_pure] at he
  obtain ⟨cs, _, hcs, hr⟩ := run_bind_ok he
  cases hr
  change Pass _ t (cs.toList.flatMap helperGroup) u ∧ cs.toList.map _ = _
  constructor
  · apply Pass.foldEmpty _ hcs
    intro p _ acc out a b h
    obtain ⟨q, _, hq, hp⟩ := run_bind_ok h
    cases hp
    rw [Logup.CommittedMultiplicities.readCommitment] at hq
    obtain ⟨_, _, hr, h⟩ := run_bind_ok hq
    obtain ⟨_, _, ha, h⟩ := run_bind_ok h
    cases h
    exact ⟨_, rfl, (Pass.many hr).append (.single ha)⟩
  · exact foldlM_push_map row.toList
      (fun p => p.1.readCommitment p.2.numChunks (hashableG1 E.g1))
      (·.1.multiplicities) (·.multiplicities) (by
        intro p s x y he
        rw [Logup.CommittedMultiplicities.readCommitment] at he
        obtain ⟨_, _, _, he⟩ := run_bind_ok he
        obtain ⟨_, _, _, he⟩ := run_bind_ok he
        cases he
        rfl) #[] cs t u hcs

#assert_axioms products_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms trash_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms multiplicities_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms lookup_pass [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
