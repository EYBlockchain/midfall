import Midfall.Compiler.Opening.Meaning
import Midfall.Compiler.Opening.Projection
import Midfall.Compiler.NativeSchedule.Advice
import Midfall.Compiler.Weights.Correspondence

/-!
The lengths used by the opening certificate come from the actual proof
reader. This includes the scatter after all advice phases, the quotient
commitments and the commitment arrays that survive evaluation.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Weights (Algebra Trace)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times resultSlot selectorSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open Direct.Structured (Bindings)

open NativeSchedule (permCount evalCount Rows rows_of_parse_read)
open Midfall.LoweringV3 (parseTrace_shapes tmReadN_size lift_run_ok_iff StateT_run_let throw_run_ne)
open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)
open Midfall.LoweringV3.TranscriptRows (scatStep scatterIndexed_placed_length mapM_option_length)

variable {G : Type} {vk : VerifyingKey FrR G} {ac : Array G} {g1 : G1Codec G} {inst : Array FrR}
    {tr : Trace G} {a : Algebra G} {t t₁ t₂ : Transcript}
    {o : CertOut} {p : Program} {b : Bindings} {body : Source.Body}

theorem scatter_size {n : Nat} {xs : List (Nat × G)} {site : String}
    (h : scatterIndexed n xs site = .ok ac) : ac.size = n := by
  unfold scatterIndexed at h
  dsimp only at h
  split at h
  · rename_i ys he
    cases h
    rw [List.size_toArray,mapM_option_length _ _ _ he]
    exact scatterIndexed_placed_length n xs _ List.length_replicate
  contradiction

theorem single_advice {n : Nat} {xs : List (List (Nat × G))} {ys : Array (Array G)}
    (hn : xs.length = 1)
    (h : (xs.foldlM (m := TranscriptM) (init := #[]) fun acc row => do
      let z ← StateT.lift (scatterIndexed n row "proofs/src/plonk/verifier.rs:118")
      pure (acc.push z)).run t = .ok (ys,t₁)) :
    ∃ ac, ys = #[ac] ∧ ac.size = n := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hn
  rw [List.foldlM_cons] at h
  obtain ⟨_,_,hs,he⟩ := run_bind_ok h
  rw [List.foldlM_nil] at he
  cases he
  obtain ⟨z,_,hz,hf⟩ := run_bind_ok hs
  cases hf
  exact ⟨z,rfl,scatter_size (lift_run_ok_iff.mp hz).1⟩

set_option maxHeartbeats 1200000 in
theorem advice_dimensions [Group G]
    (h : (parseTrace g1 Features.solidity vk #[#[1]] #[#[inst]]).run t = .ok (tr,t₁)) :
    ∃ ac, tr.adviceCommitments = #[ac] ∧ ac.size = vk.cs.numAdviceColumns := by
  unfold parseTrace at h
  rw [StateT_run_let] at h
  simp only [Features.solidity, ite_true] at h
  split at h
  · obtain ⟨_, _, hbad, _⟩ := run_bind_ok h
    exact absurd hbad (throw_run_ne _ _ _)
  split at h
  · obtain ⟨_, _, hbad, _⟩ := run_bind_ok h
    exact absurd hbad (throw_run_ne _ _ _)
  split at h
  · obtain ⟨_, _, hbad, _⟩ := run_bind_ok h
    exact absurd hbad (throw_run_ne _ _ _)
  obtain ⟨_,_,_,h1⟩ := run_bind_ok h
  obtain ⟨_,_,_,h2⟩ := run_bind_ok h1
  obtain ⟨_,_,_,h3⟩ := run_bind_ok h2
  obtain ⟨pairs,_,hphase,h4⟩ := run_bind_ok h3
  obtain ⟨adv,_,hadv,h5⟩ := run_bind_ok h4
  obtain ⟨_,_,_,h6⟩ := run_bind_ok h5
  obtain ⟨_,_,_,h7⟩ := run_bind_ok h6
  obtain ⟨_,_,_,h8⟩ := run_bind_ok h7
  obtain ⟨_,_,_,h9⟩ := run_bind_ok h8
  obtain ⟨_,_,_,h10⟩ := run_bind_ok h9
  obtain ⟨_,_,_,h11⟩ := run_bind_ok h10
  obtain ⟨_,_,_,h12⟩ := run_bind_ok h11
  obtain ⟨_,_,_,h13⟩ := run_bind_ok h12
  obtain ⟨_,_,_,h14⟩ := run_bind_ok h13
  obtain ⟨_,_,_,h15⟩ := run_bind_ok h14
  cases h15
  have hp := NativeSchedule.phaseFold_single g1 vk vk.cs.phases (seed := ([[]], [])) rfl hphase
  exact single_advice hp hadv

set_option maxHeartbeats 1000000 in
theorem limb_dimensions
    (h : (Verifier.readAlgebra g1 Features.solidity vk tr.permutations tr.lookups
      tr.trashcans 1 1 #[#[inst]]).run t₁ = .ok (a,t₂)) :
    a.quotientLimbComs.size = readAlgebraQuotientCount Features.solidity vk := by
  unfold Verifier.readAlgebra at h
  obtain ⟨_,_,hc,h1⟩ := run_bind_ok h
  obtain ⟨_,_,_,h2⟩ := run_bind_ok h1
  obtain ⟨_,_,_,h3⟩ := run_bind_ok h2
  obtain ⟨_,_,_,h4⟩ := run_bind_ok h3
  obtain ⟨_,_,_,h5⟩ := run_bind_ok h4
  obtain ⟨_,_,_,h6⟩ := run_bind_ok h5
  obtain ⟨_,_,_,h7⟩ := run_bind_ok h6
  obtain ⟨_,_,_,h8⟩ := run_bind_ok h7
  obtain ⟨_,_,_,h9⟩ := run_bind_ok h8
  obtain ⟨_,_,_,h10⟩ := run_bind_ok h9
  cases h10
  exact tmReadN_size _ _ hc

structure Counts (vk : VerifyingKey FrR G) (tr : Trace G) (a : Algebra G) (inst : Array FrR)
    (e : Weights.Openings FrR) : Prop where
  adv : ∃ ac, tr.adviceCommitments = #[ac] ∧ ac.size = vk.cs.numAdviceColumns
  limbs : a.quotientLimbComs.size = readAlgebraQuotientCount Features.solidity vk
  products : (permutations a).length = permCount vk
  rows : ∃ hs, Rows vk (permCount vk) hs a
  read : Weights.RowsRead vk inst (permCount vk) a
  shape : Weights.shape (Weights.atTrace a) = Weights.shape e
  count : (Weights.evaluations vk a).length = evalCount vk

theorem Certificate.counts [Group G] (h : Certificate vk o b body p)
    (hn : inst.size < 2^31)
    (hparse : (parseTrace g1 Features.solidity vk #[#[1]] #[#[inst]]).run t = .ok (tr,t₁))
    (hread : (Verifier.readAlgebra g1 Features.solidity vk tr.permutations tr.lookups
      tr.trashcans 1 1 #[#[inst]]).run t₁ = .ok (a,t₂)) :
    Counts vk tr a inst (symbols vk o.out.plan b) := by
  obtain ⟨chunks,hchunks,hreadable,hl,hs⟩ := Weights.check_ok h.profile
  have hr := rows_of_parse_read _ _ _ _ hchunks hparse hread
  have hd := Weights.read_rows_of_trace hreadable hn hparse hread
  have he := (Weights.trace_shape hr hd).trans hs.symm
  refine ⟨advice_dimensions hparse,limb_dimensions hread,?_,⟨_,hr⟩,hd,?_,
    Weights.evaluations_length hl hd he⟩
  · obtain ⟨hp,hc,_⟩ := parseTrace_shapes _ _ _ _ _ hparse
    obtain ⟨pc,he⟩ := Array.size_eq_one_iff.mp hp
    rw [(retained hread).products_eq,he]
    simpa [permCount] using hc pc (by rw [he]; simp)
  · rw [symbols,Weights.shape_evaluate,he]

#assert_axioms Certificate.counts [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
