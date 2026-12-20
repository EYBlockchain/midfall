import Midfall.Compiler.Transcript.Wire
import Midfall.Compiler.Weights.Link

/-! The static data used to specialize the transcript program is obtained
from the verifying key. Even lookup groups of equal size stay ordered. -/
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


variable {G : Type} {codec : G1Codec G} {xs ys : List (Event G)}

open NativeSchedule (permCount evalCount)
variable {x : SnapXcript r G₁} {t₁ t₂ t₃ : Transcript}


def chunks (vk : VerifyingKey FrR G) :=
  (chunkedOf vk.csDegree vk.cs.lookups.toList).getD []

def lookupSizes (vk : VerifyingKey FrR G) := (chunks vk).map LogupChunkedArgument.numChunks

def products (tr : VerifierTrace FrR G) :=
  ((tr.permutations.map (·.permutationProductCommitments)).getD 0 #[]).toList

def lookups (tr : VerifierTrace FrR G) := (tr.lookups.getD 0 #[]).toList
def trash (tr : VerifierTrace FrR G) := (tr.trashcans.getD 0 #[]).toList.map (·.trashCommitment)

structure Dimensions (vk : VerifyingKey FrR G) (n : Nat) (x : SnapXcript r G) : Prop where
  adv : (advice x.trace).length = vk.cs.numAdviceColumns
  mult : (lookups x.trace).length = vk.cs.lookups.size
  perm : (products x.trace).length = permCount vk
  groups : (lookups x.trace).map (fun c => c.helperPolys.size) = lookupSizes vk
  trashcans : (trash x.trace).length = vk.cs.trashcans.size
  limbs : x.alg.quotientLimbComs.size = readAlgebraQuotientCount Features.solidity vk
  eval : (Weights.evaluations vk x.alg).length = evalCount vk
  sets : x.r.qEvalsOnX3.length = n

set_option maxHeartbeats 700000 in
theorem Reads.limbs (h : Reads R inst ms x t₁ t₂ t₃) :
    x.alg.quotientLimbComs.size = readAlgebraQuotientCount Features.solidity R.vk := by
  have he := h.algebra
  generalize x.alg = a at he ⊢
  unfold Halo2.Verifier.readAlgebra at he
  obtain ⟨_,_,hl,h1⟩ := run_bind_ok he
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
  exact TranscriptRows.tmReadN_size _ _ hl

theorem Reads.dimensions {l : Vm.Plan} {B : Direct.Structured.Bindings}
    (hr : Reads R inst ms x t₁ t₂ t₃)
    (hf : R.vk.WellFormed Features.solidity) (hnc : R.vk.cs.numInstanceColumns = 2)
    (hcheck : Weights.check R.vk l B = true) (hi : inst.size < 2^31) :
    Dimensions R.vk R.nSets x := by
  obtain ⟨cs,hcs,hc,hl,hs⟩ := Weights.check_ok hcheck
  obtain ⟨_,ha,_,hq⟩ := hr.flow hf hnc hc
  have rows := NativeSchedule.rows_of_parse_read R.E.g1 R.vk 1 inst hcs hr.parse hr.algebra
  have read := Weights.read_rows_of_trace hc hi hr.parse hr.algebra
  have he := Weights.evaluations_length hl read ((Weights.trace_shape rows read).trans hs.symm)
  obtain ⟨hp, hpc, hlo, hlc, ht, htc⟩ := parseTrace_shapes _ _ _ _ _ hr.parse
  obtain ⟨pc, hps⟩ := Array.size_eq_one_iff.mp hp
  obtain ⟨ls, hls⟩ := Array.size_eq_one_iff.mp hlo
  obtain ⟨ts, hts⟩ := Array.size_eq_one_iff.mp ht
  obtain ⟨cs',hcs',hgroups⟩ := hlc ls (by rw [hls]; simp)
  have hlen := congrArg List.length hgroups
  rw [List.length_map, List.length_map, chunkedOf_length _ _ hcs', Array.length_toList] at hlen
  refine ⟨ha, ?_, ?_, ?_, ?_, hr.limbs, he, hq⟩
  · rw [lookups, hls]
    exact hlen
  · rw [products,hps]
    simpa [permCount] using hpc pc (by rw [hps]; simp)
  · rw [lookups, hls, lookupSizes, chunks, hcs', Option.getD_some]
    exact hgroups
  · rw [trash, hts, List.length_map, Array.length_toList]
    exact htc ts (by rw [hts]; simp)

theorem Dimensions.helpers {vk : VerifyingKey FrR G} {n : Nat} {x : SnapXcript r G}
    (h : Dimensions vk n x) :
    ((lookups x.trace).flatMap helperGroup).length =
      lookupCommitReadCount vk.csDegree vk.cs.lookups.toList := by
  have hs := congrArg (fun l => (l.map (· + 1)).sum) h.groups
  simpa [List.length_flatMap, helperGroup, lookupCommitReadCount, lookupSizes, chunks,
    List.map_map, Function.comp_def] using hs

#assert_axioms Reads.dimensions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Dimensions.helpers [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
