import Midfall.Compiler.Coverage.LookupSections

/-! The original calldata constructor succeeds and computes each section boundary. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.Generator.ProofCalldataLayout

namespace WirePlan

variable {p : ProtocolPlan} {i n : Nat} {c : CommitmentRead}
  {xs ys : List CommitmentRead}
variable (s : Streams)

def offsets (proofCptr numEvals numPointSets : Nat) : ProofCalldataLayout :=
  let advice := ProofSection.new proofCptr s.adv g1Bytes
  let advicePhases := [advice]
  let lookupMultiplicities := ProofSection.new advice.end s.chunks.length g1Bytes
  let permutationProducts := ProofSection.new lookupMultiplicities.end s.sets g1Bytes
  let lookups := rows s.indexed permutationProducts.end
  let cursor4 := permutationProducts.end + (look s.chunks).length * g1Bytes
  let trash := ProofSection.new cursor4 s.trash g1Bytes
  let quotientCommCptr := trash.end
  let quotientLimbs := ProofSection.new quotientCommCptr s.quotient g1Bytes
  let evalCptr := quotientLimbs.end
  let (evals,cursor7) := wordSection evalCptr numEvals
  let wCptr := cursor7
  let fCom := ProofSection.new cursor7 1 g1Bytes
  let cursor8 := fCom.end
  let qEvalCptr := cursor8
  let (qEvals, cursor9) := ProofCalldataLayout.wordSection cursor8 numPointSets
  let pi := ProofSection.new cursor9 1 g1Bytes
  let cursor10 := pi.end
  let proofEnd := cursor10
  { proofCptr := proofCptr
    advicePhases := advicePhases
    lookupMultiplicities := lookupMultiplicities
    permutationProducts := permutationProducts
    lookups := lookups
    trash := trash
    quotientLimbs := quotientLimbs
    evals := evals
    fCom := fCom
    qEvals := qEvals
    pi := pi
    quotientCommCptr := quotientCommCptr
    evalCptr := evalCptr
    wCptr := wCptr
    qEvalCptr := qEvalCptr
    proofEnd := proofEnd
    proofLen := proofEnd - proofCptr }

def startLookups (ptr : Nat) :=
  ptr + s.adv * g1Bytes + s.chunks.length * g1Bytes + s.sets * g1Bytes

set_option maxHeartbeats 650000 in
theorem exact_offsets (pc e k : Nat) :
    ProofCalldataLayout.fromProtocol s.plan pc e k = .ok (offsets s pc e k) := by
  have h1 : s.plan.proof.commitments.drop 0 =
      List.replicate s.adv .advice ++ (List.replicate s.chunks.length .lookupMultiplicity ++
      (List.replicate s.sets .permutationProduct ++ (look s.chunks ++
      (List.replicate s.trash .trash ++ (List.replicate s.quotient .quotient ++ []))))) := by
    simp only [Streams.plan,Streams.commitments,List.length_range,List.drop_zero,
      List.append_assoc,List.append_nil,look]
  have h2 := advance_repeat h1
  have h3 := advance_repeat h2
  have h4 := advance_repeat h3
  have h5 := advance h4
  have h6 := advance_repeat h5
  have hl := scheduled s (startLookups s pc) h4
  have he : 0 + s.adv + s.chunks.length + s.sets + (look s.chunks).length + s.trash +
      s.quotient = s.plan.proof.commitments.length := by
    rw [show s.plan.proof.commitments = s.commitments from rfl,s.length_commitments,look,
      Streams.lookupCommitments,Nat.zero_add]
  have adv : s.plan.numUserAdvices = [s.adv] := rfl
  have l : s.plan.numLookups = s.chunks.length := rfl
  have z : s.plan.numPermutationZs = s.sets := rfl
  have t : s.plan.numTrashcans = s.trash := rfl
  have q : s.plan.numQuotients = s.quotient := rfl
  have idx : ((List.range s.plan.lookupChunks.length).zip s.plan.lookupChunks) = s.indexed := rfl
  unfold step startLookups at hl
  simp only [bind,Except.bind] at hl
  simp only [fromProtocol,adv,l,z,t,q,idx,List.foldlM_cons,List.foldlM_nil,
    take_ok h1,take_ok h2,take_ok h3,take_ok h5,take_ok h6,hl,he,bind,Except.bind,pure,
    Except.pure,show ∀ a : Nat, (a != a) = false from fun a => by simp,
    Bool.false_eq_true,ite_false]
  rfl

theorem total_g1 (pc e k : Nat) :
    (offsets s pc e k).totalG1Count = s.commitments.length + 2 := by
  simp only [offsets,totalG1Count,ProofCalldataLayout.commitmentG1Count,nonQuotientG1Count,List.map_cons,List.map_nil,
    ← List.sum_eq_foldl,List.sum_singleton,row_count,s.indexed_len,s.indexed_snd,
    s.length_commitments,ProofSection.new]

end WirePlan


#assert_axioms WirePlan.exact_offsets [propext, Classical.choice, Quot.sound] native []
#assert_axioms WirePlan.total_g1 [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
