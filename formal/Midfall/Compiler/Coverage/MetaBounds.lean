import Midfall.Compiler.Coverage.Validation
import Midfall.Compiler.Coverage.LowerStreams

/-! Metadata range and schedule checks derived from native input bounds. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances

variable {vk : Key} {n i : Nat}

variable {b : Nat} {cs : Array Nat}


def metadataOf (protocol : ProtocolPlan) : ConstraintSystemMeta :=
  { protocol := protocol
    numFixeds := protocol.numFixeds
    permutationColumns := protocol.permutationColumns
    permutationChunkLen := protocol.permutationChunkLen
    numLookups := protocol.numLookups
    lookupChunks := protocol.lookupChunks
    numTrashcans := protocol.numTrashcans
    numPermutationZs := protocol.numPermutationZs
    numQuotients := protocol.numQuotients
    adviceQueries := protocol.adviceQueries.map QueryKey.tuple
    instanceQueries := protocol.instanceQueries.map QueryKey.tuple
    numSimpleSelectors := protocol.numSimpleSelectors
    simpleSelectorCols := protocol.simpleSelectorCols
    numCommittedInstances := protocol.numCommittedInstances
    numEvals := protocol.numMainEvals
    numDummyEvals := 0
    numPointSets := 0
    numUserAdvices := protocol.numUserAdvices
    numUserChallenges := protocol.numUserChallenges
    adviceIndices := protocol.adviceIndices
    challengeIndices := protocol.challengeIndices
    rotationLast := protocol.rotationLast }

abbrev Streams.metadata (s : Streams) := metadataOf s.plan

theorem Streams.checks (s : Streams) (h : s.Fits) :
    s.metadata.validateAgainstProtocol = .ok () := by
  have hv : s.metadata.protocol.validate = .ok () := s.validated h
  have hg : s.metadata.protocol.numCommitments =
      (s.metadata.numUserAdvices.foldl (fun a b => a + b) 0) + s.metadata.numLookups +
      s.metadata.numPermutationZs + s.metadata.lookupChunks.foldl (fun a b => a + b) 0 +
      s.metadata.numLookups + s.metadata.numTrashcans + s.metadata.numQuotients := by
    simp only [metadata,metadataOf,ProtocolPlan.numCommitments,plan,length_commitments,
      List.foldl_cons,List.foldl_nil,Nat.zero_add,List.sum_eq_foldl,Nat.add_assoc]
  have he : s.metadata.protocol.numMainEvals = s.metadata.numMainEvals := rfl
  unfold ConstraintSystemMeta.validateAgainstProtocol
  simp only [hv,hg,he,bne_iff_ne,ne_eq,not_true_eq_false,ite_false,bind,Except.bind,
    pure,Except.pure]

theorem Circuit.counts (h : Circuit vk n) (hd : Dimensions vk.cs vk.csDegree n b)
    (hl : cs.size = vk.cs.lookups.size) (hw : ∀ c ∈ cs.toList, c ≤ 33) :
    MetaCountsBound (schedule vk b cs).metadata := by
  have hs := h.selectors.trans hd.fixed
  have hz := h.sets (cs := cs) (b := b)
  have hq := hd.degree
  have ht := hd.trash
  have hh := hd.lookups
  have ha := hd.advice
  have he := (h.fits (b := b) hl hw).traces
  have hp := (schedule vk b cs).length_pcs
  have hb := hd.blind.2
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change cs.toList.length < _; rw [Array.length_toList]; omega
  · exact lt_of_le_of_lt hz (by decide)
  · exact lt_of_le_of_lt ht (by decide)
  · change vk.csDegree - 1 < _; omega
  · exact lt_of_le_of_lt hs (by decide)
  · change (schedule vk b cs).evals.length < _; omega
  · exact (show 0 < 2^32 by decide)
  · exact (show 1 < 2^32 by decide)
  · intro i hi
    change i ∈ [vk.cs.numAdviceColumns] at hi
    rw [List.mem_singleton] at hi
    omega
  · change cs.toList.length < _; rw [Array.length_toList]; omega
  · exact fun i hi => lt_of_le_of_lt (hw i hi) (by decide)
  · exact lt_of_le_of_lt he (by decide)
  · change Int.natAbs (-((b : Int) + 1)) < _
    omega

theorem counts_bool {m : ConstraintSystemMeta} (hc : MetaCountsBound m) :
    metaCountsBoundB m = true := by
  simp only [metaCountsBoundB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc.lookups,hc.permutationZs⟩,hc.trashcans⟩,hc.quotients⟩,
    hc.simpleSelectors⟩,hc.evals⟩,hc.challengeIndices⟩,hc.userAdvicesLen⟩,hc.userAdvicesEach⟩,
    hc.lookupChunksLen⟩,hc.lookupChunksEach⟩,hc.pcsQueries⟩,hc.rotationLast⟩


#assert_axioms Streams.checks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Circuit.counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms counts_bool [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
