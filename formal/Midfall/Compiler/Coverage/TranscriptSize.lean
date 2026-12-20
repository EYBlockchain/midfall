import Midfall.Compiler.Coverage.Offsets

/-! Exact proof and transcript extents as functions of the point-set count. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.Generator.ProofCalldataLayout

namespace WirePlan

variable {p : ProtocolPlan} {i n : Nat} {c : CommitmentRead}
  {xs ys : List CommitmentRead}

variable (s : Streams)

def preliminary (n : Nat) := 1216 + 32*n + 128*s.adv

def evaluations (k : Nat) := 128*s.quotient + 32*(s.evals.length+k) + 1024

def complete (k : Nat) := 2080 + 128*(s.commitments.length+2) + 32*(s.evals.length+k)

def words (n k : Nat) :=
  divCeil (max (max (preliminary s n) (evaluations s k)) (complete s k)) 32

def buffer (n k : Nat) : TranscriptBufferLayout :=
  ⟨preliminary s n,evaluations s k,complete s k,words s n k⟩

theorem buffer_eq (n k pc : Nat) :
    TranscriptBufferLayout.fromProofLayout (offsets s pc s.evals.length k) n [0] =
      buffer s n k := by
  have h0 : (offsets s pc s.evals.length k).advicePhases =
      [ProofSection.new pc s.adv g1Bytes] := rfl
  have h1 : (offsets s pc s.evals.length k).quotientLimbs.byteLen = s.quotient * 128 := rfl
  have h2 : (offsets s pc s.evals.length k).evals.byteLen = s.evals.length * 32 := rfl
  have h3 : (offsets s pc s.evals.length k).qEvals.byteLen = k * 32 := rfl
  have p0 : 32 + 128 + 32 + n*32 + s.adv*128 + 32*32 = preliminary s n := by
    unfold preliminary; omega
  have p1 : s.quotient*128 + s.evals.length*32 + k*32 + 32*32 = evaluations s k := by
    unfold evaluations; omega
  have p2 : 32 + (s.commitments.length+2)*128 + (s.evals.length*32 + k*32 + 32*32) +
      32*32 = complete s k := by unfold complete; omega
  simp only [TranscriptBufferLayout.fromProofLayout,h0,h1,h2,h3,total_g1,transcriptWordAbsorbBytes,
    transcriptG1AbsorbBytes,transcriptPostSqueezeCushionWords,show g1Bytes = 128 by rfl,
    show wordBytes = 32 by rfl,List.length_cons,List.length_nil,
    show List.range 1 = [0] by rfl,List.zip_cons_cons,List.zip_nil_left,List.foldl_cons,
    List.foldl_nil,ProofSection.new,Nat.zero_add,Bool.false_eq_true,ite_false,p0,p1,p2]
  rfl

theorem proof_end (pc e k : Nat) :
    (offsets s pc e k).proofEnd = pc + 128*(s.commitments.length+2) + 32*(e+k) := by
  simp only [offsets,ProofSection.new,ProofSection.end,wordSection,show g1Bytes = 128 by rfl,
    show wordBytes = 32 by rfl,look,Streams.lookupCommitments,s.length_commitments]
  omega

def top (n k : Nat) :=
  max (max (max (max (max (4096 + words s n k * 32) 5120) 4672) 5472) 4128)
    (4096 + (2 + s.simple) * 32)

theorem transcript {m : ConstraintSystemMeta}
    (hp : m.protocol = s.plan) (he : m.numEvals = s.evals.length)
    (n : Nat) : transcriptBufferLayoutForMeta m n = .ok (buffer s n m.numPointSets) := by
  rw [transcriptBufferLayoutForMeta,hp,he,exact_offsets]
  change Except.ok (TranscriptBufferLayout.fromProofLayout _ n [0]) = _
  rw [buffer_eq]

theorem static_size {m : ConstraintSystemMeta}
    (hp : m.protocol = s.plan) (he : m.numEvals = s.evals.length) (hs : m.numSimpleSelectors = s.simple)
    (n : Nat) : staticWorkingMemorySizeForMeta m n = .ok (top s n m.numPointSets) := by
  rw [staticWorkingMemorySizeForMeta,transcript s hp he,hs]
  rfl

theorem word_bound (n k : Nat) (ha : s.adv ≤ 64) (he : s.evals.length ≤ 2000)
    (hc : s.commitments.length ≤ 1000) (hq : s.quotient ≤ 8) (hk : k ≤ 2000) :
    words s n k ≤ n + 8400 := by
  unfold words divCeil preliminary evaluations complete
  omega

theorem top_bound (n k : Nat) (ha : s.adv ≤ 64) (he : s.evals.length ≤ 2000)
    (hc : s.commitments.length ≤ 1000) (hq : s.quotient ≤ 8) (hk : k ≤ 2000)
    (hs : s.simple ≤ 128) : top s n k ≤ 32*n + 274000 := by
  have h := word_bound s n k ha he hc hq hk
  unfold top
  omega

end WirePlan


#assert_axioms WirePlan.buffer_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms WirePlan.proof_end [propext, Classical.choice, Quot.sound] native []
#assert_axioms WirePlan.transcript [propext, Classical.choice, Quot.sound] native []
#assert_axioms WirePlan.static_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms WirePlan.word_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms WirePlan.top_bound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
