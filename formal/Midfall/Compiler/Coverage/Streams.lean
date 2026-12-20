import Midfall.Compiler.Coverage.BTree

/-! Protocol schedules exposed separately so each validation branch has a small proof. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator

/-- Parameters of the read schedules after native phase lowering. -/
structure Streams where
  adv : Nat
  fixed : Nat
  simple : Nat
  quotient : Nat
  adviceQ : List QueryKey
  fixedQ : List QueryKey
  instanceQ : List QueryKey
  selectors : List Nat
  columns : List Column
  stride : Nat
  sets : Nat
  chunks : List Nat
  trash : Nat
  rotation : Int
  gates : Nat

namespace Streams

variable (s : Streams)

def commitments : List CommitmentRead :=
  List.replicate (List.range s.adv).length CommitmentRead.advice
    ++ List.replicate s.chunks.length CommitmentRead.lookupMultiplicity
    ++ List.replicate s.sets CommitmentRead.permutationProduct
    ++ (s.chunks.map fun c => List.replicate c CommitmentRead.lookupHelper
            ++ [CommitmentRead.lookupAccumulator]).flatten
    ++ List.replicate s.trash CommitmentRead.trash
    ++ List.replicate s.quotient CommitmentRead.quotient

def committed := s.instanceQ.filter fun q => q.column < 1

def ordinary := s.fixedQ.filter fun q => !(q.column ∈ s.selectors)

def indexed := (List.range s.chunks.length).zip s.chunks

def zReads (i : Nat) : List EvalRead :=
  [.permutationZ i .cur,.permutationZ i .next] ++
    (if i + 1 != s.sets then [.permutationZ i .last] else [])

def lReads (p : Nat × Nat) : List EvalRead :=
  [EvalRead.lookupMultiplicity p.1] ++ (List.range p.2).map (.lookupHelper p.1 ·) ++
    [.lookupAccumulator p.1 0,.lookupAccumulator p.1 1]

def evals : List EvalRead :=
  s.committed.map EvalRead.committedInstance ++ s.adviceQ.map EvalRead.advice ++
    s.ordinary.map EvalRead.fixed ++ s.columns.map EvalRead.permutationCommon ++
    ((List.range s.sets).map s.zReads).flatten ++
    (s.indexed.map lReads).flatten ++ (List.range s.trash).map EvalRead.trash

def zSources (i : Nat) : List PcsQuerySource :=
  [.permutationZ i .cur,.permutationZ i .next] ++
    (if i + 1 != s.sets then [.permutationZ i .last] else [])

def lSources (p : Nat × Nat) : List PcsQuerySource :=
  [PcsQuerySource.lookupMultiplicity p.1] ++ (List.range p.2).map (.lookupHelper p.1 ·) ++
    [.lookupAccumulator p.1 0,.lookupAccumulator p.1 1]

def pcs : List PcsQuerySource :=
  s.adviceQ.map PcsQuerySource.advice ++ s.committed.map PcsQuerySource.committedInstance ++
    ((List.range s.sets).map s.zSources).flatten ++ (s.indexed.map lSources).flatten ++
    (List.range s.trash).map PcsQuerySource.trash ++ s.ordinary.map PcsQuerySource.fixed ++
    s.columns.map PcsQuerySource.permutationCommon ++ [PcsQuerySource.linearization]

def identities : QuotientIdentityPlan :=
  { gates := s.gates
    permutation := if s.sets == 0 then 0 else 2 + (s.sets - 1) + s.sets
    lookup := (s.chunks.map fun c => c + 2).foldl (fun a b => a + b) 0
    trash := s.trash }

def common := s.pcs.foldl (fun acc q =>
  btreeSetInsert CommonPoly.cmp (CommonPoly.rotation (q.rotation s.rotation)) acc)
    (usedLagrange (s.sets != 0) (s.chunks.length != 0) (s.trash != 0))

def plan : ProtocolPlan :=
  { numFixeds := s.fixed
    permutationColumns := s.columns
    permutationChunkLen := s.stride
    lookupChunks := s.chunks
    numLookups := s.chunks.length
    numTrashcans := s.trash
    numPermutationZs := s.sets
    numQuotients := s.quotient
    adviceQueries := s.adviceQ
    instanceQueries := s.instanceQ
    numSimpleSelectors := s.simple
    simpleSelectorCols := s.selectors
    numCommittedInstances := 1
    numUserAdvices := [s.adv]
    numUserChallenges := [0]
    adviceIndices := List.range s.adv
    challengeIndices := List.range 0
    rotationLast := s.rotation
    proof := { commitments := s.commitments, evals := s.evals }
    pcsQueries := s.pcs
    quotientTraceIds := (List.range s.identities.total).map (fun i => traceQuotientIdentityBase + i)
    pcsQueryTraceIds := (List.range s.pcs.length).map (fun i => tracePcsQueryBase + i)
    commonPolys := s.common
    quotient := s.identities }

structure Fits : Prop where
  selectors : s.simple = s.selectors.length
  committed : s.committed = [QueryKey.new 0 0]
  covered : ∀ i ∈ List.range s.adv, i ∈ s.adviceQ.map QueryKey.column
  traces : s.pcs.length ≤ 2000

end Streams



end Midfall.CheckedGenerator.Coverage
