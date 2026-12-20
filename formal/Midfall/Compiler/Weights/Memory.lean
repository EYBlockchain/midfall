import Midfall.Compiler.DirectFamilies.Guard

/-! Shared scalar memory model at the transcript and Lagrange boundaries.
The spill order is the physical proof read order, including committed
instance evaluations first. Public instance and simple fixed selectors
are absent from this stream and are restored separately. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Direct (heap)
open Direct.Structured (Inputs Bindings)

variable {G : Type} {A : Type}

abbrev Algebra (G : Type) := Verifier.AlgebraRead FrR G
abbrev Trace (G : Type) := VerifierTrace FrR G

/-- Full query/evaluation vectors of one proof. -/
structure Openings (A : Type) where
  inst : List A
  advice : List A
  fixed : List A
  sigma : List A
  sets : List (Permutation.SetEvaluated A)
  lookups : List (Logup.Evals A)
  trash : List (Trash.Eval A)

def atTrace (alg : Algebra G) : Openings FrR where
  inst := (alg.instanceEvals.getD 0 #[]).toList
  advice := (alg.adviceEvals.getD 0 #[]).toList
  fixed := alg.fixedEvals.toList
  sigma := alg.permutationsCommon.permutationEvals.toList
  sets := ((alg.permutationsEvaluated.map (·.sets)).getD 0 #[]).toList
  lookups := (alg.lookupsEvaluated.getD 0 #[]).toList.map (·.evaluated)
  trash := (alg.trashcansEvaluated.getD 0 #[]).toList.map (·.evaluated)

def atImage (cs : ConstraintSystem FrR) (I : Inputs) : Openings Term where
  inst := (I.queries cs).inst.toList
  advice := (I.queries cs).advice.toList
  fixed := (I.queries cs).fixed.toList
  sigma := I.common.permutationEvals.toList
  sets := I.pe.toList
  lookups := I.le.toList
  trash := I.te.toList

abbrev Query := Column × Rotation

def restrict (keep : Query → Bool) (qs : List Query) (xs : List A) : List A :=
  (qs.zip xs).filterMap fun e => if keep e.1 then some e.2 else none

def committed (q : Query) : Bool := decide (q.1.index < 1)
def ordinary (cs : ConstraintSystem FrR) (q : Query) : Bool := !cs.hasSimpleSelectorCol q.1.index

def setWords (z : Permutation.SetEvaluated A) :=
  z.permutationProductEval :: z.permutationProductNextEval :: z.permutationProductLastEval.toList

def lookupWords (e : Logup.Evals A) :=
  e.multiplicitiesEval :: (e.helperEvals.toList ++ [e.accumulatorEval, e.accumulatorNextEval])

def stream (cs : ConstraintSystem FrR) (a : Openings A) : List A :=
  restrict committed cs.instanceQueries.toList a.inst ++ a.advice ++
    restrict (ordinary cs) cs.fixedQueries.toList a.fixed ++ a.sigma ++
    a.sets.flatMap setWords ++ a.lookups.flatMap lookupWords ++ a.trash.map (·.trashEval)

def evaluations (vk : VerifyingKey FrR G) (alg : Algebra G) : List FrR :=
  stream vk.cs (atTrace alg)

def stored (s : EvmState) (base : Nat) (xs : List FrR) : Prop :=
  ∀ i x, xs[i]? = some x → heap s (base + 32*i) = frWord x

structure TranscriptMemory (vk : VerifyingKey FrR G) (l : Vm.Plan) (tr : Trace G)
    (alg : Algebra G) (s : EvmState) : Prop where
  x : heap s (pn l.memory.xMptr) = frWord alg.x
  beta : heap s (pn l.memory.betaMptr) = frWord tr.beta
  gamma : heap s (pn l.memory.gammaMptr) = frWord tr.gamma
  theta : heap s (pn l.memory.thetaMptr) = frWord tr.theta
  trash : heap s (pn l.memory.trashChallengeMptr) = frWord tr.trashChallenge
  y : heap s (pn l.memory.yMptr) = frWord tr.y
  evals : stored s (pn l.memory.reversedEvalsMptr) (evaluations vk alg)

/-- Domain rotations for a single public column queried at the current row. -/
def publicWeights (vk : VerifyingKey FrR G) (x xn : FrR) (n : Nat) : Array FrR :=
  vk.domain.lIRange x xn ((List.range n).map Int.ofNat)

def publicValue (vk : VerifyingKey FrR G) (x xn : FrR) (inst : Array FrR) : FrR :=
  (inst.toList.zip (publicWeights vk x xn inst.size).toList).foldl
    (fun a e => a + e.1 * e.2) 0

structure AlgebraMemory (vk : VerifyingKey FrR G) (l : Vm.Plan) (tr : Trace G)
    (alg : Algebra G) (inst : Array FrR) (s : EvmState) : Prop
    extends TranscriptMemory vk l tr alg s where
  xn : heap s (pn l.memory.xNMptr) = frWord alg.xn
  inverse : heap s (pn l.memory.xNMinus1InvMptr) = frWord (alg.xn - 1)⁻¹
  publicEval : heap s (pn l.memory.instanceEvalMptr) = frWord (publicValue vk alg.x alg.xn inst)
  lagrange : ∃ t, lagrangeTriple vk alg.x alg.xn = .ok t ∧
    heap s (pn l.memory.lLastMptr) = frWord t.lLast ∧
    heap s (pn l.memory.lBlindMptr) = frWord t.lBlind ∧
    heap s (pn l.memory.l0Mptr) = frWord t.l0

/-- Canonical field view of actual EVM words. The proof below each
    boundary establishes canonicality at every address that is read. -/
def memory (s : EvmState) : Memory := fun _ p => ((heap s p).toNat : FrR)

theorem memory_read {p : Nat} {x : FrR} {s : EvmState} (h : heap s p = frWord x) :
    memory s 0 p = x := by
  rw [memory, h, frWord_toNat (p := r) (by decide), ZMod.natCast_zmod_val]

#assert_axioms memory_read [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

