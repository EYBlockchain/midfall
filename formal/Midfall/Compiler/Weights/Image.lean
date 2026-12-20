import Midfall.Compiler.Weights.Order
import Midfall.Compiler.NativeSchedule.ReadRows

/-! Static check tying the compiler's absolute loads to the native reader.
The two quotient implementations share this check. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV3 (chunkedOf)
open YulSemantics.EVM
open Direct (heap)
open Direct.Structured

variable {G : Type}

def evaluate (m : Memory) (a : Openings Term) : Openings FrR where
  inst := a.inst.map (Term.eval m)
  advice := a.advice.map (Term.eval m)
  fixed := a.fixed.map (Term.eval m)
  sigma := a.sigma.map (Term.eval m)
  sets := a.sets.map (evalSet m)
  lookups := a.lookups.map (evalLookup m)
  trash := a.trash.map (evalTrash m)

@[simp] private theorem opt_map (m : Memory) (v : Option Term) :
    (v.map (Term.eval m)).toList = v.toList.map (Term.eval m) := by cases v <;> rfl

@[simp] theorem shape_evaluate (m : Memory) (a : Openings Term) :
    shape (evaluate m a) = shape a := by
  simp [shape, evaluate, Function.comp_def, evalSet, setWords, evalLookup, lookupWords]

@[simp] theorem public_evaluate (m : Memory) (cs : ConstraintSystem FrR) (a : Openings Term) :
    publicEntries cs (evaluate m a) = (publicEntries cs a).map (Term.eval m) := by
  rw [publicEntries, publicEntries]
  exact restrict_map _ _ _ _

@[simp] theorem selectors_evaluate (m : Memory) (cs : ConstraintSystem FrR) (a : Openings Term) :
    selectors cs (evaluate m a) = (selectors cs a).map (Term.eval m) := by
  rw [selectors, selectors]
  exact restrict_map _ _ _ _

@[simp] theorem stream_evaluate (m : Memory) (cs : ConstraintSystem FrR) (a : Openings Term) :
    stream cs (evaluate m a) = (stream cs a).map (Term.eval m) := by
  simp [stream, evaluate, restrict_map, List.flatMap_map, List.map_flatMap, Function.comp_def,
    setWords, evalSet, lookupWords, evalLookup, evalTrash]

def setWidth (k i : Nat) : Nat := if i < k - 1 then 3 else 2

def profile (vk : VerifyingKey FrR G) (chunks : List (LogupChunkedArgument FrR)) : Shape :=
  let k := NativeSchedule.permCount vk
  ⟨vk.cs.instanceQueries.size, vk.cs.adviceQueries.size, vk.cs.fixedQueries.size,
   vk.permutation.commitments.size, (List.range k).map (setWidth k),
   chunks.map fun c => c.numChunks + 3, vk.cs.trashcans.size⟩

def PublicCount (cs : ConstraintSystem FrR) :=
  (cs.instanceQueries.toList.filter (fun q => !committed q)).length
def SelectorCount (cs : ConstraintSystem FrR) :=
  (cs.fixedQueries.toList.filter (fun q => !ordinary cs q)).length

def Readable (cs : ConstraintSystem FrR) : Prop :=
  cs.numChallenges = 0 ∧
  (∀ q ∈ cs.instanceQueries.toList, q.1.index < 2 ∧ q.2.int = 0) ∧
  (cs.fixedQueries.toList.filter (ordinary cs)).length = cs.numFixedColumns - cs.numSimpleSelectors

instance (cs : ConstraintSystem FrR) : Decidable (Readable cs) := by unfold Readable; infer_instance

def scalarPointers (l : Vm.Plan) : List Nat :=
  let p := l.memory
  [pn p.xMptr, pn p.xNMptr, pn p.betaMptr, pn p.gammaMptr, pn p.thetaMptr,
   pn p.trashChallengeMptr, pn p.lLastMptr, pn p.lBlindMptr, pn p.l0Mptr]

def scalars (i : Inputs) : List Term :=
  [i.x, i.xn, i.beta, i.gamma, i.theta, i.trash, i.tri.lLast, i.tri.lBlind, i.tri.l0]

def blockPointers (p n : Nat) : List Nat := (List.range n).map fun i => p + 32 * i

def spills (vk : VerifyingKey FrR G) (l : Vm.Plan) : List Nat :=
  blockPointers (pn l.memory.reversedEvalsMptr) (NativeSchedule.evalCount vk)

def sourcePointers (vk : VerifyingKey FrR G) (l : Vm.Plan) : List Nat :=
  (pn l.memory.instanceEvalMptr) :: (scalarPointers l ++ spills vk l)

def Locations (vk : VerifyingKey FrR G) (l : Vm.Plan) (B : Bindings) : Prop :=
  let a := atImage vk.cs B.input
  scalars B.input = (scalarPointers l).map load ∧
  stream vk.cs a = (spills vk l).map load ∧
  selectors vk.cs a = List.replicate (SelectorCount vk.cs) (.lit 1) ∧
  publicEntries vk.cs a = List.replicate (PublicCount vk.cs) (load (pn l.memory.instanceEvalMptr)) ∧
  ∀ p ∈ B.addresses, p ∈ sourcePointers vk l

instance (vk : VerifyingKey FrR G) (l : Vm.Plan) (B : Bindings) : Decidable (Locations vk l B) := by
  unfold Locations
  dsimp only
  infer_instance

def check (vk : VerifyingKey FrR G) (l : Vm.Plan) (B : Bindings) : Bool :=
  match chunkedOf vk.csDegree vk.cs.lookups.toList with
  | none => false
  | some chunks => decide (Readable vk.cs ∧ Locations vk l B ∧
      shape (atImage vk.cs B.input) = profile vk chunks)

theorem check_ok {vk : VerifyingKey FrR G} {l : Vm.Plan} {B : Bindings}
    (h : check vk l B = true) :
    ∃ chunks, chunkedOf vk.csDegree vk.cs.lookups.toList = some chunks ∧
      Readable vk.cs ∧ Locations vk l B ∧ shape (atImage vk.cs B.input) = profile vk chunks := by
  unfold check at h
  split at h
  · contradiction
  · exact ⟨_, by assumption, of_decide_eq_true h⟩

theorem block_read {xs : List FrR} {p n : Nat} {s : EvmState}
    (hs : stored s p xs) (h : n = xs.length) :
    ((blockPointers p n).map load).map (Term.eval (memory s)) = xs := by
  subst n
  apply List.ext_getElem
  · simp [blockPointers]
  · intro i _ hi
    simpa [blockPointers] using memory_read (hs i xs[i] (List.getElem?_eq_getElem hi))

#assert_axioms stream_evaluate [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms block_read [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

