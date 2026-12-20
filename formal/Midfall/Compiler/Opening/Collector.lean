import Midfall.Compiler.Opening.Layout

/-!
The source side of the checker calls the actual `collectQueries` on a
key with the same domain and constraint system, allocating a point token
for each commitment and a scalar token for each spilled evaluation.
Renaming changes only payloads, the evaluation challenge and the final
linearization query. The allocation keys remain the native ones.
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

def sourceLabel : Ref Nat → CommitmentLabel
  | .onePiece (.advice _ i) _ => .advice i
  | .onePiece (.instance_ _ i) _ => .instance_ i
  | .onePiece (.fixed i) _ => .fixed i
  | .onePiece (.sigma i) _ => .permutation i
  | .onePiece _ _ => .noLabel
  | .linear _ _ _ => .custom "linearization_poly"

structure Collector (G : Type) where
  vk : VerifyingKey FrR G
  x : FrR
  committed : Array G
  advice : Array G
  inst : Array FrR
  adv : Array FrR
  perm : Permutation.Evaluated FrR G
  lookup : Array (Logup.Evaluated FrR G)
  trash : Array (Trash.Evaluated FrR G)
  fixed : Array FrR
  sigma : Permutation.CommonEvaluated FrR
  lin : Query G

variable {G H A B : Type}

def Collector.queries (c : Collector G) : Except Fault (Array (Query G)) :=
  Verifier.collectQueries 1 c.vk c.x #[c.committed] #[c.advice] #[c.inst] #[c.adv]
    #[c.perm] #[c.lookup] #[c.trash] c.fixed c.sigma c.lin

def mapSet (f : A → B) (e : Permutation.SetEvaluated A) : Permutation.SetEvaluated B :=
  ⟨f e.permutationProductEval,f e.permutationProductNextEval,e.permutationProductLastEval.map f⟩

def mapEvals (f : A → B) (e : Logup.Evals A) : Logup.Evals B :=
  ⟨f e.multiplicitiesEval,e.helperEvals.map f,f e.accumulatorEval,f e.accumulatorNextEval⟩

def mapComms (f : G → H) (e : Logup.Committed G) : Logup.Committed H :=
  ⟨f e.multiplicities,e.helperPolys.map f,f e.accumulator⟩

def mapLookup (f : G → H) (g : A → B) (e : Logup.Evaluated A G) : Logup.Evaluated B H :=
  ⟨mapComms f e.committed,mapEvals g e.evaluated⟩

def mapTrash (f : G → H) (g : A → B) (e : Trash.Evaluated A G) : Trash.Evaluated B H :=
  ⟨⟨f e.committed.trashCommitment⟩,⟨g e.evaluated.trashEval⟩⟩

def mapPerm (f : G → H) (g : A → B) (e : Permutation.Evaluated A G) :
    Permutation.Evaluated B H :=
  ⟨⟨e.coms.permutationProductCommitments.map f⟩,e.sets.map (mapSet g)⟩

def mapVK (f : G → H) (vk : VerifyingKey FrR G) : VerifyingKey FrR H :=
  ⟨vk.domain,vk.fixedCommitments.map f,⟨vk.permutation.commitments.map f⟩,
    vk.cs,vk.csDegree,vk.transcriptRepr⟩

def Rename.collector (u : Rename G) (c : Collector Nat) : Collector G where
  vk := mapVK u.point c.vk
  x := u.scale c.x
  committed := c.committed.map u.point
  advice := c.advice.map u.point
  inst := c.inst.map u.eval
  adv := c.adv.map u.eval
  perm := mapPerm u.point u.eval c.perm
  lookup := c.lookup.map (mapLookup u.point u.eval)
  trash := c.trash.map (mapTrash u.point u.eval)
  fixed := c.fixed.map u.eval
  sigma := ⟨c.sigma.permutationEvals.map u.eval⟩
  lin := u.query c.lin

def imageVK (vk : VerifyingKey FrR G) (l : Vm.Plan) : VerifyingKey FrR Nat :=
  ⟨vk.domain,(slots (fixedBase l) vk.fixedCommitments.size).toArray,
    ⟨(slots (sigmaBase l vk.fixedCommitments.size) vk.permutation.commitments.size).toArray⟩,
    vk.cs,vk.csDegree,vk.transcriptRepr⟩

def lookupImages (pm ph pz : Nat) : List (Logup.Evals FrR) → List (Logup.Evaluated FrR Nat)
  | [] => []
  | e :: es =>
    let k := e.helperEvals.size
    ⟨⟨pm,(slots ph k).toArray,pz⟩,e⟩ :: lookupImages (pm+128) (ph+128*k) (pz+128) es

def lookups (l : Vm.Plan) :=
  lookupImages (pn l.memory.lookupMCommsMptrBase)
    (pn l.memory.lookupHelperCommsMptrBase) (pn l.memory.lookupZCommsMptrBase)

def trashImages (l : Vm.Plan) (xs : List (Trash.Eval FrR)) :
    List (Trash.Evaluated FrR Nat) :=
  xs.zipIdx.map fun z => ⟨⟨pn l.memory.trashcanCommsMptrBase + 128*z.2⟩,z.1⟩

def linearImage (l : Vm.Plan) : Query Nat :=
  ⟨1,.custom "linearization_poly",.linear #[] #[] #[],(resultSlot l : FrR)⟩

def image (vk : VerifyingKey FrR G) (l : Vm.Plan) (e : Weights.Openings FrR) :
    Collector Nat where
  vk := imageVK vk l
  x := 1
  committed := #[0]
  advice := (adviceSlots l).toArray
  inst := e.inst.toArray
  adv := e.advice.toArray
  perm := ⟨⟨(slots (pn l.memory.permZCommsMptrBase) e.sets.length).toArray⟩,e.sets.toArray⟩
  lookup := (lookups l e.lookups).toArray
  trash := (trashImages l e.trash).toArray
  fixed := e.fixed.toArray
  sigma := ⟨e.sigma.toArray⟩
  lin := linearImage l

end Midfall.CheckedGenerator.Opening
