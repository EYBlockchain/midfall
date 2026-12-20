import Midfall.Compiler.Descriptor

/-!
An arithmetic quotient backend using the existing VM instruction set.
Gates use one stack program per polynomial, followed by the original target
and sparse selector exponent. The native protocol families and the
execution-manifest check are shared with the hybrid planner. Supporting
bounds, decoding, and execution proofs live in Compiler/Coverage/Vm.
-/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Arithmetic

open Midfall Midfall.Halo2 Midfall.Generator
open Midfall.Generator.PlanNew Midfall.Generator.QuotientEvaluator
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientBlocks

/-- Only a local planner copy receives the missing labels. The native key
and the proof transcript still refer to the unmodified input. -/
def labelGate {F : Type} (g : Gate F) : Gate F :=
  let missing := List.range' g.constraintNames.size (g.polys.size - g.constraintNames.size)
  { g with constraintNames := g.constraintNames ++
      (missing.map (fun i => "constraint_" ++ toString i)).toArray }

def labels {F : Type} (cs : ConstraintSystem F) : ConstraintSystem F :=
  {cs with gates := cs.gates.map labelGate}

/-- The query array starts at a fixed word relative to theta. The rest of
the layout still carries its real, absolute locations. -/
def symbolic (m : VerifierMemoryLayout) : VerifierMemoryLayout :=
  let start := ThetaWindowLayout.compatibility.reversedEvalsWord * Generator.wordBytes
  {m with reversedEvalsMptr := ptrMemory (.identifier "THETA_MPTR" start)}

def data (m : ConstraintSystemMeta) (vk : Halo2VerifyingKey) (l : VerifierMemoryLayout) :
    Except Fault Data := Data.new m vk (symbolic l)

/-- No gate callback or inlining optimization. Every PLONK row is covered
by its own arithmetic packet and the stream uses the normal family ABI. -/
def arrange (m : ConstraintSystemMeta) (p : QuotientIdentityParts)
    (sf : SelectorFoldPlan) : QuotientProgramPlan :=
  let permutation := if m.numPermutationZs > 0 then [QuotientProgramItem.nativePermutation]
    else p.permutation.map QuotientProgramItem.identity
  let lookup := if m.numLookups > 0 then [QuotientProgramItem.nativeLookup]
    else p.lookup.map QuotientProgramItem.identity
  let trash := if m.numTrashcans > 0 then [] else p.trash.map QuotientProgramItem.identity
  { inlineIdentities := []
    items := p.gates.map QuotientProgramItem.identity ++ permutation ++ lookup ++ trash
    nativeIdentities := []
    nativePermutationIdentities := if m.numPermutationZs > 0 then p.permutation else []
    nativeLookupIdentities := if m.numLookups > 0 then p.lookup else []
    structuredTailIdentities := if m.numTrashcans > 0 then p.trash else []
    sortedSimple := p.sortedSimple
    hasNativePermutation := m.numPermutationZs > 0
    hasNativeLookup := m.numLookups > 0
    selectorFold := sf }

def plan {F : Type} [BEq F] (f : FieldCtx F) (cs : ConstraintSystem F)
    (m : ConstraintSystemMeta) (d : Data) : Except Fault QuotientProgramPlan := do
  let p ← Descriptor.parts f (labels cs) m d
  let sf ← liftQVM (selectorFoldPlan p.allIdentities p.sortedSimple.length)
  let q := arrange m p sf
  match validateExecutionManifest q p.allIdentities with
  | .error _ => panicF (siteQ 524 "quotient execution plan must preserve the identity stream")
  | .ok () => pure q

/-- A single instruction with its untruncated operands. -/
inductive Op where
  | lit (slot : Nat)
  | load (p : QuotientMem)
  | add | mul | neg
  | main
  | selector (slot gap : Nat)
  | native (index : Nat)
  | permutation | lookup

def Op.code : Op → Nat
  | .lit _ => qOpPushConst
  | .load (.literal _) => qOpPushMemLiteral
  | .load (.token _) => qOpPushMemToken
  | .load (.tokenOffset _ _) => qOpPushMemTokenOffset
  | .add => qOpAdd
  | .mul => qOpMul
  | .neg => qOpNeg
  | .main => qOpFoldMain
  | .selector _ _ => qOpFoldSelector
  | .native _ => qOpNativeIdentity
  | .permutation => qOpNativePermutation
  | .lookup => qOpNativeLookup

def Op.token : Op → Option Nat
  | .load (.token t) | .load (.tokenOffset t _) => some t
  | _ => none

def two (v : Nat) : List Nat := [v / 256,v % 256]

def four (v : Nat) : List Nat := two (v / 65536) ++ two (v % 65536)

def Op.payload : Op → List Nat
  | .lit i | .native i => two i
  | .load (.literal p) => four p
  | .load (.token t) => [t]
  | .load (.tokenOffset t p) => t :: four p
  | .selector i g => i :: two g
  | _ => []

def Op.bytes (op : Op) : List Nat := op.code :: op.payload

/-- Reference-order values, without a hash-table allocation heuristic. -/
def values : QuotientExpr → List Word256
  | .const x => [x]
  | .mem _ => []
  | .neg e => values e
  | .add a b | .mul a b => values a ++ values b

def stack : QuotientExpr → Nat
  | .const _ | .mem _ => 1
  | .neg e => stack e
  | .add a b | .mul a b => max (stack a) (1 + stack b)

def emit (base : Nat) : QuotientExpr → List Op
  | .const _ => [.lit base]
  | .mem p => [.load p]
  | .neg e => emit base e ++ [.neg]
  | .add a b => emit base a ++ emit (base + (values a).length) b ++ [.add]
  | .mul a b => emit base a ++ emit (base + (values a).length) b ++ [.mul]

def fold (sf : SelectorFoldPlan) (i : QuotientIdentity) : Op :=
  match i.target with
  | .main => .main
  | .selector k => .selector k ((sf.gapFor i).getD 0)

def packet (sf : SelectorFoldPlan) (base : Nat) : QuotientProgramItem → List Op
  | .identity i => emit base i.expr ++ [fold sf i]
  | .nativeIdentity k => [.native k]
  | .nativePermutation => [.permutation]
  | .nativeLookup => [.lookup]

def constants : QuotientProgramItem → List Word256
  | .identity i => values i.expr
  | _ => []

def peak : QuotientProgramItem → Nat
  | .identity i => stack i.expr
  | _ => 0

def program (sf : SelectorFoldPlan) (base : Nat) : List QuotientProgramItem → List Op
  | [] => []
  | p :: ps => packet sf base p ++ program sf (base + (constants p).length) ps

def build (q : QuotientProgramPlan) : QuotientProgramBuild :=
  let ops := program q.selectorFold 0 q.items
  let used := ops.map Op.code
  let tokens := ops.filterMap Op.token
  { bytes := qvmBytesOfNats (ops.flatMap Op.bytes)
    consts := q.items.flatMap constants
    maxStack := q.items.foldl (fun n p => max n (peak p)) 0
    usedOps := qvmBytesOfNats (used.foldl QuotientBuilder.pushUniqueU8 [])
    usedMemTokens := qvmBytesOfNats (tokens.foldl QuotientBuilder.pushUniqueU8 []) }

def compile {F : Type} [BEq F] (f : FieldCtx F) (cs : ConstraintSystem F)
    (m : ConstraintSystemMeta) (d : Data) :
    Except Fault (QuotientProgramPlan × QuotientProgramBuild) := do
  let q ← plan f cs m d
  return (q,build q)

end Midfall.CheckedGenerator.Arithmetic
