import Midfall.Compiler.Budget
import Midfall.Compiler.Opening.Collector
import Midfall.Compiler.Opening.Rotation
import Midfall.Compiler.Opening.Engine

/-!
The executable PCS certificate. Compute the native allocation and
weighted evaluation rows once at compile time. The validator replays
the parsed code, checks the ordered inversion guards and both MSM
outputs, and checks preservation of the two VK pairing slices.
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

open NativeSchedule (entry scale count)
variable {G : Type}

def nSets (l : Vm.Plan) := l.proofLayout.qEvals.itemCount

def pointInputs (vk : VerifyingKey FrR G) (l : Vm.Plan) (e : Weights.Openings FrR) : List Nat :=
  [header l .g1Base,pn l.memory.fComMptr,pn l.memory.piMptr] ++
  slots (fixedBase l) vk.fixedCommitments.size ++
  slots (sigmaBase l vk.fixedCommitments.size) vk.permutation.commitments.size ++
  adviceSlots l ++
  slots (pn l.memory.permZCommsMptrBase) e.sets.length ++
  slots (pn l.memory.lookupMCommsMptrBase) e.lookups.length ++
  slots (pn l.memory.lookupHelperCommsMptrBase) (e.lookups.map (·.helperEvals.size)).sum ++
  slots (pn l.memory.lookupZCommsMptrBase) e.lookups.length ++
  slots (pn l.memory.trashcanCommsMptrBase) e.trash.length ++
  slots (pn l.memory.quotientLimbCommsMptrBase) (readAlgebraQuotientCount Features.solidity vk)

def initial (vk : VerifyingKey FrR G) (o : CertOut) (e : Weights.Openings FrR) : Heap :=
  let l := o.out.plan
  [(header l .g2Base,.keep 256),(header l .negSG2Base,.keep 256),
    (pn l.memory.qEvalCptrMptr,.word (.lit (Direct.word l.proofLayout.qEvalCptr)))] ++
    (scalarInputs vk o).map (fun p => (p,.word (.field (wordAt p)))) ++
    (pointInputs vk l e).map (fun p => (p,.point (unitPoint p)))

def Addresses (vk : VerifyingKey FrR G) (o : CertOut) (e : Weights.Openings FrR) : Prop :=
  let l := o.out.plan
  (∀ p ∈ scalarInputs vk o, 2 < p ∧ p < r) ∧
  (∀ p ∈ pointInputs vk l e, 0 < p) ∧
  l.meta_.adviceIndices.length = vk.cs.numAdviceColumns ∧
  (∀ k ∈ l.sortedSimple, k < vk.fixedCommitments.size) ∧
  Weights.stream vk.cs e = (Weights.spills vk l).map Nat.cast ∧
  Weights.selectors vk.cs e = List.replicate (Weights.SelectorCount vk.cs) 1 ∧
  Weights.publicEntries vk.cs e = List.replicate (Weights.PublicCount vk.cs) 2

instance (vk : VerifyingKey FrR G) (o : CertOut) (e : Weights.Openings FrR) :
    Decidable (Addresses vk o e) := by
  unfold Addresses
  dsimp only
  infer_instance

def rejectedAtZero (qs : Array (Query Nat)) : Bool :=
  let es := qs.toList.map entry
  decide (es.Pairwise (fun a _ => a.1.isSome = true)) &&
    decide (count (es.map (scale 0)) = none)

def linPoint (vk : VerifyingKey FrR G) (o : CertOut) : Point :=
  linear o (readAlgebraQuotientCount Features.solidity vk)

structure Program where
  qs : Array (Query Nat)
  cm : Array (Data Nat)
  ps : Sets
  joint : Joint

def generate (vk : VerifyingKey FrR G) (o : CertOut) (e : Weights.Openings FrR) :
    Option Program := do
  let qs ← (image vk o.out.plan e).queries.toOption
  let (cm,ps) ← (constructIntermediateSets slotEq qs).toOption
  let bs := buckets cm ps.size
  let z ← build (linPoint vk o) (weights 2 (most bs)) bs ps
  return ⟨qs,cm,ps,z⟩

def Program.width (p : Program) := most (buckets p.cm p.ps.size)

def x1At (l : Vm.Plan) := wordAt (pn l.memory.x1Mptr)
def x2At (l : Vm.Plan) := wordAt (pn l.memory.x2Mptr)
def x3At (l : Vm.Plan) := wordAt (pn l.memory.x3Mptr)
def x4At (l : Vm.Plan) := wordAt (pn l.memory.x4Mptr)

def Program.rows (p : Program) (vk : VerifyingKey FrR G) (l : Vm.Plan) :=
  p.joint.rows (rotation vk l)

def Program.ctx (p : Program) (vk : VerifyingKey FrR G) (l : Vm.Plan) : Context where
  calldata := (List.range (nSets l)).map fun i => (l.proofLayout.qEvalCptr+32*i,qAt i)
  masks := masks (x1At l) 2 (p.width+1) ++ masks (x4At l) 3 (nSets l+1)
  inverses := (p.rows vk l).map fun row => (row.guard (x3At l),row.inverse)
  scratch := scratch l

def Program.f (p : Program) (vk : VerifyingKey FrR G) (l : Vm.Plan) :=
  fValue (p.rows vk l) (x2At l) (x3At l)

def Program.rhs (p : Program) (vk : VerifyingKey FrR G) (l : Vm.Plan) :=
  rhsPoint p.joint.commitments (pn l.memory.fComMptr) (header l .g1Base)
    (pn l.memory.piMptr) (x3At l) (vTerm (nSets l) (p.f vk l))

/-- The sequential fuel follows the size of the closed code, including unrolled
    rows. The remaining depth accommodates the generated power and batching loops,
    each bounded by the number of commitments in its own block. -/
def testFuel (body : Source.Body) : Nat := 4096 + Coverage.Syntax.Budget.count 64 body

def Program.test (p : Program) (vk : VerifyingKey FrR G) (o : CertOut)
    (e : Weights.Openings FrR) (body : Source.Body) : Option (Heap × List Term) :=
  run (p.ctx vk o.out.plan) (testFuel body) (initial vk o e) body

/-- Linearization coefficients and the products of x1/x4 powers can
differ in association. Compare products by polynomial normalization.
The much larger interpolation expression is matched structurally. -/
def monomial : Term → Bool
  | .add _ _ => false
  | .neg a => monomial a
  | .mul a b => monomial a && monomial b
  | _ => true

def sameCoefficient (a b : Term) : Bool :=
  decide (a = b) || (monomial a && monomial b && Vm.equivalent a b)

def samePoint : Point → Point → Bool
  | [],[] => true
  | (p,a)::xs,(q,b)::ys => p == q && sameCoefficient a b && samePoint xs ys
  | _,_ => false

def kept (h : Heap) (p : Nat) : Bool :=
  match h.lookup p with
  | some (.keep 256) => true
  | _ => false

def Program.valid (p : Program) (vk : VerifyingKey FrR G) (l : Vm.Plan)
    (out : Heap) (gs : List Term) : Bool :=
  match pointAt out (pn l.memory.pairingLhsMptr),pointAt out (pn l.memory.pairingRhsMptr) with
  | some left,some right =>
    decide (gs = guards (p.rows vk l) (x3At l)) &&
    samePoint left (unitPoint (pn l.memory.piMptr)) &&
    samePoint right (p.rhs vk l) &&
    kept out (header l .g2Base) && kept out (header l .negSG2Base)
  | _,_ => false

def check (vk : VerifyingKey FrR G) (o : CertOut) (b : Bindings) (body : Source.Body) : Bool :=
  let l := o.out.plan
  let e := symbols vk l b
  Weights.check vk l b && decide (Addresses vk o e) &&
  match generate vk o e with
  | none => false
  | some p =>
    rejectedAtZero p.qs && p.joint.valid (nSets l) &&
    match p.test vk o e body with
    | some (out,gs) => p.valid vk l out gs
    | none => false

end Midfall.CheckedGenerator.Opening
