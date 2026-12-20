import Midfall.Compiler.Opening.Final
import Midfall.Compiler.SourceLink
import Midfall.Compiler.VmExecution.Deliver
import Midfall.Compiler.Weights.Image

/-!
Physical scalar and point slots used by the PCS checker. The limb
scalars are powers of the splitting factor scaled by one minus xⁿ.
Each selector is addressed through the quotient accumulator table.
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

def header (l : Vm.Plan) (slot : VkHeaderSlot) : Nat := pn l.memory.vkMptr + 32*slot.word

def fixedBase (l : Vm.Plan) : Nat := pn l.memory.vkMptr + 32*l.vk.constants.length
def sigmaBase (l : Vm.Plan) (n : Nat) : Nat := fixedBase l + 128*n

def slots (p n : Nat) : List Nat := (List.range n).map fun i => p + 128*i

def adviceSlots (l : Vm.Plan) : List Nat :=
  l.meta_.adviceIndices.map fun j => pn l.memory.adviceCommsMptrBase + 128*j

def splitSlot (o : CertOut) := Source.quotientSlot o

def wordAt (p : Nat) : Term := .load (0,p)

def limb (o : CertOut) (i : Nat) : Nat × Term :=
  (pn o.out.plan.memory.quotientLimbCommsMptrBase + 128*i,
    times (wordAt (splitSlot o + 32)) (fullPower (wordAt (splitSlot o)) i))

def selector (l : Vm.Plan) (k : Nat) : Nat × Term :=
  (fixedBase l + 128*k, wordAt (selectorSlot l k))

def linear (o : CertOut) (n : Nat) : Point :=
  (List.range n).map (limb o) ++ o.out.plan.sortedSimple.map (selector o.out.plan)

def labels (l : Vm.Plan) (n : Nat) : Array CommitmentLabel :=
  (List.replicate n CommitmentLabel.noLabel ++ l.sortedSimple.map CommitmentLabel.fixed).toArray

def scratch (l : Vm.Plan) : Nat := l.memory.scalarInvScratchMptr

def language (l : Vm.Plan) (p : Nat) : FrR :=
  if p = pn l.memory.instanceEvalMptr then 2 else p

def symbols {G : Type} (vk : VerifyingKey FrR G) (l : Vm.Plan) (b : Bindings) :
    Weights.Openings FrR :=
  Weights.evaluate (fun _ => language l) (Weights.atImage vk.cs b.input)

def scalarInputs {G : Type} (vk : VerifyingKey FrR G) (o : CertOut) : List Nat :=
  let l := o.out.plan
  [pn l.memory.xMptr,header l .omega,header l .omegaInv,pn l.memory.x1Mptr,
    pn l.memory.x2Mptr,pn l.memory.x3Mptr,pn l.memory.x4Mptr,
    splitSlot o,splitSlot o+32,resultSlot l] ++
    l.sortedSimple.map (selectorSlot l) ++ Weights.spills vk l

end Midfall.CheckedGenerator.Opening
