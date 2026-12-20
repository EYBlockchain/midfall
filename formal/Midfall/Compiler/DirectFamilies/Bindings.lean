import Midfall.Compiler.DirectFamilies.Compile
import Midfall.Compiler.DirectRender

/-! Canonical input image of a one-proof verifier at the end of the
Lagrange block. Both quotient implementations use these byte addresses.
Map lookup for sigma uses the source permutation column order, independent
of the order in which the lowering accumulated its hash-map entries. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.Generator.PlanNew (pn)

def load (p : Nat) := Term.load (0, p)

@[simp] theorem load_eval (m : Memory) (p : Nat) : (load p).eval m = m 0 p := rfl

def querySlots (cs : ConstraintSystem FrR) : List Slot :=
  (cs.adviceQueries.toList.map fun q => Slot.advice q.1.index q.2.int) ++
  (cs.fixedQueries.toList.filterMap fun q =>
    if cs.hasSimpleSelectorCol q.1.index then none else some (.fixed q.1.index q.2.int)) ++
  (cs.instanceQueries.toList.map fun q => Slot.instanceCol q.1.index q.2.int) ++
  ((List.range cs.numChallenges).map Slot.challenge)

def queryLayout (l : Vm.Plan) : Layout := layoutOf (Vm.frame l) l.memory 0 0

private def fromWord (w : Generator.Word) : Option Term := (wordAddress w).map load

private def setAt (z : Generator.Word × Generator.Word × Option Generator.Word) : Option (Permutation.SetEvaluated Term) := do
  let last ← match z.2.2 with
    | some w => (fromWord w).map some
    | none => some none
  return ⟨← fromWord z.1, ← fromWord z.2.1, last⟩

private def lookupAt (z : Generator.Word × List Generator.Word × Generator.Word × Generator.Word) : Option (Logup.Evals Term) := do
  return ⟨← fromWord z.1, (← z.2.1.mapM fromWord).toArray, ← fromWord z.2.2.1, ← fromWord z.2.2.2⟩

def inputsAt (cs : ConstraintSystem FrR) (delta : FrR) (l : Vm.Plan) : Option Inputs := do
  let m := l.memory
  let sigma ← cs.permutation.columns.toList.mapM fun col =>
    (hashMapGet l.data.permutationEvals col).bind fromWord
  let pe ← l.data.permutationZEvals.mapM setAt
  let le ← l.data.lookupEvals.mapM lookupAt
  let te ← l.data.trashcanEvals.mapM fun w => (fromWord w).map Trash.Eval.mk
  return {
    read := fun s => load ((queryLayout l).ptr s), delta
    pe := pe.toArray, le := le.toArray, te := te.toArray, common := ⟨sigma.toArray⟩
    x := load (pn m.xMptr), xn := load (pn m.xNMptr), beta := load (pn m.betaMptr)
    gamma := load (pn m.gammaMptr), theta := load (pn m.thetaMptr)
    trash := load (pn m.trashChallengeMptr)
    tri := ⟨load (pn m.lLastMptr), load (pn m.lBlindMptr), load (pn m.l0Mptr)⟩ }

def Inputs.openings (I : Inputs) : List Term :=
  I.common.permutationEvals.toList ++
    (I.pe.toList.flatMap fun z => [z.permutationProductEval, z.permutationProductNextEval] ++
      z.permutationProductLastEval.toList) ++
    (I.le.toList.flatMap fun z => [z.multiplicitiesEval] ++ z.helperEvals.toList ++
      [z.accumulatorEval, z.accumulatorNextEval]) ++
    (I.te.toList.map (·.trashEval))

def Inputs.cells (I : Inputs) (cs : ConstraintSystem FrR) : List Term :=
  [I.x, I.xn, I.beta, I.gamma, I.theta, I.trash, I.tri.lLast, I.tri.lBlind, I.tri.l0] ++
    (querySlots cs).map I.read ++ I.openings

def Inputs.widths (I : Inputs) : Vm.Widths :=
  ⟨I.pe.size, I.common.permutationEvals.size, I.le.toList.map (·.helperEvals.size), I.te.size⟩

theorem widths_eq (I : Inputs) (m : Memory) : Vm.actual (I.args m) = I.widths := by
  simp [Vm.actual, Inputs.args, Inputs.widths, evalLookup, Function.comp_def]

structure Bindings where
  input : Inputs
  addresses : List Nat

def Bindings.fields (B : Bindings) := B.addresses.map fun p => (p, load p)

def address : Term → Option Nat
  | .load (0, p) => some p
  | _ => none

def image (cs : ConstraintSystem FrR) (delta : FrR) (l : Vm.Plan) : Option Bindings := do
  let I ← inputsAt cs delta l
  let ps ← (I.cells cs).mapM address
  return ⟨I, ps⟩

def Bound (cs : ConstraintSystem FrR) (l : Vm.Plan) (B : Bindings) : Prop :=
  (∀ s ∈ querySlots cs, (queryLayout l).resolve s = some ((queryLayout l).ptr s)) ∧
  B.input.widths = Vm.declared l ∧
  B.addresses.Nodup ∧
  ∀ p ∈ B.addresses, p % 32 = 0 ∧ p + 32 ≤ 2^256

instance (cs : ConstraintSystem FrR) (l : Vm.Plan) (B : Bindings) :
    Decidable (Bound cs l B) := by unfold Bound; infer_instance

variable {G : Type}

def bindings (vk : VerifyingKey FrR G) (delta : FrR) (l : Vm.Plan) : Option Bindings := do
  let B ← image vk.cs delta l
  if Bound vk.cs l B then some B else none

theorem bindings_ok {vk : VerifyingKey FrR G} {delta : FrR} {l : Vm.Plan} {B : Bindings}
    (hb : bindings vk delta l = some B) :
    image vk.cs delta l = some B ∧ Bound vk.cs l B := by
  obtain ⟨b, he, hh⟩ := Option.bind_eq_some_iff.mp hb
  split at hh
  · cases hh
    exact ⟨he, by assumption⟩
  · contradiction

theorem bindings_read {vk : VerifyingKey FrR G} {delta : FrR} {l : Vm.Plan} {B : Bindings}
    (hb : bindings vk delta l = some B) :
    B.input.read = (fun s => load ((queryLayout l).ptr s)) ∧ B.input.delta = delta := by
  obtain ⟨I, hi, hx⟩ := Option.bind_eq_some_iff.mp (bindings_ok hb).1
  obtain ⟨_, _, hB⟩ := Option.bind_eq_some_iff.mp hx
  cases hB
  unfold inputsAt at hi
  obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨_, _, h₃⟩ := Option.bind_eq_some_iff.mp h₂
  obtain ⟨_, _, h₄⟩ := Option.bind_eq_some_iff.mp h₃
  cases h₄
  exact ⟨rfl, rfl⟩

theorem bindings_widths {vk : VerifyingKey FrR G} {delta : FrR} {l : Vm.Plan} {B : Bindings}
    (hb : bindings vk delta l = some B) (m : Memory) :
    Vm.actual (B.input.args m) = Vm.declared l :=
  (widths_eq _ _).trans (bindings_ok hb).2.2.1

#assert_axioms bindings_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms bindings_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms bindings_widths [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

