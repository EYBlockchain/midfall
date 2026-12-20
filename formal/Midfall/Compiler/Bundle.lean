import Midfall.Compiler.Wire
import Midfall.Compiler.DirectFamilies.Execution
import Midfall.Compiler.VmExecution.Program
import Midfall.Compiler.Weights.Source
import Midfall.Compiler.Weights.Image
import Midfall.Compiler.PointCheck.Program
import Midfall.Compiler.Labels

/-! Guarded Solidity output. Native evaluation inverts each compressed
lookup input. Clearing denominators in the polynomial identity alone
loses the failure case, so the compiler emits a read-only guard before
either quotient evaluator. Re-parse the entire resulting file. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)
open YulSemantics (Step EvalExpr ExecStmt ExecStmts VEnv FunEnv Outcome)
open Midfall.Yul
open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail pfxVkEnv preBlock_of_facts)
open Direct (num number_eval word heap)

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Bridge.Dialect c g)) (s : EvmState)
open YulSemantics
open Direct.Structured (Bindings Output guardBody guardText guardValid bindings)

structure Bundle where
  base : Artifact
  reads : Bindings
  pieces : Output
  gates : List (Direct.Identity (Fr r))

def Bundle.files (b : Bundle) : Bytes × Bytes :=
  let m := b.base.output.out.model
  let p := partsOf m
  let parts := { p with lagrange := Weights.repairFor m.numInstances m.numNegLagranges p.lagrange ++ Direct.indent (guardText b.pieces) ++ "\n" }
  ((renderHalo2Verifier (rootCtxOfVerifier m) parts).toUTF8, b.base.files.2)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {b : Bundle} {fuel : Nat}

def Bundle.main (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Body :=
  let pv := viewOf gi b.base
  Weights.before pv ++ guardBody b.pieces ++ numerator b.base ++
    emitQuotientLin pv ++ remainder pv

def Bundle.agrees (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (src : Bytes) : Bool :=
  match Source.verifier src with
  | none => false
  | some v => Source.compare b.base.output (b.main gi) v

/-- Run the symbolic validator over the exact closed evaluator selected
    by the artifact. Fuel is a checker's search limit only. -/
def verifiedArithmetic (gi : GenInput r G₁ G₂ Gₜ) (B : Bindings) (O : Output) :
    Artifact → Bool
  | .qvm o => Vm.Execution.check 1024 gi.vk o B O
  | .direct o fs =>
    decide (ptrAddr o.result.out.plan.vkMptr = ptrAddr o.result.out.plan.memory.vkMptr) &&
    Direct.Structured.verify 2048 (constTableOf o.result.out.model) o.build fs B O

/-- Layout, key order and native operand checks for a successful emission. -/
def Suitable (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Prop :=
  let l := b.base.output.out.plan
  let rows := Vm.Execution.nativeRows b.reads.input b.gates b.pieces
  Fold.labelsOK (rows.map Prod.fst) l.sortedSimple gi.vk.fixedCommitments.size ∧
  Weights.check gi.vk l b.reads = true ∧ gi.cfg.numInstances < 2^31 ∧
  PointCheck.check (viewOf gi b.base) = true

instance (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Decidable (Suitable gi b) := by
  unfold Suitable
  dsimp only
  infer_instance

def protect (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) : Option Bundle := do
  let B ← bindings gi.vk gi.E.delta a.output.out.plan
  let O ← (Direct.Structured.compile gi.vk B.input).toOption
  let rows ← Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList
  let b := Bundle.mk a B O rows
  if guardValid B O && verifiedArithmetic gi B O a && decide (Suitable gi b) && b.agrees gi b.files.1 then some b else none

def guarded (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (relative : Bool := false) : Option Bundle :=
  (compile fuel gi m relative).bind (protect gi)

def guardedPair (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) : Option (Bundle × Bundle) := do
  let x ← guarded fuel gi .qvm
  let y ← guarded fuel gi .direct
  if sameLayout x.base.output y.base.output then some (x,y) else none

structure Protected (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (b : Bundle) : Prop where
  source : Certified gi m b.base
  resolved : bindings gi.vk gi.E.delta b.base.output.out.plan = some b.reads
  structured : Direct.Structured.compile gi.vk b.reads.input = .ok b.pieces
  gates : Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList = some b.gates
  covered : guardValid b.reads b.pieces = true
  evaluated : verifiedArithmetic gi b.reads b.pieces b.base = true
  suitable : Suitable gi b
  parsed : ∃ v, Source.verifier b.files.1 = some v ∧ Source.pins b.base.output v ∧
    v.first = abiGuardBlock b.base.output.out.model ∧ v.second = b.main gi

omit [DecidableEq G₂] in
theorem Bundle.parsed {src : Bytes} (h : b.agrees gi src = true) :
    ∃ v, Source.verifier src = some v ∧ Source.pins b.base.output v ∧
    v.first = abiGuardBlock b.base.output.out.model ∧ v.second = b.main gi := by
  unfold Bundle.agrees at h
  split at h
  · cases h
  · rename_i v hp
    simp only [Source.compare, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨v, hp, h.1.1, SyntaxEq.stmtsBeq_eq _ _ h.1.2, SyntaxEq.stmtsBeq_eq _ _ h.2⟩

theorem protect_ok (h : Certified gi m art) (he : protect gi art = some b) :
    b.base = art ∧ Protected gi m b := by
  obtain ⟨B, hb, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨O, ho, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨rows, hr, he⟩ := Option.bind_eq_some_iff.mp he
  dsimp only at he
  split at he
  · rename_i hv
    cases he
    obtain ⟨hc, hv⟩ := Bool.and_eq_true _ _ |>.mp hv
    obtain ⟨hc, hs⟩ := Bool.and_eq_true _ _ |>.mp hc
    obtain ⟨hg, heval⟩ := Bool.and_eq_true _ _ |>.mp hc
    have hO : Direct.Structured.compile gi.vk B.input = .ok O := by
      cases hx : Direct.Structured.compile gi.vk B.input with
      | error => rw [hx] at ho; cases ho
      | ok => rw [hx] at ho; cases ho; rfl
    exact ⟨rfl, h, hb, hO, hr, hg, heval, of_decide_eq_true hs, Bundle.parsed hv⟩
  · cases he

theorem guarded_ok {relative : Bool} (h : guarded fuel gi m relative = some b) : Protected gi m b := by
  obtain ⟨a, ha, he⟩ := Option.bind_eq_some_iff.mp h
  exact (protect_ok (compile_ok ha) he).2

theorem guardedPair_ok {x y : Bundle} (h : guardedPair fuel gi = some (x,y)) :
    Protected gi .qvm x ∧ Protected gi .direct y ∧
      SameInterface (renderOf gi x.base.output) (renderOf gi y.base.output) := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hs
    cases h
    exact ⟨guarded_ok ha, guarded_ok hb, common_interface gi hs⟩
  · contradiction

def checkGuarded (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (f : Bytes × Bytes) : Bool :=
  match guarded fuel gi m with
  | some b => decide (b.files = f)
  | none => false

theorem checkGuarded_iff (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (f : Bytes × Bytes) :
    checkGuarded fuel gi m f = true ↔
      ∃ b, guarded fuel gi m = some b ∧ Protected gi m b ∧ b.files = f := by
  unfold checkGuarded
  cases h : guarded fuel gi m with
  | none => simp
  | some b =>
    simp only [decide_eq_true_eq, Option.some.injEq]
    exact ⟨fun he => ⟨b, rfl, guarded_ok h, he⟩, by rintro ⟨_, rfl, _, he⟩; exact he⟩

#assert_axioms protect_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms guarded_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms guardedPair_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms checkGuarded_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
