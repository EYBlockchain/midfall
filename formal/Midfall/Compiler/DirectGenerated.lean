import Midfall.Compiler.DirectPlan
import Midfall.Compiler.Shared

/-! Recover planner facts by inverting successful execution of the real
generator. The direct key and the computation are built from one input. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientEvaluator Midfall.Generator.PlanNew
open Midfall.LoweringV2 Midfall.Generator.Certified

structure Bound (l : Vm.Plan) (b : Build) : Prop where
  binding : l.direct = some b.erase
  direct : l.lowering = .direct
  noVM : l.quotient = none
  metaData : b.layout.frame = Vm.frame l
  count : b.layout.count = l.meta_.protocol.quotient.total
  columns : b.layout.columns = l.sortedSimple
  selector : b.layout.selector = l.memory.selectorAccMptr
  state : b.layout.state = l.memory.quotientTmpMptr
  stack : b.layout.stack = l.memory.quotientStackMptr
  challenge : b.yp = pn l.memory.yMptr
  result : b.dest = pn l.memory.quotientEvalMptr
  invariants : l.validateGeneratorInvariants = .ok (.ok ())

theorem plan_bound {typed : Bool} {delta : FrR} {cs : ConstraintSystem FrR} {cfg : GeneratorConfig}
    {raw : ConstraintSystemMeta} {vk : Halo2VerifyingKey} {gs : Gates}
    {l : Vm.Plan} {b : Build}
    (ok : plan delta cs cfg raw vk gs typed = .ok (l, b)) :
    b.gs = gs ∧ l.vk = vk ∧ Bound l b := by
  unfold plan at ok
  obtain ⟨⟨vp, m, d, pre⟩, _, ok⟩ := Runs.bind.mp ok
  obtain ⟨proof, _, ok⟩ := Runs.bind.mp ok
  obtain ⟨scratch, _, ok⟩ := Runs.bind.mp ok
  obtain ⟨pcs, _, ok⟩ := Runs.bind.mp ok
  obtain ⟨acc, _, ok⟩ := Runs.bind.mp ok
  obtain ⟨mem, _, ok⟩ := Runs.bind.mp ok
  cases ho : vk.quotientConstOffsetWords with
  | none => simp only [ho] at ok; contradiction
  | some off =>
    simp only [ho] at ok
    obtain ⟨fs, _, ok⟩ := Runs.bind.mp ok
    obtain ⟨parts, _, ok⟩ := Runs.bind.mp ok
    obtain ⟨recd, _, ok⟩ := Runs.bind.mp ok
    split at ok
    · rename_i hi
      cases ok
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hi⟩
    · contradiction
    · contradiction

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]

structure Generated (gi : GenInput r G₁ G₂ Gₜ) (o : Product) : Prop where
  built : ∃ typed, generate gi typed = .ok o
  gates : compileGates gi.vk.cs gi.vk.cs.gates.toList = some o.build.gs
  plan : Bound o.result.out.plan o.build
  key : ∃ raw, ConstraintSystemMeta.new Features.solidity gi.vk.cs gi.cfg.numCommittedInstances =
      .ok raw ∧
    generateVkDirect gi.codecs (buildInputsOf gi raw) (table o.build.gs) =
      .ok o.result.out.plan.vk ∧
    srsFingerprint gi.codecs (buildInputsOf gi raw) = .ok o.result.fingerprint
  layout : Halo2Verifier.validateLayout o.result.out.model = .ok ()

theorem generated {typed : Bool} {gi : GenInput r G₁ G₂ Gₜ} {o : Product}
    (ok : generate gi typed = .ok o) : Generated gi o := by
  have built := ok
  unfold generate at ok
  split at ok
  · contradiction
  · cases hg : compileGates gi.vk.cs gi.vk.cs.gates.toList with
    | none => simp only [hg] at ok; contradiction
    | some gs =>
      simp only [hg] at ok
      obtain ⟨raw, hr, ok⟩ := Runs.bind.mp ok
      obtain ⟨vk, hv, ok⟩ := Runs.bind.mp ok
      obtain ⟨fp, hf, ok⟩ := Runs.bind.mp ok
      obtain ⟨⟨pl, b⟩, hplan, ok⟩ := Runs.bind.mp ok
      obtain ⟨model, _, ok⟩ := Runs.bind.mp ok
      obtain ⟨hgs, hkey, bound⟩ := plan_bound hplan
      split at ok
      · rename_i hm
        cases ok
        subst gs
        subst vk
        exact ⟨⟨typed,built⟩, hg, bound, ⟨raw, hr, hv, hf⟩, hm⟩
      · cases ok

#assert_axioms plan_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms generated [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
