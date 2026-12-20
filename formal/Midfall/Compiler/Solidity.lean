import Midfall.Compiler.Parameters
import Midfall.Compiler.ArithmeticEvidence
import Midfall.Compiler.NativeSchedule.Check

/-! Both Solidity code generators behind one checked interface. There is
no fallback from one requested mode to another. A refused compilation
has no artifact. Success includes a parse of both byte strings. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM

inductive Mode | qvm | direct deriving DecidableEq, Repr

inductive Artifact
  | qvm (o : CertOut)
  | direct (o : Direct.Product) (families : Source.Body)

def Artifact.output : Artifact → CertOut
  | .qvm o => o
  | .direct o _ => o.result

def Artifact.mode : Artifact → Mode
  | .qvm _ => .qvm
  | .direct _ _ => .direct

def Artifact.extra : Artifact → Source.Table
  | .qvm _ => []
  | .direct o _ => directTable o.build.layout

def Artifact.files (a : Artifact) : Bytes × Bytes := sources a.output

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]

/-- The numerator in the QVM mode starts and ends with braces. Lex it
with the same strict Solidity-aware lexer used to accept the verifier
and evaluator. A malformed fragment contributes no program. Both the
whole-source comparison and arithmetic checks remain mandatory. -/
def vmNumerator (ctx : PartialCtx) : Source.Body :=
  GenAst.emitQuotientHelpersAt ctx.quotientPow5Helper ++
    match Source.block (renderQuotientNumeratorBlock ctx) with
    | some b => [.block b]
    | none => []

def target (gi : GenInput r G₁ G₂ Gₜ) : Artifact → Source.Body
  | .qvm o =>
      let pv := (renderOf gi o).pv
      Direct.before pv ++ vmNumerator (partialCtxOfVerifier o.out.model) ++ Direct.after pv
  | .direct o fs => Direct.main (renderOf gi o.result).pv o.build fs

def build (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (relative : Bool := false) :
    Option Artifact := match m with
  | .qvm => (if relative then Arithmetic.checked gi else Vm.compile fuel gi).map Artifact.qvm
  | .direct => do
    let o ← Direct.compile gi relative
    let fs ← Direct.parse o.build
    return .direct o fs

def consistent (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) : Prop :=
  Parameters (renderOf gi a.output).pv a.output.out.model a.extra ∧
  KeyLayout (renderOf gi a.output).pv a.output.out.model gi.cfg.numInstances ∧
  NativeSchedule.check gi.vk a.output.out.plan.proofLayout = true

instance (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) : Decidable (consistent gi a) :=
  by unfold consistent; infer_instance

def compile (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (mode : Mode) (relative : Bool := false) :
    Option Artifact := do
  let a ← build fuel gi mode relative
  if decide (consistent gi a) && Source.check a.output (target gi a) then some a else none

inductive Evidence (gi : GenInput r G₁ G₂ Gₜ) : Artifact → Prop
  | qvm {o} : Arithmetic.Post gi o →
      (∃ q rows c a, Vm.Certificate gi.vk (Arithmetic.packetPlan gi.vk o.out.plan) q rows c a) → Evidence gi (.qvm o)
  | direct {o fs} : Direct.Certificate gi o → Direct.parse o.build = some fs →
      Evidence gi (.direct o fs)

structure Certified (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (a : Artifact) : Prop where
  mode : a.mode = m
  evidence : Evidence gi a
  common : Shared gi a.output
  constants : Parameters (renderOf gi a.output).pv a.output.out.model a.extra
  positions : KeyLayout (renderOf gi a.output).pv a.output.out.model gi.cfg.numInstances
  schedule : NativeSchedule.check gi.vk a.output.out.plan.proofLayout = true
  source : ∃ v, Source.Linked a.output (target gi a) v

variable {fuel : Nat} {gi : GenInput r G₁ G₂ Gₜ} {m : Mode} {a : Artifact}

theorem built {relative : Bool} (h : build fuel gi m relative = some a) :
    a.mode = m ∧ Evidence gi a ∧ Shared gi a.output := by
  cases m with
  | qvm =>
    obtain ⟨o, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    change (if relative then Arithmetic.checked gi else Vm.compile fuel gi) = some o at hv
    split at hv
    · obtain ⟨hp,hc⟩ := Arithmetic.checked_ok hv
      exact ⟨rfl, .qvm hp hc, hp.common⟩
    · obtain ⟨hp,hc⟩ := Arithmetic.old hv
      exact ⟨rfl, .qvm hp hc, hp.common⟩
  | direct =>
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs, hf, ha⟩ := Option.bind_eq_some_iff.mp h
    cases ha
    have hc := ((Direct.compile_iff _ _ relative).mp ho).1
    exact ⟨rfl, .direct hc hf, hc.common⟩

theorem compile_ok {relative : Bool} (h : compile fuel gi m relative = some a) : Certified gi m a := by
  obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.mp h
  split at he
  · rename_i hs
    cases he
    obtain ⟨hm, hc, hk⟩ := built hb
    rw [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact ⟨hm, hc, hk, hs.1.1, hs.1.2.1, hs.1.2.2, Source.checked hs.2⟩
  · cases he

def checkFiles (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (f : Bytes × Bytes) : Bool :=
  match compile fuel gi m with
  | none => false
  | some a => decide (a.files = f)

theorem checkFiles_iff (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (f : Bytes × Bytes) :
    checkFiles fuel gi m f = true ↔
      ∃ a, compile fuel gi m = some a ∧ Certified gi m a ∧ a.files = f := by
  unfold checkFiles
  cases h : compile fuel gi m with
  | none => simp
  | some a =>
    simp only [decide_eq_true_eq, Option.some.injEq]
    exact ⟨fun he => ⟨a, rfl, compile_ok h, he⟩, by rintro ⟨_, rfl, _, he⟩; exact he⟩

theorem Certified.entry (h : Certified gi m a) : LoweringV3.PfxFacts (renderOf gi a.output) := by
  obtain ⟨_, hv⟩ := h.source
  exact h.constants.entry h.common hv

theorem key_execution {files : Bytes × Bytes} (h : checkFiles fuel gi m files = true)
    (c : ExternalCalls) (g : ExternalGas) (s : EvmState) :
    ∃ a v t, Certified gi m a ∧ a.files = files ∧ Source.verifier files.1 = some v ∧
      Source.Key.Runs c g files.2 s .halt t ∧
      t.halted = some (.ret, a.output.out.plan.vk.runtimeBytes.data.toList) := by
  obtain ⟨a, _, hc, rfl⟩ := (checkFiles_iff _ _ _ _).mp h
  obtain ⟨v, hv⟩ := hc.source
  obtain ⟨t, he, ht⟩ := hv.key_runs c g s
  exact ⟨a, v, t, hc, rfl, hv.parsed, he, ht⟩

theorem qvm_source {o : CertOut} (h : Certified gi m (.qvm o)) :
    ∃ v, Source.verifier (sources o).1 = some v ∧
      ∀ addr q, v.body addr = Inline.inlineContractConstants (constTableOf o.out.model)
        (abiGuardBlock o.out.model ++ wrapperLocals o.out.model addr q ++
          target gi (.qvm o)) := by
  obtain ⟨v, hv⟩ := h.source
  exact ⟨v, hv.parsed, hv.body⟩

theorem direct_source {o : Direct.Product} {fs : Source.Body} (h : Certified gi m (.direct o fs)) :
    ∃ v, Source.verifier (sources o.result).1 = some v ∧
      v.second = Direct.before (renderOf gi o.result).pv ++
        [.block (Direct.terms o.build fs)] ++ Direct.after (renderOf gi o.result).pv ∧
      Source.block (Direct.blockText o.build) = some (Direct.terms o.build fs) := by
  obtain ⟨v, hv⟩ := h.source
  cases h.evidence with
  | direct _ hp => exact ⟨v, hv.parsed, hv.main, (Direct.parse_ok hp).2⟩

def pair (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) : Option (Artifact × Artifact) := do
  let vm ← compile fuel gi .qvm
  let direct ← compile fuel gi .direct
  if sameLayout vm.output direct.output then some (vm, direct) else none

theorem pair_ok {x y : Artifact} (h : pair fuel gi = some (x, y)) :
    Certified gi .qvm x ∧ Certified gi .direct y ∧
    (∀ π u, LoweringV3.calldataOfV3 (renderOf gi x.output) π u =
      LoweringV3.calldataOfV3 (renderOf gi y.output) π u) ∧
    (∀ cd, LeanAccepts (renderOf gi x.output) keccak256 cd ↔
      LeanAccepts (renderOf gi y.output) keccak256 cd) := by
  obtain ⟨vm, hv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨direct, hd, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hs
    cases h
    exact ⟨compile_ok hv, compile_ok hd, same_calls _ (common_interface gi hs)⟩
  · cases h

#assert_axioms Certified.entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms compile_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms checkFiles_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_execution [propext, Classical.choice, Quot.sound] native []
#assert_axioms qvm_source [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_source [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
