import Midfall.Compiler.Decider.Numerator
import Midfall.Compiler.Decider.Shell
import Midfall.Compiler.Evaluator.Quotient
import Midfall.Compiler.Optimized.Source

/-! File roles and lowering selection for accumulator and plain builds. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {R : Render r G₁ G₂ Gₜ}
  {π cd : Bytes} {u : Array (Fr r)} {d : DualMSM (Fr r) G₁ G₂ Gₜ}

open Solidity (Bundle Mode Artifact Parameters KeyLayout Slots Suitable viewOf)
open Direct.Structured (bindings guardValid Output Bindings)
variable [DecidableEq G₂]
variable {m : Mode} {a : Artifact} {b : Bundle} {fuel : Nat}
open Source (Body)
open Direct.Structured (guardBody)

/-- Deployment is a pair or an ordered triple. Supplying a surplus evaluator
to an inline build and omitting a pinned evaluator both fail file equality. -/
inductive Files where
  | pair (verifier key : Bytes)
  | triple (verifier key evaluator : Bytes)
  deriving DecidableEq

def Files.verifier : Files → Bytes
  | .pair s _ | .triple s _ _ => s

def Files.key : Files → Bytes
  | .pair _ k | .triple _ k _ => k

def Files.evaluator : Files → Option Bytes
  | .pair _ _ => none
  | .triple _ _ e => some e

/-- A variant carries the extra output of the selected lowering. No variant
allows a free verifier body or a caller-supplied VK. -/
inductive Variant where
  | literal
  | optimized (d : Direct.Build) (body : Body)
  | pinned (ext : Midfall.Generator.QuotientExternal) (pin : Evaluator.Pin) (source : Bytes)

def Variant.pin : Variant → Shell.Pin
  | .pinned _ p _ => some p
  | _ => none

def Variant.evaluator : Variant → Option Bytes
  | .pinned _ _ src => some src
  | _ => none

def Variant.files (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Variant → Files
  | .literal =>
    let s := b.stamped gi
    .pair s.1 s.2
  | .optimized d body =>
    let s := Optimized.files gi b d body
    .pair s.1 s.2
  | .pinned _ _ src =>
    let s := b.stamped gi
    .triple s.1 s.2 src

def Variant.raw (b : Bundle) : Variant → Body
  | .literal => Solidity.numerator b.base
  | .optimized d body => Optimized.program d body
  | .pinned ext pin _ => Evaluator.callerRaw b.base.output.out.plan ext (some pin)

def Variant.code (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Variant → Body
  | .literal => b.quotientBlock gi
  | .optimized d body => Optimized.guardedCode d b.pieces body ++ Solidity.linearPart gi b.base
  | .pinned ext pin _ => Evaluator.block b.base.output ext pin b.pieces

/-- Remove all pin data before constructing the evaluator. The pinned
plan is rendered a second time and compared, byte for byte. -/
def unpinned (o : CertOut) : CertOut :=
  {o with out := {o.out with model := {o.out.model with
      expectedQuotientCodehash := none, expectedQuotientLen := none}}}

def select (b : Bundle) : Target → Option Variant
  | .qvm | .direct => some .literal
  | .optimized opts => do
    let .direct d fs := b.base | none
    let gen ← Optimized.Emit.translate d.build (constTableOf d.result.out.model) fs opts
    return .optimized d.build gen.body
  | .external pin => do
    let ext ← b.base.output.out.model.quotientExternal
    let src ← Evaluator.render (unpinned b.base.output)
    if decide (Evaluator.render b.base.output = some src) then
      some (.pinned ext pin src)
    else none

inductive Selected (b : Bundle) : Target → Variant → Prop
  | vm : Selected b .qvm .literal
  | direct : Selected b .direct .literal
  | optimized {opts d fs gen} (h : b.base = .direct d fs)
      (built : Optimized.Emit.translate d.build (constTableOf d.result.out.model) fs opts =
        some gen) : Selected b (.optimized opts) (.optimized d.build gen.body)
  | external {ext pin src} (placed : b.base.output.out.model.quotientExternal = some ext)
      (early : Evaluator.render (unpinned b.base.output) = some src)
      (stable : Evaluator.render b.base.output = some src) :
      Selected b (.external pin) (.pinned ext pin src)

variable {target : Target} {z : Variant}

theorem selected (h : select b target = some z) : Selected b target z := by
  cases target with
  | qvm => cases h; exact .vm
  | direct => cases h; exact .direct
  | optimized opts =>
    rw [select] at h
    split at h
    · rename_i d fs hd
      obtain ⟨gen,hg,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact .optimized hd hg
    · contradiction
  | external pin =>
    obtain ⟨ext,hq,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨src,hs,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i he
      cases h
      exact .external hq hs (of_decide_eq_true he)
    · contradiction

theorem Selected.pin (h : Selected b target z) : z.pin = target.pin := by cases h <;> rfl

omit [DecidableEq G₂] in
theorem file_roles (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (z : Variant) :
    (z.files gi b).evaluator = z.evaluator ∧ (z.files gi b).key = b.base.files.2 := by
  cases z <;> exact ⟨rfl,rfl⟩

#assert_axioms selected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Selected.pin [propext, Classical.choice, Quot.sound] native []
#assert_axioms file_roles [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
