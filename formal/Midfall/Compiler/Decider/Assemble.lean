import Midfall.Compiler.Decider.Outline
import Midfall.Compiler.Release

/-! Assemble a checked plan for both existing lowering procedures. -/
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

/-- Carry the exact generation equation of the selected QVM lowering. The additional
checks below use the actual Direct table, including the constants in the VK. -/
def lower (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (rel : Bool := false) : Option Artifact :=
  match m with
  | .qvm =>
    (if rel then Arithmetic.generate gi else Generator.Certified.generate gi).toOption.map Artifact.qvm
  | .direct => do
    let o ← (Direct.generate gi rel).toOption
    let fs ← Direct.parse o.build
    if decide (Direct.Specific o) then some (.direct o fs) else none

inductive Lowered (gi : GenInput r G₁ G₂ Gₜ) : Artifact → Prop
  | qvm {o} : Arithmetic.Produced gi o → Lowered gi (.qvm o)
  | direct {o fs} : Direct.Generated gi o → Direct.parse o.build = some fs →
      Direct.Specific o → Lowered gi (.direct o fs)

theorem lowered {rel : Bool} (h : lower gi m rel = some a) : a.mode = m ∧ Lowered gi a := by
  cases m with
  | qvm =>
    obtain ⟨o,hg,rfl⟩ := Option.map_eq_some_iff.mp h
    change (if rel then Arithmetic.generate gi else Generator.Certified.generate gi).toOption = some o at hg
    split at hg
    · exact ⟨rfl,.qvm (.relative (Arithmetic.generated (Opening.option_ok hg)))⟩
    · exact ⟨rfl,.qvm (.original (Opening.option_ok hg))⟩
  | direct =>
    obtain ⟨o,hg,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs,hs,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hv
      cases h
      exact ⟨rfl,.direct (Direct.generated (typed := rel) (Opening.option_ok hg)) hs (of_decide_eq_true hv)⟩
    · contradiction

/-- Operand resolution, guarded inversion and the expression rows depend
only on the input circuit and the positions in the lowered plan. -/
def assemble (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) : Option Bundle := do
  let B ← bindings gi.vk gi.E.delta a.output.out.plan
  let O ← (Direct.Structured.compile gi.vk B.input).toOption
  let rows ← Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList
  let b := Bundle.mk a B O rows
  if guardValid B O && decide (Suitable gi b) then some b else none

structure Assembled (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Prop where
  resolved : bindings gi.vk gi.E.delta b.base.output.out.plan = some b.reads
  structured : Direct.Structured.compile gi.vk b.reads.input = .ok b.pieces
  gates : Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList = some b.gates
  covered : guardValid b.reads b.pieces = true
  suitable : Suitable gi b

omit [DecidableEq G₂] in
theorem assembled (h : assemble gi a = some b) : b.base = a ∧ Assembled gi b := by
  obtain ⟨B,hb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨O,ho,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨gs,hg,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i ok
    cases h
    obtain ⟨hv,hs⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨rfl,hb,Opening.option_ok ho,hg,hv,of_decide_eq_true hs⟩
  · contradiction

structure Plan (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (b : Bundle) : Prop
    extends Assembled gi b, Fits gi b.base where
  mode : b.base.mode = m
  lowered : Lowered gi b.base

def plan (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (rel : Bool := false) : Option Bundle := do
  let a ← lower gi m rel
  let b ← assemble gi a
  if fits gi a then some b else none

theorem planned {rel : Bool} (h : plan gi m rel = some b) : Plan gi m b := by
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b',hb,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i ok
    cases h
    obtain ⟨rfl,facts⟩ := assembled hb
    obtain ⟨hm,hg⟩ := lowered ha
    exact ⟨facts,fits_ok ok,hm,hg⟩
  · contradiction

theorem Plan.supported (hp : Accepted gi) (h : Plan gi m b) :
    SupportedW (renderOf gi b.base.output) := hp.supported h.layout h.emptyBases

#assert_axioms lowered [propext, Classical.choice, Quot.sound] native []
#assert_axioms assembled [propext, Classical.choice, Quot.sound] native []
#assert_axioms planned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Plan.supported [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
