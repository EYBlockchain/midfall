import Midfall.Compiler.Decider.Operate
import Midfall.Compiler.Decider.Preparation
import Midfall.Compiler.Decider.Transport
import Midfall.Compiler.Accumulator.Protect
import Midfall.Compiler.Accumulator.Pcs
import Midfall.Compiler.Accumulator.Execute
import Midfall.Compiler.Batch.Certificate

/-! Checking parser, opening, and the choice between single and batched final verification. -/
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
open YulSemantics (FunEnv VEnv ExecStmts)
open Midfall.Yul.Bridge (Dialect)
open Direct (heap word)
open Vm.Execution (Live ySlot native_result nativeRows specialize)
open Direct.Structured (guardBody guard_pass guard_fail Setup)
variable {c : ExternalCalls} {gas : ExternalGas} {s t : EvmState}
  {f : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)} {M : Vm.Memory}
  {alg : Solidity.LinearRead G₁} {es : Direct.Terms r}
open Source (Body)
variable {target : Target} {z : Variant} {p : Evaluator.Pin}
  {ext : Midfall.Generator.QuotientExternal} {src : Bytes}
open Accumulator (ParserSafe MiddleSafe pcsCheck)

/-- Re-run the PCS symbolic interpreter with three extra protected ranges
when a carried opening is present. This is distinct from checking its
arithmetic on the same program. -/
def lastCheck (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Bool :=
  let o := b.base.output
  let R := renderOf gi o
  match gi.cfg.accumulator with
  | none => Final.check o
  | some e =>
    Accumulator.check o.out.plan e.offset R.consts &&
    decide (ParserSafe R.plan (Parser.expected gi.vk R.plan R.pv)) &&
    decide (MiddleSafe o (Weights.config R.plan R.pv)) &&
    pcsCheck gi.vk o b.reads (R.slice .pcs) && Batch.validate gi o

structure Carried (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (i : Nat) : Prop where
  encoding : gi.cfg.accumulator = some (Generator.AccumulatorEncoding.new i 7 56)
  length : i + 12 = gi.cfg.numInstances
  shape : (toExec (Generator.AccumulatorEncoding.new i 7 56)).fixedScalarCount
    gi.cfg.numInstances = some 0
  decode : Accumulator.Checked b.base.output.out.plan i (renderOf gi b.base.output).consts
  parser : ParserSafe b.base.output.out.plan
    (Parser.expected gi.vk b.base.output.out.plan (viewOf gi b.base))
  middle : MiddleSafe b.base.output
    (Weights.config b.base.output.out.plan (viewOf gi b.base))
  pcs : pcsCheck gi.vk b.base.output b.reads ((renderOf gi b.base.output).slice .pcs) = true
  batch : Batch.Verified (renderOf gi b.base.output)

def Last (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Prop :=
  (gi.cfg.accumulator = none ∧ Final.check b.base.output = true) ∨ ∃ i, Carried gi b i

omit [DecidableEq G₂] in
theorem last_ok (h : Accepted gi) (ok : lastCheck gi b = true) : Last gi b := by
  unfold lastCheck at ok
  dsimp only at ok
  rcases h.form with hs|hs
  · rw [hs] at ok
    exact .inl ⟨hs,ok⟩
  · obtain ⟨i,hi,hn,h0⟩ := hs.acc
    rw [hi] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hdec,hp⟩,hm⟩,hpcs⟩,hf⟩ := ok
    exact .inr ⟨i,hi,hn,h0,Accumulator.checked hdec,hp,hm,hpcs,Batch.valid hf⟩

def stageCheck (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Bool :=
  let o := b.base.output
  let R := renderOf gi o
  Parser.check fuel R && Middle.check gi b &&
    Opening.check gi.vk o b.reads (R.slice .pcs) &&
    decide (Opening.scratch R.plan + 192 < 2^256) && lastCheck gi b

structure Stages (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Prop where
  parser : Parser.Checked fuel (renderOf gi b.base.output)
  middle : Middle.Checked gi b
  opening : Opening.check gi.vk b.base.output b.reads
    ((renderOf gi b.base.output).slice .pcs) = true
  scratch : Opening.scratch b.base.output.out.plan + 192 < 2^256
  last : Last gi b

omit [DecidableEq G₂] in
theorem stages_ok (h : Accepted gi) (ok : stageCheck fuel gi b = true) :
    Stages fuel gi b := by
  simp only [stageCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hp,hm⟩,ho⟩,hs⟩,hl⟩ := ok
  exact ⟨Parser.check_ok hp,Middle.check_ok hm,ho,hs,last_ok h hl⟩

#assert_axioms last_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms stages_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
