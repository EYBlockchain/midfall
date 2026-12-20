import Midfall.Compiler.Coverage.Flow.Helpers
import Midfall.Compiler.Decider.Read

/-! Coverage of the symbolic parser and scoped read checker for every generated layout. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Solidity (Bundle)
open DeciderRequest (Input)

variable {R : Render r G₁z G2fold G₁z} {z : Site} {cfg : VerifierMemoryLayoutConfig}
  {fuel : Nat} {b : Bundle} {gi : DeciderRequest.Model} {q : Input} {t : Decider.Target}
  {a k : Nat} {cs : Array Nat}

theorem transcript (o : Origin z R.plan cfg) (sh : Shape R.vk z) (hz : z.Fits)
    (ht : Taken z R.pv) (hc : Hits z (constTableOf R.model))
    (hn : z.n < r) (hbits : R.E.field.numBits = 255) (hf : z.cost ≤ fuel) :
    Parser.check fuel R = true ∧ Decider.readCheck fuel R = true := by
  have eh : Parser.helperCheck buf R.helpers = true := hc.helper R.pv
  have es : R.slice .transcriptParser = z.code mismatch := hc.slice ht rfl
  have em : R.pv.memory.transcriptMptr = buf := o.addresses.transcript
  have ee := o.expected sh (pv := R.pv) rfl rfl ht.instances
  constructor
  · have hfitted := o.fits sh (pv := R.pv) rfl rfl ht.instances hn
    unfold Parser.check
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      decide_eq_true_eq,decide_eq_true_eq]
    refine ⟨⟨hbits,hfitted⟩,?_⟩
    obtain ⟨xs,hxs,he⟩ := hz.run false mismatch
    have hc := z.complete ht.offsets ht.instances hxs false
    have hrun : Parser.execute buf fuel Parser.initial (.stmts (z.code mismatch)) =
        some ⟨frame buf z.stop 160 false z.positions xs,z.events⟩ := he fuel hf
    simp only [Parser.translate,em,eh,es,ee,guard,↓reduceIte,Bind.bind,Option.bind,pure,
      hrun,hc]
  · obtain ⟨xs,hxs,he⟩ := hz.run R.cfg.accumulator.isSome mismatch
    have hc := z.complete ht.offsets ht.instances hxs R.cfg.accumulator.isSome
    have hr : Decider.readVars R = base R.cfg.accumulator.isSome [] := by
      unfold Decider.readVars base
      split <;> rfl
    simp only [Decider.readCheck,em,es,hr,he fuel hf,ee,hc,hxs.no_qe]
    rfl

def site (q : Input) (a : Nat) (cs : Array Nat) (k : Nat) (b : Bundle) : Site :=
  ofInput q.key q.instances a cs k b.base.output.out.plan.vk.len

structure Planned (q : Input) (a : Nat) (cs : Array Nat) (k : Nat)
    (cfg : VerifierMemoryLayoutConfig) (b : Bundle) : Prop where
  initial : Initial q.key q.instances a cs
  points : k ≤ 2000
  capacity : b.base.output.out.plan.vk.len < 2^200
  origin : Origin (site q a cs k b) b.base.output.out.plan cfg

theorem bits (hd : q.Denotes t gi) : gi.E.field.numBits = 255 := by
  unfold DeciderRequest.Input.Denotes at hd
  split at hd
  · subst gi; rfl
  · obtain ⟨_,_,rfl⟩ := hd
    rfl

theorem Planned.fit (h : Planned q a cs k cfg b) : (site q a cs k b).Fits :=
  fits_of h.initial h.points h.capacity

theorem Planned.shape (h : Planned q a cs k cfg b)
    (hd : q.Denotes t gi) (hb : Decider.Plan gi t.mode b) :
    Shape gi.vk (site q a cs k b) := by
  have hc := hb.schedule
  rw [hd.fields.1,h.origin.offsets] at hc
  rw [hd.fields.1]
  exact shape_of h.initial hc

theorem Planned.taken (h : Planned q a cs k cfg b)
    (hd : q.Denotes t gi) (hb : Decider.Plan gi t.mode b) :
    Taken (site q a cs k b) (renderOf gi b.base.output).pv := by
  apply Flow.taken h.origin (built hb.lowered)
  rw [hd.fields.2.1]; rfl

theorem Planned.hits (h : Planned q a cs k cfg b)
    (hb : Decider.Plan gi t.mode b) :
    Hits (site q a cs k b) (constTableOf b.base.output.out.model) :=
  Flow.hits h.origin rfl h.origin.offsets hb.constants hb.positions.1

theorem Planned.transcript (h : Planned q a cs k cfg b)
    (hd : q.Denotes t gi) (hb : Decider.Plan gi t.mode b) (hf : flowFuel q.key q.instances ≤ fuel) :
    Parser.check fuel (renderOf gi b.base.output) = true ∧
      Decider.readCheck fuel (renderOf gi b.base.output) = true := by
  apply Flow.transcript h.origin (h.shape hd hb) h.fit (h.taken hd hb) (h.hits hb) _ (bits hd)
  · exact (fuel_of h.initial _ h.points).trans hf
  · exact h.initial.key.instances.trans (by decide +kernel)

#assert_axioms Planned.transcript [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
