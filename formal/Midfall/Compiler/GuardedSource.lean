import Midfall.Compiler.Bundle
import Midfall.Compiler.DirectFamilies.Closed

/-! Inserting the new explicit inverse checks leaves the shared helpers
and statement boundaries unchanged. All executions start from the
guarded Solidity file, with its own parser result and function scope. -/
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
open Direct.Structured (Bindings Output guardBody guardText guardValid bindings)

open YulSemantics (hoist)
open Direct.Structured (guard_closed)
private theorem hoist_append (a b : Body) :
    hoist (Bridge.Dialect c g) (a ++ b) =
      hoist (Bridge.Dialect c g) a ++ hoist (Bridge.Dialect c g) b := by
  simp [hoist, List.filterMap_append]

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {b : Bundle}

def arithmetic (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) : Body :=
  let pv := viewOf gi a
  closed a (numerator a) ++ closed a (emitQuotientLin pv) ++ closed a (remainder pv)

def Bundle.next (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Body :=
  let R := renderOf gi b.base.output
  R.slice .transcriptParser ++ Weights.closed R.consts R.pv ++ guardBody b.pieces ++ arithmetic gi b.base

def Bundle.program (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (addr : U256) : Body :=
  let R := renderOf gi b.base.output
  R.preBlock addr ++ (R.slice .vkLoading ++ b.next gi)

theorem Protected.program (h : Protected gi m b) (addr : U256) :
    ∃ v, Source.verifier b.files.1 = some v ∧ v.body addr = b.program gi addr := by
  obtain ⟨v, hv, pin, hfirst, hsecond⟩ := h.parsed
  obtain ⟨w, hw⟩ := h.source.source
  refine ⟨v, hv, ?_⟩
  let cs := constTableOf b.base.output.out.model
  have hp := Weights.pre_safe hw addr
  have hn := safe hw addr
  rw [hw.main, target_eq] at hn
  have hn' := (disjoint_append.mp hn).2
  have hi := (disjoint_append.mp hn').1
  have hd := (disjoint_append.mp hi).1
  have hnum := (disjoint_append.mp hd).2
  have hl := (disjoint_append.mp hi).2
  have hguard : DisjointNames cs (guardBody b.pieces) := by
    intro x hx
    change x ∈ ([] : List String) at hx
    cases hx
  have he : v.first ++ bindVk addr ++ v.second =
      Weights.pre gi b.base addr ++ (guardBody b.pieces ++ (numerator b.base ++
        (emitQuotientLin (viewOf gi b.base) ++ remainder (viewOf gi b.base)))) := by
    simp only [hfirst, hsecond, Bundle.main, Weights.pre, List.append_assoc]
  unfold Source.Verifier.body
  have hpre := Weights.pre_parts hw addr
  dsimp only [closed] at hpre
  rw [he, show v.head.constants = cs from pin.2.2.2.2.1, cut hp, cut hguard, guard_closed,
    cut hnum, cut hl, hpre]
  simp only [Bundle.program, Bundle.next, arithmetic, closed, viewOf, List.append_assoc]

omit [DecidableEq G₂] in
theorem Bundle.scope_eq (b : Bundle) (addr : U256) :
    top c g (b.program gi addr) = scope c g gi b.base addr := by
  have hg : hoist (Bridge.Dialect c g) (guardBody b.pieces) = [] := rfl
  simp only [top, scope, Bundle.program, Bundle.next, arithmetic, viewOf, tail,
    hoist_append, hg, List.nil_append, List.append_assoc, Weights.hoist_closed]
  rfl

theorem guarded_key_cut (h : Protected gi m b) {addr : U256} {cd : Bytes}
    (call : Call (renderOf gi b.base.output) addr cd s)
    (hc : c.Functional) (hg : g.Functional) (obs : Bridge.Obs) :
    Runs c g b.files.1 addr s obs ↔
      if Lowering.Stage.envelopeOk b.base.output.out.plan.proofLayout gi.cfg.numInstances cd then
        At (scope c g gi b.base addr) s (startLocals addr)
          (copied (viewOf gi b.base) (touchMemory s 64 32)) (b.next gi) obs
      else obs = rolledBack s 0x1b99e37c := by
  obtain ⟨_, hv, he⟩ := h.program addr
  rw [runs_parsed s hv, he, body_cut, Bundle.scope_eq]
  exact entry_cut s h.source call hc hg obs (has_fail h.source.entry _ _) _

theorem Protected.key (h : Protected gi m b) :
    ∃ t, Source.Key.Runs c g b.files.2 s .halt t ∧
      t.halted = some (.ret, b.base.output.out.plan.vk.runtimeBytes.data.toList) := by
  obtain ⟨_, hv⟩ := h.source.source
  exact hv.key_runs c g s

#assert_axioms Protected.program [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bundle.scope_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms guarded_key_cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Protected.key [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
