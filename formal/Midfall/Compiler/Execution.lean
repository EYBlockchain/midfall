import Midfall.Compiler.Entry

/-! Source-level execution from the parsed verifier. All function scopes
come from hoisting exactly that program. Scope restoration and commit
or rollback use the vendored semantics for the whole block. -/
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

def top (c : ExternalCalls) (g : ExternalGas) (p : Body) : FunEnv (Bridge.Dialect c g) :=
  [YulSemantics.hoist (Bridge.Dialect c g) p]

def BodyRun (c : ExternalCalls) (g : ExternalGas) (p : Body) (s : EvmState) (obs : Bridge.Obs) : Prop :=
  ∃ W, Bridge.RunCommitted c g p s W obs.state obs.outcome

def Runs (c : ExternalCalls) (g : ExternalGas) (src : Bytes) (addr : U256)
    (s : EvmState) (obs : Bridge.Obs) : Prop :=
  ∃ v, Source.verifier src = some v ∧ BodyRun c g (v.body addr) s obs

theorem runs_parsed {src : Bytes} {v : Verifier} (h : Source.verifier src = some v)
    (addr : U256) (obs : Bridge.Obs) :
    Runs c g src addr s obs ↔ BodyRun c g (v.body addr) s obs := by
  unfold Runs
  simp only [h, Option.some.injEq, exists_eq_left']

theorem stmts {p : Body} {obs : Bridge.Obs} :
    BodyRun c g p s obs ↔
      ∃ W t, ExecStmts (Bridge.Dialect c g) (top c g p) [] s p W t obs.outcome ∧
        obs.state = committedState s t := by
  constructor
  · rintro ⟨_, t, h, ht⟩
    cases h with
    | block run => exact ⟨_, t, run, ht⟩
  · rintro ⟨W, t, h, ht⟩
    exact ⟨_, t, Step.block h, ht⟩

theorem BodyRun.unique {p : Body} {s : EvmState} {x y : Bridge.Obs} (h : BodyRun c g p s x)
    (hc : c.Functional) (hg : g.Functional) (k : BodyRun c g p s y) : x = y := by
  obtain ⟨_, hx⟩ := h
  obtain ⟨_, hy⟩ := k
  obtain ⟨_, hs, ho⟩ := Bridge.RunCommitted.det hc hg hx hy
  cases x; cases y
  congr

theorem run_after {p q : Body} {s t : EvmState} {V : VEnv (Bridge.Dialect c g)}
    {obs : Bridge.Obs}
    (hc : c.Functional) (hg : g.Functional)
    (h : ExecStmts (Bridge.Dialect c g) (top c g (p++q)) [] s p V t .normal) :
    BodyRun c g (p++q) s obs ↔
      ∃ W u, ExecStmts (Bridge.Dialect c g) (top c g (p++q)) V t q W u obs.outcome ∧
        obs.state = committedState s u := by
  rw [stmts]
  constructor
  · rintro ⟨W, u, he, hu⟩
    rcases Step.stmts_append_inv he with ⟨V', t', hp, hq⟩ | ⟨hp, hn⟩
    · obtain ⟨rfl, rfl, _⟩ := ExecStmts.det (Bridge.dialect_deterministic hc hg) hp h
      exact ⟨_, _, hq, hu⟩
    · exact False.elim (hn (ExecStmts.det (Bridge.dialect_deterministic hc hg) hp h).2.2)
  · rintro ⟨W, u, he, hu⟩
    exact ⟨_, _, Sequence.append h he, hu⟩

theorem run_stop {p q : Body} {s t : EvmState} {V : VEnv (Bridge.Dialect c g)}
    (h : ExecStmts (Bridge.Dialect c g) (top c g (p++q)) [] s p V t .halt) :
    BodyRun c g (p++q) s ⟨committedState s t, .halt⟩ :=
  (stmts _).mpr ⟨_, _, Sequence.stop h (by decide) _, rfl⟩

def rolledBack (s : EvmState) (err : Nat) : Bridge.Obs :=
  ⟨committedState s (reject s err), .halt⟩

theorem rollback (err : Nat) :
    (rolledBack s err).state = { s with halted := some (.revert, readBytes (report s err).memory 0 4) } := rfl

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable (addr : U256) (cert : Certified gi m art)

def OpenHead (o : CertOut) (s : EvmState) : Prop :=
  pfxAbiWord s.env.calldata o.out.plan.proofLayout.proofEnd = 0 ∧
    pfxMemWord s.memory o.out.plan.memory.transcriptMptr = 0

include cert in
theorem run_tail (hc : c.Functional) (hg : g.Functional)
    (ok : OpenHead art.output s) (obs : Bridge.Obs) :
    Runs c g art.files.1 addr s obs ↔
      ∃ W t, ExecStmts (Bridge.Dialect c g)
        (top c g ((renderOf gi art.output).preBlock addr ++ tail gi art)) (startLocals addr)
        (touchMemory s 64 32) (tail gi art) W t obs.outcome ∧ obs.state = committedState s t := by
  obtain ⟨v, hv⟩ := cert.source
  rw [Artifact.files, runs_parsed s hv.parsed, body_eq hv]
  exact run_after hc hg (entered _ _ cert.entry addr ok.1 ok.2)

include cert in
theorem fail_head (h : ¬ OpenHead art.output s) (c : ExternalCalls) (g : ExternalGas) :
    ∃ err, (err = 0x1b99e37c ∨ err = 0xc9888d23) ∧
      Runs c g art.files.1 addr s (rolledBack s err) := by
  obtain ⟨v, hv⟩ := cert.source
  by_cases ha : pfxAbiWord s.env.calldata art.output.out.plan.proofLayout.proofEnd = 0
  · have hn := fun hm => h ⟨ha, hm⟩
    refine ⟨0xc9888d23, Or.inr rfl, ?_⟩
    rw [Artifact.files, runs_parsed s hv.parsed, body_eq hv]
    exact run_stop (t := reject (touchMemory s 64 32) 0xc9888d23)
      (rejectMemory _ _ cert.entry addr ha hn)
  · refine ⟨0x1b99e37c, Or.inl rfl, ?_⟩
    rw [Artifact.files, runs_parsed s hv.parsed, body_eq hv]
    exact run_stop (rejectABI _ _ cert.entry addr ha)

#assert_axioms run_tail [propext, Classical.choice, Quot.sound] native []
#assert_axioms fail_head [propext, Classical.choice, Quot.sound] native []
#assert_axioms rollback [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
