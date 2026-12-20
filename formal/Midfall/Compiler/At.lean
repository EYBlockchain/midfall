import Midfall.Compiler.Shape
import Midfall.Compiler.RuntimeGoal

/-! Composition at a cut in a parsed source program. The function
environment and the state used for rollback stay fixed at all cuts. -/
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

open Midfall.LoweringV2.Blocks.VkLoading
open Midfall.LoweringV3.VkWindow Midfall.LoweringV3.VkClean
open YulSemantics (Expr Stmt)

open YulSemantics (lookupFun hoist)
open Midfall.LoweringV2.Blocks.TraceReturn (failFDecl)

def At (f : FunEnv (Bridge.Dialect c g)) (s₀ : EvmState)
    (V : VEnv (Bridge.Dialect c g)) (s : EvmState) (p : Body) (obs : Bridge.Obs) : Prop :=
  ∃ W t, ExecStmts (Bridge.Dialect c g) f V s p W t obs.outcome ∧
    obs.state = committedState s₀ t

variable {f : FunEnv (Bridge.Dialect c g)} {V W : VEnv (Bridge.Dialect c g)}
  {s₀ t : EvmState} {p q : Body} {obs : Bridge.Obs}

theorem At.step (hc : c.Functional) (hg : g.Functional)
    (he : ExecStmts (Bridge.Dialect c g) f V s p W t .normal) :
    At f s₀ V s (p ++ q) obs ↔ At f s₀ W t q obs := by
  constructor
  · rintro ⟨U, u, h, hu⟩
    rcases Step.stmts_append_inv h with ⟨W', t', hp, hq⟩ | ⟨hp, hn⟩
    · obtain ⟨rfl, rfl, _⟩ := ExecStmts.det (Bridge.dialect_deterministic hc hg) hp he
      exact ⟨_, _, hq, hu⟩
    · exact False.elim (hn (ExecStmts.det (Bridge.dialect_deterministic hc hg) hp he).2.2)
  · rintro ⟨U, u, h, hu⟩
    exact ⟨_, _, Sequence.append he h, hu⟩

theorem At.done (hc : c.Functional) (hg : g.Functional)
    (he : ExecStmts (Bridge.Dialect c g) f V s p W t .halt) :
    At f s₀ V s (p ++ q) obs ↔ obs = ⟨committedState s₀ t, .halt⟩ := by
  have hs := Sequence.stop he (by decide) q
  constructor
  · rintro ⟨U, u, h, hu⟩
    obtain ⟨_, rfl, ho⟩ := ExecStmts.det (Bridge.dialect_deterministic hc hg) h hs
    cases obs; congr
  · rintro rfl
    exact ⟨_, _, hs, rfl⟩

theorem commit_reject (err : Nat) (ht : t.returndata = s.returndata) :
    (⟨committedState s (reject t err), .halt⟩ : Bridge.Obs) = rolledBack s err := by
  let w := word err <<< 224
  let bytes := [byteAt w 31, byteAt w 30, byteAt w 29, byteAt w 28]
  change (⟨{ s with halted := some (.revert,bytes), returndata := t.returndata }, .halt⟩ :
    Bridge.Obs) = ⟨{ s with halted := some (.revert,bytes) }, .halt⟩
  rw [ht]

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {R : Render r G₁ G₂ Gₜ} {extra : Table}

structure Call (R : Render r G₁ G₂ Gₜ) (addr : U256) (cd : Bytes) (s : EvmState) : Prop where
  method : Runtime.Method cd
  calldata : s.env.calldata = cd.data.toList
  key : Deployed R.pv addr s
  memory : (loadWord s.memory 64).toNat ≤ R.pv.memory.transcriptMptr

def afterKey (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) : Body :=
  let R := renderOf gi a.output
  R.slice .transcriptParser ++ R.slice .lagrange ++ closed a (numerator a) ++
    closed a (emitQuotientLin R.pv) ++ closed a (remainder R.pv)

def scope (c : ExternalCalls) (g : ExternalGas) (gi : GenInput r G₁ G₂ Gₜ)
    (a : Artifact) (addr : U256) :=
  top c g ((renderOf gi a.output).preBlock addr ++ tail gi a)

theorem tail_eq : tail gi art = (renderOf gi art.output).slice .vkLoading ++ afterKey gi art := by
  simp only [tail, afterKey, List.append_assoc]

theorem entry_cut [DecidableEq G₂] (cert : Certified gi m art) {addr : U256} {cd : Bytes}
    (call : Call (renderOf gi art.output) addr cd s)
    (hc : c.Functional) (hg : g.Functional) (obs : Bridge.Obs) (hf : HasFail f) (rest : Body) :
    let R := renderOf gi art.output
    At f s [] s (R.preBlock addr ++ (R.slice .vkLoading ++ rest)) obs ↔
      if Lowering.Stage.envelopeOk art.output.out.plan.proofLayout gi.cfg.numInstances cd then
        At f s (startLocals addr)
          (copied (viewOf gi art) (touchMemory s 64 32)) rest obs
      else obs = rolledBack s 0x1b99e37c := by
  let R := renderOf gi art.output
  let t := touchMemory s 64 32
  have ht : t.env.calldata = cd.data.toList := call.calldata
  have hb : cd.size < 2^256 := lt_trans call.method.2 (by decide)
  have hi := shape_iff cert.load cert.entry cd call.method.1 hb
  have hm : pfxMemWord s.memory R.pv.memory.transcriptMptr = 0 :=
    (pfxMemWord_eq_zero _ _ cert.constants.2.2.2.2.2.2.2).mpr call.memory
  change _ ↔ if Lowering.Stage.envelopeOk R.plan.proofLayout R.cfg.numInstances cd then _ else _
  by_cases ha : pfxAbiWord cd.data.toList R.plan.proofLayout.proofEnd = 0
  · have hentry : OpenHead art.output s := ⟨by rw [call.calldata]; exact ha, hm⟩
    rw [At.step s hc hg (entered f s cert.entry addr hentry.1 hentry.2)]
    by_cases hs : matchesSize R.pv cd.data.toList = true
    · rw [ite_eq_left (hi.mp ⟨ha, hs⟩)]
      exact At.step t hc hg (load_open f t cert.load cert.common.wire addr call.key (ht.symm ▸ hs))
    · have hn : Lowering.Stage.envelopeOk R.plan.proofLayout R.cfg.numInstances cd ≠ true :=
        fun h => hs (hi.mpr h).2
      have hb' : matchesSize R.pv t.env.calldata = false := by
        rw [ht]; exact Bool.eq_false_iff.mpr hs
      rw [ite_eq_right hn, At.done t hc hg
        (load_revert f t cert.load cert.common.wire hf cert.entry addr call.key hb'),
        commit_reject (t := copied (renderOf gi art.output).pv t) s _ rfl]
  · have hn : Lowering.Stage.envelopeOk R.plan.proofLayout R.cfg.numInstances cd ≠ true :=
      fun h => ha (hi.mpr h).1
    rw [ite_eq_right hn, At.done s hc hg
      (rejectABI f s cert.entry addr (by rw [call.calldata]; exact ha))]
    rfl

theorem body_cut (p : Body) (obs : Bridge.Obs) :
    BodyRun c g p s obs ↔ At (top c g p) s [] s p obs := stmts s

theorem key_cut [DecidableEq G₂] (cert : Certified gi m art) {addr : U256} {cd : Bytes}
    (call : Call (renderOf gi art.output) addr cd s)
    (hc : c.Functional) (hg : g.Functional) (obs : Bridge.Obs) :
    Runs c g art.files.1 addr s obs ↔
      if Lowering.Stage.envelopeOk art.output.out.plan.proofLayout gi.cfg.numInstances cd then
        At (scope c g gi art addr) s (startLocals addr)
          (copied (viewOf gi art) (touchMemory s 64 32)) (afterKey gi art) obs
      else obs = rolledBack s 0x1b99e37c := by
  obtain ⟨v, hv⟩ := cert.source
  rw [Artifact.files, runs_parsed s hv.parsed, body_eq hv, body_cut, scope, tail_eq]
  exact entry_cut s cert call hc hg obs (has_fail cert.entry addr _) _

#assert_axioms At.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms At.done [propext, Classical.choice, Quot.sound] native []
#assert_axioms commit_reject [propext, Classical.choice, Quot.sound] native []
#assert_axioms entry_cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_cut [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
