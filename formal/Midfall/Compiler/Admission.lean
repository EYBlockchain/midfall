import Midfall.Compiler.Observation

/-! The preflighted verifier reaches the transcript exactly on the
admissible envelope with valid points. Remaining scalars are checked by
the actual parser. The rollback state never changes between cuts. -/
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
open Midfall.Lowering.Stage (envelopeOk Decoded)
open Midfall.LoweringV2.Blocks.VkLoading
open Midfall.LoweringV3.VkWindow Midfall.LoweringV3.VkClean
open Midfall.Yul.Bridge (Obs)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {b : Bundle} {product : PairingProduct} {cd : Bytes} {addr : U256} {C : Context}


variable {f : FunEnv (Bridge.Dialect c g)} {s₀ t : EvmState}
  {V W : VEnv (Bridge.Dialect c g)} {p q : Body} {A : Prop}

theorem Rejects.step (hc : c.Functional) (hg : g.Functional)
    (he : ExecStmts (Bridge.Dialect c g) f V s p W t .normal)
    (h : Rejects s₀ (At f s₀ W t q)) : Rejects s₀ (At f s₀ V s (p ++ q)) := by
  obtain ⟨o, no, run⟩ := h
  exact ⟨o, no, fun obs => (At.step s hc hg he).trans (run obs)⟩

theorem Exact.step (hc : c.Functional) (hg : g.Functional)
    (he : ExecStmts (Bridge.Dialect c g) f V s p W t .normal)
    (h : Exact s₀ (At f s₀ W t q) A) : Exact s₀ (At f s₀ V s (p ++ q)) A :=
  h.congr _ (fun _ => At.step s hc hg he) Iff.rfl

def prepared (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) (s : EvmState) (retbuf : List UInt8) :=
  { copied (viewOf gi a) (touchMemory s 64 32) with returndata := retbuf }

theorem Stamped.enter (h : Stamped gi m b)
    (call : Call (renderOf gi b.base.output) addr cd s) (hg : g.Functional)
    (he : Eligible (renderOf gi b.base.output) cd) (product : PairingProduct) :
    let f := scope (callsOf product) g gi b.base addr
    ∃ retbuf, ∀ obs, At f s [] s (b.stampedProgram gi addr) obs ↔
      At f s (startLocals addr) (prepared gi b.base s retbuf) (b.next gi) obs := by
  let f := scope (callsOf product) g gi b.base addr
  let R := renderOf gi b.base.output
  let u := touchMemory s 64 32
  have hc := PointCheck.calls_functional product
  have ht : u.env.calldata = cd.data.toList := call.calldata
  have hb : cd.size < 2^256 := lt_trans call.method.2 (by decide)
  obtain ⟨ha, hs⟩ := (shape_iff h.source.load h.source.entry cd call.method.1 hb).mpr he.1
  have hm : pfxMemWord s.memory R.pv.memory.transcriptMptr = 0 :=
    (pfxMemWord_eq_zero _ _ h.source.constants.2.2.2.2.2.2.2).mpr call.memory
  have ok : PointCheck.check R.pv = true := h.suitable.2.2.2
  obtain ⟨t, hp, ht'⟩ := PointCheck.pass f (startLocals addr) ok ht hb he.2
  have hd := ht'.deployed call.key
  have hv := load_open f t h.source.load h.source.common.wire addr hd
    (by rw [ht'.env, ht]; exact hs)
  refine ⟨t.returndata, fun o => ?_⟩
  dsimp only [Bundle.stampedProgram]
  rw [At.step s hc hg (entered f s h.source.entry addr (by rw [call.calldata]; exact ha) hm),
    At.step u hc hg hp, At.step t hc hg hv, ht'.copied ok]
  rfl

theorem Stamped.reject (h : Stamped gi m b)
    (call : Call (renderOf gi b.base.output) addr cd s) (hg : g.Functional)
    (he : ¬ Eligible (renderOf gi b.base.output) cd) (product : PairingProduct) :
    let f := scope (callsOf product) g gi b.base addr
    Rejects s (At f s [] s (b.stampedProgram gi addr)) := by
  let f := scope (callsOf product) g gi b.base addr
  let R := renderOf gi b.base.output
  let u := touchMemory s 64 32
  have hc := PointCheck.calls_functional product
  have ht : u.env.calldata = cd.data.toList := call.calldata
  have hb : cd.size < 2^256 := lt_trans call.method.2 (by decide)
  have hi := shape_iff h.source.load h.source.entry cd call.method.1 hb
  have hm : pfxMemWord s.memory R.pv.memory.transcriptMptr = 0 :=
    (pfxMemWord_eq_zero _ _ h.source.constants.2.2.2.2.2.2.2).mpr call.memory
  have ok : PointCheck.check R.pv = true := h.suitable.2.2.2
  dsimp only [Bundle.stampedProgram]
  by_cases ha : pfxAbiWord cd.data.toList R.plan.proofLayout.proofEnd = 0
  · apply Rejects.step s hc hg (entered f s h.source.entry addr (by rw [call.calldata]; exact ha) hm)
    by_cases good : PointCheck.Good R.pv cd
    · obtain ⟨t, hp, ht'⟩ := PointCheck.pass f (startLocals addr) ok ht hb good
      have hs : matchesSize R.pv cd.data.toList = false :=
        Bool.eq_false_iff.mpr (fun hs => he ⟨hi.mp ⟨ha,hs⟩, good⟩)
      have hv := load_revert f t h.source.load h.source.common.wire
        (has_fail h.source.entry addr _) h.source.entry addr (ht'.deployed call.key)
        (by rw [ht'.env, ht]; exact hs)
      exact Rejects.step u hc hg hp (At.reject _ hc hg hv rfl _)
    · obtain ⟨t, hp, _⟩ := PointCheck.fail f (startLocals addr) ok ht hb good
      exact At.reject _ hc hg hp rfl _
  · exact At.reject _ hc hg
      (rejectABI f s h.source.entry addr (by rw [call.calldata]; exact ha)) rfl _

theorem Stamped.reduce (h : Stamped gi m b) (hm : Runtime.Method cd)
    (h0 : C.world.callvalue = 0) (hC : C.Matches b.base.output) (hg : g.Functional)
    {c₂ : G2Enc G₂} (holds : Eip2537.Holds (P := P) gi.E.g1 c₂ product)
    (roundtrip : gi.E.g1.eipRoundtrip)
    (continuation :
      let R := renderOf gi b.base.output
      let s := fresh C.world cd
      let f := scope (callsOf product) g gi b.base C.authorized
      Eligible R cd → ∀ retbuf, Exact s
        (At f s (startLocals C.authorized) (prepared gi b.base s retbuf) (b.next gi))
        (LeanAccepts R keccak256 cd)) :
    Exact (fresh C.world cd) (Run (callsOf product) g (b.stamped gi).1 C cd)
      (LeanAccepts (renderOf gi b.base.output) keccak256 cd) := by
  let s := fresh C.world cd
  let R := renderOf gi b.base.output
  have hc := PointCheck.calls_functional product
  have call := call_of_context h.toProtected hC hm
  have elig : LeanAccepts R keccak256 cd → Eligible R cd := accepted_eligible holds roundtrip
  by_cases hb : Bounds cd
  · apply Exact.finish s (r₁ := At (scope (callsOf product) g gi b.base C.authorized)
      s [] s (b.stampedProgram gi C.authorized)) _ (fun o =>
        (h.invoke (obs := o) hm h0 hc hg).trans (by rw [ite_eq_left hb]))
    by_cases he : Eligible R cd
    · obtain ⟨d, hd⟩ := h.enter s call hg he product
      exact (continuation he d).congr _ hd Iff.rfl
    · exact (h.reject s call hg he product).exact _ (fun hacc => he (elig hacc))
  · exact Rejects.exact s ⟨_, invalid_no _, fun o =>
      (h.invoke (obs := o) hm h0 hc hg).trans (by rw [ite_eq_right hb])⟩
      (fun hacc => hb (bounds_of_envelope (elig hacc).1 hm.2))

#assert_axioms Exact.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stamped.enter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stamped.reject [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stamped.reduce [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
