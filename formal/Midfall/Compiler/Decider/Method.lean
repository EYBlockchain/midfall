import Midfall.Compiler.Decider.Compile

/-! Execute the original named assembly blocks of verifyProof in their lexical scopes. -/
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

open Solidity (Bundle viewOf At Exact top front mainBlock fresh Yes No invalid returns)
open YulSemantics (FunEnv VEnv ExecStmts Outcome)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Source (Body Verifier)
variable [DecidableEq G₂] {b : Bundle} {fuel : Nat} {target : Target} {z : Variant}
  {files : Files} {job : Build} {v : Verifier} {addr : U256} {qe : Option U256}
  {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {s t : EvmState} {W : ExecEnv} {o : Obs} {p : Shell.Pin}

/-- Two separate Yul scopes. The inputs to the second are precisely the
address locals initialized by the surrounding Solidity method. -/
def assembly (c : ExternalCalls) (gas : ExternalGas) (v : Verifier)
    (addr : U256) (qe : Option U256) (s : EvmState) (o : Obs) : Prop :=
  ∃ W t r, Scope.Lookup.statements c gas v.head.constants [] s v.first W t r ∧
    if r = .normal then
      Scope.Lookup.committed c gas v.head.constants s (locals addr qe) t v.second o
    else o = ⟨committedState s t,r⟩

def sequence (c : ExternalCalls) (gas : ExternalGas) (first second : Body)
    (addr : U256) (qe : Option U256) (s : EvmState) (o : Obs) : Prop :=
  ∃ W t r, ExecStmts (Dialect c gas) (top c gas first) [] s first W t r ∧
    if r = .normal then At (top c gas second) s (locals addr qe) t second o
    else o = ⟨committedState s t,r⟩

omit [DecidableEq G₂] in
theorem sequence_iff (h : Inspected fuel gi b z files v) :
    assembly c gas v addr qe s o ↔
      sequence c gas (abi (renderOf gi b.base.output)) (program gi b z) addr qe s o := by
  rw [← h.first,← h.second]
  simp only [assembly,sequence,h.shell.first.statements,h.shell.second.committed]
  rfl

variable {first second : Body} {U : VEnv (Dialect c gas)}

theorem seq_normal (hc : c.Functional) (hg : gas.Functional)
    (he : ExecStmts (Dialect c gas) (top c gas first) [] s first U t .normal) :
    sequence c gas first second addr qe s o ↔
      At (top c gas second) s (locals addr qe) t second o := by
  constructor
  · rintro ⟨_,_,_,h,hx⟩
    obtain ⟨_,rfl,rfl⟩ := ExecStmts.det (Bridge.dialect_deterministic hc hg) h he
    exact hx
  · exact fun h => ⟨_,_,_,he,h⟩

theorem seq_halt (hc : c.Functional) (hg : gas.Functional)
    (he : ExecStmts (Dialect c gas) (top c gas first) [] s first U t .halt) :
    sequence c gas first second addr qe s o ↔ o = ⟨committedState s t,.halt⟩ := by
  constructor
  · rintro ⟨_,_,_,h,hx⟩
    obtain ⟨_,rfl,rfl⟩ := ExecStmts.det (Bridge.dialect_deterministic hc hg) h he
    exact hx
  · exact fun h => ⟨_,_,_,he,h⟩

omit [DecidableEq G₂] in
theorem Fits.keyFacts (h : Fits gi b.base) :
    Accumulator.KeyFacts (renderOf gi b.base.output) b.base.extra :=
  ⟨h.constants,h.positions,h.key,h.env.domainN.2,h.wire⟩

theorem method (h : Built fuel gi target job v)
    (net : Network product c gas)
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1)
    (he : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (call : Solidity.Call (job.render gi) addr cd s) (hh : Batch.useHash s)
    (avail : Available job.bundle job.variant (top c gas (mainBlock v)) (locals addr qe) s) :
    Exact s (assembly c gas v addr qe s) (Raw gi job.out cd) := by
  let R := job.render gi
  let main := program gi job.bundle job.variant
  have hr := routines_ok (c := callsOf product) (gas := gas) h.source.routines
  rw [h.source.second] at hr avail
  apply Exact.congr s _ (fun _ => sequence_iff h.source) Iff.rfl
  rcases Decider.prefix (top (callsOf product) gas (abi R)) (top (callsOf product) gas main)
      h.source.decls hr.parser.fail h.engine.toFits.keyFacts h.source.points hc.toG1CodecLaws he
      call.method call.calldata call.key call.memory qe with
    ⟨⟨U,t,bs,halt,rev⟩,off⟩|⟨first,rest⟩
  · exact ⟨_,fun _ => seq_halt net.calls net.gasFn (net.run halt),
      .inr ⟨off,Solidity.revert_no _ _ rev⟩⟩
  apply Exact.congr s _ (fun _ => seq_normal net.calls net.gasFn (net.run first)) Iff.rfl
  rcases rest with ⟨⟨U,t,bs,halt,rev⟩,off⟩|⟨t,run,load⟩
  · exact (At.reject _ net.calls net.gasFn (net.run halt) rev _).exact _ off
  exact Exact.step _ net.calls net.gasFn (net.run run)
    (after_key h.engine h.stages net hr hc he h.parser load hh avail)

#assert_axioms sequence_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms seq_normal [propext, Classical.choice, Quot.sound] native []
#assert_axioms seq_halt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Fits.keyFacts [propext, Classical.choice, Quot.sound] native []
#assert_axioms method [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
