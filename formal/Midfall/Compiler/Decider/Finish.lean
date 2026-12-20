import Midfall.Compiler.Decider.Classify
import Midfall.Compiler.Final.Certificate

/-! One terminal decision for plain and carried openings. -/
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
variable {m : Mode} {a : Artifact} {b : Bundle} {fuel : Nat}
open YulSemantics (FunEnv VEnv ExecStmts)
open Midfall.Yul.Bridge (Dialect)
open Direct (heap word)
open Vm.Execution (Live ySlot native_result nativeRows specialize)
open Direct.Structured (guardBody guard_pass guard_fail Setup)
variable {gas : ExternalGas} {s t : EvmState}
  {product : PairingProduct}
  {f : FunEnv (Dialect (callsOf product) gas)} {V : VEnv (Dialect (callsOf product) gas)}
  {M : Vm.Memory}
  {alg : Solidity.LinearRead G₁} {es : Direct.Terms r}
open Source (Body)
variable {target : Target} {z : Variant} {p : Evaluator.Pin}
  {ext : Midfall.Generator.QuotientExternal} {src : Bytes}
open Midfall.Lowering.Stage (Decoded SnapXcript)
variable {iw : Array Word256} {ms : List (Msg (Fr r) G₁)} {inst : Array (Fr r)}
  {t₁ t₂ t₃ : Transcript} {x : SnapXcript r G₁}
  {qs : Array (VerifierQuery (Fr r) G₁)} {e : Fault} {i : Nat}
open Midfall.Yul.Bridge (WorldEq)
open Solidity (At Exact)
variable {s₀ w before : EvmState}

/-- If the request carries an accumulator, it was decoded from precisely
these instance words. Both collapsed points and the batch digest are live. -/
def Held (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (iw : Array Word256) (s : EvmState) : Prop :=
  ∀ i, Carried gi b i → ∃ acc,
    Batch.Read (renderOf gi b.base.output) iw acc ∧
    Batch.Carries (renderOf gi b.base.output) s acc

theorem Held.after (h : Held gi b iw s)
    (hf : ∀ i, Carried gi b i → Accumulator.Carry b.base.output.out.plan s t) :
    Held gi b iw t := by
  intro i hi
  obtain ⟨acc,hr,hd,hl,hw⟩ := h i hi
  have F := hf i hi
  exact ⟨acc,hr,F.digest.trans hd,F.left.trans hl,F.right.trans hw⟩

def ending (R : Render r G₁ G₂ Gₜ) := R.slice .finalPairing ++ R.slice .traceReturn

/-- Execute the ordinary pairing and the batched pairing against the same
definition of the native final decision. -/
theorem last_run
    (facts : Fits gi b.base) (hl : Last gi b)
    (hf : Final.Routines (Final.layout b.base.output.out.plan) f)
    (hc : G1CodecLaws gi.E.g1)
    (he : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hp : Prepared (renderOf gi b.base.output) inst ms = .ok d)
    (hk : Held gi b iw t)
    (paired : Opening.Paired gi.E.g1 b.base.output.out.plan d.left.eval d.right.eval s t)
    (key : Final.Key (viewOf gi b.base) s) (hh : Batch.useHash t)
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1) :
    let R := renderOf gi b.base.output
    ∃ u, WorldEq s u ∧ ExecStmts (Dialect (callsOf product) gas) f V t (ending R) V
      (Final.terminal (Final.layout R.plan) u (accFinalCheck R keccak256 iw d)) .halt := by
  let R := renderOf gi b.base.output
  rcases hl with ⟨plain,h⟩ | ⟨i,carried⟩
  · have hn : R.cfg.accumulator = none := plain
    obtain ⟨fit,pin⟩ := (Final.check_iff _).mp h
    have pin' : Final.Pinned (Final.layout R.plan) R.consts := pin
    obtain ⟨valid,answer⟩ := Final.input_correct (d := d) facts.key facts.env he paired key
    refine ⟨t,paired.world,?_⟩
    change ExecStmts _ f V t (ending R) V
      (Final.terminal (Final.layout R.plan) t (accFinalCheck R keccak256 iw d)) .halt
    rw [ending,accFinalCheck,hn,Final.pairing_eq pin' hn,Final.finish_eq pin']
    exact Final.run_terminal fit hf hon valid answer
  · obtain ⟨acc,read,keep⟩ := hk i carried
    exact carried.batch.halt hf facts.key facts.env he hc
      (prep_wf R keccak256 inst ms d hp) read keep paired key hh hr hon

theorem last_exact
    (facts : Fits gi b.base) (hl : Last gi b)
    (hf : Final.Routines (Final.layout b.base.output.out.plan) f)
    (hc : G1CodecLaws gi.E.g1)
    (he : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hd : Decoded (renderOf gi b.base.output) cd ms iw inst)
    (hp : Prepared (renderOf gi b.base.output) inst ms = .ok d)
    (hk : Held gi b iw t)
    (paired : Opening.Paired gi.E.g1 b.base.output.out.plan d.left.eval d.right.eval s t)
    (key : Final.Key (viewOf gi b.base) s) (hh : Batch.useHash t)
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (world : WorldEq s₀ s) (hg : gas.Functional) :
    Exact s₀ (At f s₀ V t (ending (renderOf gi b.base.output))) (Raw gi b.base.output cd) := by
  let R := renderOf gi b.base.output
  obtain ⟨u,hu,run⟩ := last_run facts hl hf hc he hp hk paired key hh hr hon
  let bit := accFinalCheck R keccak256 iw d
  refine ⟨Final.observed s₀ (Final.layout R.plan) u bit,?_,?_⟩
  · intro obs
    have step := At.done (q := []) (obs := obs) (s₀ := s₀) t
      (LoweringV3.callsOf_functional product) hg run
    rw [List.append_nil] at step
    exact step
  · have h := Final.observations (world.trans hu) (Final.layout R.plan) bit
    rw [raw_iff hd hp]
    by_cases ok : bit = true
    · exact Or.inl ⟨ok,h.1.mpr ok⟩
    · exact Or.inr ⟨ok,h.2.mpr (Bool.eq_false_iff.mpr ok)⟩

#assert_axioms Held.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms last_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms last_exact [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
