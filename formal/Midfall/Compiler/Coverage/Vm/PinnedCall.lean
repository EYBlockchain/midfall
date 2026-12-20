import Midfall.Compiler.Decider.Provenance
import Midfall.Compiler.Backend.Laws
import Midfall.Compiler.Weights.Memory

/-! A generated third file answers the exact static call from the verifier’s live operand frame. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Midfall.Yul.Bridge (Obs)
open Midfall.Yul.Bridge.Evaluator (responseOf)
open Evaluator (ports request)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ] [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {a : Decider.Build} {fuel : Nat} {C : Decider.Context}
  {pin : Evaluator.Pin} {addr : U256} {src : Bytes} {v : Source.Verifier}
  {alg : Solidity.LinearRead G₁} {s : EvmState} {es : Direct.Terms r}

namespace PinnedCall

/-- The selected fallback, its unique observable run and its unique response
on the generated caller’s exact post-weights request. The public run starts
in the real callee frame, including its calling address and copied bytes. -/
structure Evidence (gi : GenInput r G₁ G₂ Gₜ) (a : Decider.Build) (pin : Evaluator.Pin)
    (C : Decider.Context) (addr : U256) (src : Bytes) (s : EvmState) (es : Direct.Terms r)
    (ext : QuotientExternal) (q : PlannedQuotient) (resp : CallResponse) (x : Obs) : Prop where
  file : a.files.evaluator = some src
  located : C.evaluator = some addr
  pinned : Evaluator.Pinned pin s.env addr
  separate : Evaluator.Separate addr
  emitted : Evaluator.render a.out = some src
  certified : Evaluator.Certificate 1024 gi.vk a.out a.bundle.reads a.bundle.pieces ext src q
  gas : Backend.gas.Gas s (-1)
  call : ∀ r', (Decider.sourceCalls Backend.product a.files C).Call
    (request (ports a.out.out.plan ext) s addr (-1)) s r' ↔ r' = resp
  publicRun : ∀ y, Evaluator.PublicRun (Decider.sourceCalls Backend.product a.files C)
    Backend.gas src (Evaluator.fresh C.world (C.layout addr) addr s
      (request (ports a.out.out.plan ext) s addr (-1))) y ↔ y = x
  observed : resp = responseOf s x.state
  halted : x.outcome = .halt
  returned : x.state.halted = some (.ret,resp.returndata)
  unchanged : x.worldUnchanged (Evaluator.fresh C.world (C.layout addr) addr s
    (request (ports a.out.out.plan ext) s addr (-1)))
  success : resp.success = true
  answer : Evaluator.Answer a.out.out.plan (Weights.memory s) es ext resp.returndata
  world : resp.world = CallWorld.ofState s

end PinnedCall

def PinnedCall (gi : GenInput r G₁ G₂ Gₜ) (a : Decider.Build) (pin : Evaluator.Pin)
    (C : Decider.Context) (addr : U256) (src : Bytes) (s : EvmState) (es : Direct.Terms r) : Prop :=
  ∃ ext q resp x, PinnedCall.Evidence gi a pin C addr src s es ext q resp x

theorem PinnedCall.reach (h : Decider.Built fuel gi (.external pin) a v)
    (he : a.files.evaluator = some src)
    (ho : Decider.Operands gi a.bundle (Weights.memory s) s alg)
    (hn : a.bundle.native gi (Weights.memory s) = .ok es)
    (hp : Evaluator.Pinned pin s.env addr) (hw : C.evaluator = some addr)
    (hs : Evaluator.Separate addr) : PinnedCall gi a pin C addr src s es := by
  have hc := h.callee
  rw [he] at hc
  obtain ⟨ext,q,_,emit,cert,_⟩ := hc
  let req := request (ports a.out.out.plan ext) s addr (-1)
  let t := Evaluator.fresh C.world (C.layout addr) addr s req
  let c := Decider.sourceCalls Backend.product a.files C
  have bound : Evaluator.BoundAt c C.world (C.layout addr) addr pin src := by
    unfold c
    rw [Decider.sourceCalls,he,hw]
    exact Evaluator.calls_bound _ _ _ _ _ hs
  obtain ⟨x,run,verdict⟩ := cert.safe.publicRun cert.source t
  have free : Evaluator.free t ≤ (ports a.out.out.plan ext).output := by
    unfold t
    rw [Evaluator.fresh_free]
    exact cert.safe.fit.1
  obtain ⟨bs,stop,answer⟩ := cert.answer h.engine.structured ho.weights hn ho.live
    (t := t) rfl free (verdict.evaluated rfl)
  let resp : CallResponse := ⟨true,bs,CallWorld.ofState s⟩
  have observed : resp = responseOf s x.state := by rw [responseOf,stop]
  refine ⟨ext,q,resp,x,he,hw,hp,hs,emit,cert,Backend.available s,?_,run c Backend.gas,
    observed,verdict.halted,stop,verdict.unchanged,rfl,answer,rfl⟩
  intro r'
  rw [bound req s r' rfl rfl hp,cert.toShell.static_iff c Backend.gas rfl]
  constructor
  · rintro ⟨y,hy,hr⟩
    rw [(run _ _ _).mp hy] at hr
    exact hr.trans observed.symm
  · rintro rfl
    exact ⟨_,(run _ _ _).mpr rfl,observed⟩

#assert_axioms PinnedCall.reach [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
