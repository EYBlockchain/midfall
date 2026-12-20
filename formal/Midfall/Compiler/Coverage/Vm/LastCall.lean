import Midfall.Compiler.Coverage.Vm.LastInvocation

/-! The batched decision reaches the exact EIP-2537 query even on the rejecting branch. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM
open YulSemantics (FunEnv VEnv ExecStmt ExecStmts Step hoist)
open Midfall.Yul.Bridge (Dialect WorldEq)
open Direct (word)

variable {product : PairingProduct} {gas : ExternalGas}
  {f : FunEnv (Dialect (callsOf product) gas)}
  {V : VEnv (Dialect (callsOf product) gas)}
  {l : Final.Layout} {s t u : EvmState} {bit : Bool}

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ}
  {d : DualMSM (Fr r) G₁ G₂ Gₜ} {acc : KzgAcc (Fr r) G₁ G₂ Gₜ}
  {iw : Array Word256} {i : Nat} {b : Solidity.Bundle}
  {ms : List (Msg (Fr r) G₁)} {inst : Array (Fr r)}

theorem LastCall.frame (payload : LoweringV3.PayloadAgrees R)
    (env : EnvAgrees R.E R.vk R.pv R.params R.sG2gen)
    (holds : Eip2537.Holds (P := P) R.E.g1 ⟨R.encG2⟩ product)
    (paired : Opening.Paired R.E.g1 R.plan d.left.eval d.right.eval s u)
    (key : Final.Key R.pv s) :
    Final.input (Final.layout R.plan) u = pairingFrame
      [(R.E.g1.toEip d.right.eval, R.encG2 R.params.nG2Prepared⁻¹),
       (R.E.g1.toEip d.left.eval, R.encG2 R.params.sG2Prepared⁻¹)] := by
  have hb : bytesAt u (Final.layout R.plan).base 256 = R.encG2 R.params.nG2Prepared⁻¹ := by
    rw [env.nG2, inv_inv]
    exact paired.g2.trans (Final.key_window key holds payload.g2Base)
  have hn : bytesAt u (Final.layout R.plan).neg 256 = R.encG2 R.params.sG2Prepared⁻¹ := by
    rw [env.sG2]
    exact paired.negSG2.trans (Final.key_window key holds payload.negSG2)
  have hr : bytesAt u (Final.layout R.plan).rhs 128 = R.E.g1.toEip d.right.eval := paired.rhs
  have hl : bytesAt u (Final.layout R.plan).lhs 128 = R.E.g1.toEip d.left.eval := paired.lhs
  rw [Final.input,hr,hb,hl,hn]

theorem LastCall.read_unique {acc' : KzgAcc (Fr r) G₁ G₂ Gₜ}
    (h : Batch.Read R iw acc) (h' : Batch.Read R iw acc') : acc = acc' := by
  obtain ⟨enc,he,ha⟩ := h
  obtain ⟨enc',he',ha'⟩ := h'
  cases Option.some.inj (he.symm.trans he')
  exact Option.some.inj (ha.symm.trans ha')

/-- Evidence for the last two slices. Both the computation before the call
and the actual response are linked to the same decoded accumulator. -/
structure LastCall (R : Render r G₁ G₂ Gₜ) (iw : Array Word256)
    (d : DualMSM (Fr r) G₁ G₂ Gₜ) (f : FunEnv (Dialect (callsOf product) gas))
    (V : VEnv (Dialect (callsOf product) gas)) (s t u : EvmState) : Prop where
  world : WorldEq s u
  aligned : Batch.Aligned d
  decoded : ∃ acc, Batch.Read R iw acc ∧ Batch.Carries R t acc
  batch : ExecStmt (Dialect (callsOf product) gas) f V t
    (.block (Batch.block (Batch.layout R.plan))) V u .normal
  with_acc : ∀ acc, Batch.Read R iw acc →
    let dd := Batch.join d acc (Batch.scalar R d acc)
    Opening.Paired R.E.g1 R.plan dd.left.eval dd.right.eval s u
  framed : ∀ acc, Batch.Read R iw acc →
    let dd := Batch.join d acc (Batch.scalar R d acc)
    Final.input (Final.layout R.plan) u = pairingFrame
      [(R.E.g1.toEip dd.right.eval, R.encG2 R.params.nG2Prepared⁻¹),
       (R.E.g1.toEip dd.left.eval, R.encG2 R.params.sG2Prepared⁻¹)]
  valid : pairingValidInput (Final.input (Final.layout R.plan) u) = true
  answer : product (Final.input (Final.layout R.plan) u) = accFinalCheck R keccak256 iw d
  response : pairingOutput product (Final.input (Final.layout R.plan) u) =
    some (pairingOutputWord (accFinalCheck R keccak256 iw d))
  invocation : LastCall.Invocation (Final.layout R.plan) f V u (accFinalCheck R keccak256 iw d)
  run : ExecStmts (Dialect (callsOf product) gas) f V t (Decider.ending R) V
    (Final.terminal (Final.layout R.plan) u (accFinalCheck R keccak256 iw d)) .halt

theorem LastCall.build (v : Batch.Verified R)
    (hf : Final.Routines (Final.layout R.plan) f)
    (payload : LoweringV3.PayloadAgrees R) (env : EnvAgrees R.E R.vk R.pv R.params R.sG2gen)
    (holds : Eip2537.Holds (P := P) R.E.g1 ⟨R.encG2⟩ product) (hc : G1CodecLaws R.E.g1)
    (ha : Batch.Aligned d) (read : Batch.Read R iw acc) (keep : Batch.Carries R t acc)
    (hp : Opening.Paired R.E.g1 R.plan d.left.eval d.right.eval s t)
    (key : Final.Key R.pv s) (hh : Batch.useHash t)
    (hr : V.get "r" = some (word r)) (hs : V.get "success" = some 1) :
    ∃ u, LastCall R iw d f V s t u := by
  obtain ⟨u,he,hu⟩ := Batch.paired (f := f) ha keep hp v.batch
    (Opening.Curve.of_holds hc holds) hh hr hs
  obtain ⟨hv,hr'⟩ := Final.input_correct (d := Batch.join d acc (Batch.scalar R d acc))
    payload env holds hu key
  have answer : product (Final.input (Final.layout R.plan) u) = accFinalCheck R keccak256 iw d :=
    hr'.trans read.check.symm
  have witness := LastCall.invoke v.final hf hs hv answer
  refine ⟨u,hu.world,ha,⟨acc,read,keep⟩,he,?_,?_,hv,answer,?_,witness,?_⟩
  · intro a ra
    cases LastCall.read_unique read ra
    exact hu
  · intro a ra
    cases LastCall.read_unique read ra
    exact LastCall.frame (d := Batch.join d acc (Batch.scalar R d acc)) payload env holds hu key
  · rw [pairingOutput,ite_eq_left hv,answer]
  · rw [Decider.ending,v.body,Final.finish_eq v.pin]
    exact Step.seqCons he witness.finish

theorem LastCall.reach
    (facts : Decider.Fits gi b.base) (carried : Decider.Carried gi b i)
    (hf : Final.Routines (Final.layout b.base.output.out.plan) f)
    (hc : G1CodecLaws gi.E.g1)
    (he : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hp : Decider.Prepared (renderOf gi b.base.output) inst ms = .ok d)
    (hk : Decider.Held gi b iw t)
    (paired : Opening.Paired gi.E.g1 b.base.output.out.plan d.left.eval d.right.eval s t)
    (key : Final.Key (Solidity.viewOf gi b.base) s) (hh : Batch.useHash t)
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1) :
    ∃ u, LastCall (renderOf gi b.base.output) iw d f V s t u := by
  obtain ⟨acc,read,keep⟩ := hk i carried
  exact LastCall.build carried.batch hf facts.key facts.env he hc
    (Decider.prep_wf (renderOf gi b.base.output) keccak256 inst ms d hp) read keep paired key hh hr hon

theorem LastCall.mixed (h : LastCall R iw d f V s t u) (read : Batch.Read R iw acc) :
    let a := Batch.scalar R d acc
    Final.input (Final.layout R.plan) u = pairingFrame
      [(R.E.g1.toEip (d.right.eval * gsmul a (acc.fullyCollapse #[]).2),
        R.encG2 R.params.nG2Prepared⁻¹),
       (R.E.g1.toEip (d.left.eval * gsmul a (acc.fullyCollapse #[]).1),
        R.encG2 R.params.sG2Prepared⁻¹)] := by
  obtain ⟨hl,hr⟩ := Batch.evaluated (acc := acc) (a := Batch.scalar R d acc) h.aligned
  rw [h.framed acc read,hl,hr]

#assert_axioms LastCall.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms LastCall.read_unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms LastCall.build [propext, Classical.choice, Quot.sound] native []
#assert_axioms LastCall.reach [propext, Classical.choice, Quot.sound] native []
#assert_axioms LastCall.mixed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
