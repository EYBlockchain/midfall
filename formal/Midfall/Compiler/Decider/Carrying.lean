import Midfall.Compiler.Decider.Parsing

/-! Run the optional accumulator guard before transcript parsing on arbitrary calls. -/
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
open Midfall.Lowering.Stage (Decoded SnapXcript)
variable {iw : Array Word256} {ms : List (Msg (Fr r) G₁)} {inst : Array (Fr r)}
  {t₁ t₂ t₃ : Transcript} {x : SnapXcript r G₁}
  {qs : Array (VerifierQuery (Fr r) G₁)} {e : Fault} {i : Nat}
open Solidity (At Exact top)
open Midfall.Yul.Bridge (WorldEq Obs)
variable {s₀ w before : EvmState} {product : PairingProduct} {whole body : Body}
variable {addr : U256} {qe : Option U256}

def carryCode (R : Render r G₁ G₂ Gₜ) : Body :=
  if R.cfg.accumulator.isSome then Accumulator.guardCode else []

def afterKey (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (z : Variant) : Body :=
  carryCode (renderOf gi b.base.output) ++ parsing gi b z

omit [DecidableEq G₂] in
theorem bad_accumulator (ha : Carried gi b i)
    (off : Accumulator.decoder (G₂ := G₂) (Gₜ := Gₜ) i gi.E.g1 (words gi b cd) = none) :
    ¬ Raw gi b.base.output cd := by
  intro ok
  have ⟨ms,iw,inst,hd,hi,_⟩ := ok
  have d : Decoded (renderOf gi b.base.output) cd ms iw inst := ⟨hd,hi⟩
  have eq : iw = words gi b cd := Accumulator.decoded hd
  exact malformed ha d (eq.symm ▸ off) ok

theorem after_key (h : Engine fuel gi target b z) (st : Stages fuel gi b)
    (net : Network product c gas) (hf : Routines gi b (top (callsOf product) gas whole))
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1)
    (he : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (ok : readCheck fuel (renderOf gi b.base.output) = true)
    (load : Loaded (renderOf gi b.base.output) cd s₀ s)
    (hh : Batch.useHash s₀)
    (avail : Available b z (top c gas whole) (locals addr qe) s₀) :
    Exact s₀ (At (top c gas whole) s₀ (live addr qe) s (afterKey gi b z))
      (Raw gi b.base.output cd) := by
  let R := renderOf gi b.base.output
  have hs : Batch.useHash s := by rw [Batch.useHash,load.env]; exact hh
  rcases st.last with ⟨plain,_⟩|⟨i,ha⟩
  · have hn : R.cfg.accumulator = none := plain
    have hv : Held gi b (words gi b cd) s := by
      intro j hj
      cases plain.symm.trans hj.encoding
    have step := parse h st net hf hc he ok ⟨load.calldata,hs⟩ load.key load.eligible hv
      load.world (avail.next load.env rfl)
    have hstart : entered R addr qe = live addr qe := by rw [entered,hn]; rfl
    have hnil : carryCode R = [] := by rw [carryCode,hn]; rfl
    rw [hstart] at step
    rw [afterKey,hnil,List.nil_append]
    exact step
  · have hin : Accumulator.Raw R.plan i s (words gi b cd) :=
      Accumulator.raw load.calldata ha.length.symm R.plan
    have x := Accumulator.execute ha.decode (hf.carried i ha) hf.parser.fail hc.toG1CodecLaws he
      (live_r addr qe) (live_success addr qe) hin
    have hp : R.cfg.accumulator.isSome = true := by
      change gi.cfg.accumulator.isSome = true
      rw [ha.encoding]; rfl
    have hguard : carryCode R = Accumulator.guardCode := by rw [carryCode,hp,ite_eq_left rfl]
    rw [afterKey,hguard]
    rw [ha.decode.body] at x
    rcases x with ⟨off,W,t,bs,run,halt⟩ | ⟨acc,t,decoded,run,F,stored⟩
    · exact (At.reject _ net.calls net.gasFn (net.run run) halt _).exact _
        (bad_accumulator ha off)
    · have kept : Held gi b (words gi b cd) t := by
        intro _ _
        refine ⟨acc,⟨_,ha.encoding,decoded⟩,?_,stored.left,stored.right⟩
        exact (F.digest ha.decode.layout st.middle.layout.keySize).trans load.digest
      have ht : Batch.useHash t := by rw [Batch.useHash,F.env]; exact hs
      have key : Parser.Key R.plan t := (F.key ha.decode.layout).trans load.key
      have step := parse h st net hf hc he ok
        ⟨by rw [F.env,load.calldata],ht⟩ key load.eligible kept (load.world.trans F.world)
        (avail.next (F.env.trans load.env) rfl)
      have hstart : entered R addr qe = Accumulator.after (c := c) (gas := gas) (live addr qe) :=
        by rw [entered,hp]; rfl
      rw [hstart] at step
      exact Exact.step _ net.calls net.gasFn (net.run run) step

#assert_axioms bad_accumulator [propext, Classical.choice, Quot.sound] native []
#assert_axioms after_key [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
