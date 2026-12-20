import Midfall.Compiler.Decider.Finish

/-! An explicit successful call to precompile 15, with the exact input and output buffers on both Boolean branches. -/

set_option autoImplicit false
set_option maxHeartbeats 215000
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

namespace LastCall

def request (l : Final.Layout) (u : EvmState) : YulSemantics.EVM.CallRequest :=
  ⟨.staticcall,word pairingTwoPairGasScheduled,15,0,(Final.input l u).data.toList⟩

def reply (l : Final.Layout) (u : EvmState) (bit : Bool) : CallResponse :=
  Opening.response (Final.prepared l u) (pairingOutputWord bit)

theorem honest {q : YulSemantics.EVM.CallRequest} {x : Bytes} {b : Bool}
    (ht : q.target = 15) (hw : ByteArray.mk q.input.toArray = x)
    (hv : pairingValidInput x = true)
    (hr : pairingOutput product x = some (pairingOutputWord b)) :
    (callsOf product).Call q s (Opening.response s (pairingOutputWord b)) := by
  apply Opening.honest_call (Final.picks product) ht
  · rw [show (Yul.pairingRelation product).validInput = pairingValidInput by rfl,hw,hv]
  · rw [show (Yul.pairingRelation product).output = pairingOutput product by rfl,hw,hr]

theorem call_iff (hv : pairingValidInput (Final.input l u) = true)
    (hr : pairingOutput product (Final.input l u) = some (pairingOutputWord bit))
    (resp : CallResponse) :
    (callsOf product).Call (request l u) (Final.prepared l u) resp ↔
      resp = reply l u bit := by
  have hw : ByteArray.mk (request l u).input.toArray = Final.input l u := by
    simp only [request,Array.toArray_toList]
  have hc : (callsOf product).Call (request l u) (Final.prepared l u) (reply l u bit) := by
    exact honest (q := request l u) rfl hw hv hr
  exact ⟨fun h => callsOf_functional product _ _ _ _ h hc,fun e => e.symm ▸ hc⟩

theorem do_static (fit : l.Fits) (hv : pairingValidInput (Final.input l u) = true)
    (ha : product (Final.input l u) = bit) :
    (Dialect (callsOf product) gas).Builtin .staticcall
      [word pairingTwoPairGasScheduled,15,word l.scratch,768,word l.scratch,32]
      (Final.prepared l u) (.ok [1] (Final.answered l (Final.prepared l u) bit)) := by
  have good : pairingValidInput (bytesAt (Final.prepared l u) l.scratch 768) = true := by
    rw [Final.prepared_input fit,hv]
  have h := Final.honest (gas := gas) (product := product) fit good
  rw [Final.prepared_input fit,ha] at h
  exact h

def localScope (l : Final.Layout) (f : FunEnv (Dialect (callsOf product) gas)) :=
  hoist (Dialect (callsOf product) gas) (Final.helper l) :: f

/-- All four memory copies precede this STATICCALL. On a false pairing
equation the call itself succeeds and returns a full zero word. The
subsequent Yul answer check is what causes the rollback. -/
structure Invocation (l : Final.Layout) (f : FunEnv (Dialect (callsOf product) gas))
    (V : VEnv (Dialect (callsOf product) gas)) (u : EvmState) (bit : Bool) : Prop where
  routines : Final.Routines l f
  init : ExecStmts (Dialect (callsOf product) gas) (localScope l f) (Final.params l 0)
    u (Final.init l) (Final.locals l 1) u .normal
  moves : ExecStmts (Dialect (callsOf product) gas) (localScope l f) (Final.locals l 1)
    u (Final.moves l) (Final.locals l 1) (Final.prepared l u) .normal
  copied : bytesAt (Final.prepared l u) l.scratch 768 = Final.input l u
  width : (Final.input l u).size = 768
  call : ∀ resp, (callsOf product).Call (request l u) (Final.prepared l u) resp ↔
    resp = reply l u bit
  builtin : (Dialect (callsOf product) gas).Builtin .staticcall
    [word pairingTwoPairGasScheduled,15,word l.scratch,768,word l.scratch,32]
    (Final.prepared l u) (.ok [1] (Final.answered l (Final.prepared l u) bit))
  invoke : ExecStmt (Dialect (callsOf product) gas) (localScope l f) (Final.locals l 1)
    (Final.prepared l u) (.assign ["ret"] Final.static) (Final.locals l 1)
    (Final.answered l (Final.prepared l u) bit) .normal
  bytes : (Final.answered l (Final.prepared l u) bit).returndata = (pairingOutputWord bit).data.toList
  size : (Final.answered l (Final.prepared l u) bit).returndata.length = 32
  result : loadWord (Final.answered l (Final.prepared l u) bit).memory l.scratch = b2w bit
  tail : ExecStmts (Dialect (callsOf product) gas) (localScope l f) (Final.locals l 1)
    (Final.answered l (Final.prepared l u) bit) Final.tail (Final.locals l (b2w bit))
    (Final.result l u bit) (Final.outcome bit)
  helper : ExecStmt (Dialect (callsOf product) gas) f (Final.params l 0) u
    (.block (Final.helper l)) (Final.params l (b2w bit)) (Final.result l u bit) (Final.outcome bit)
  finish : ExecStmts (Dialect (callsOf product) gas) f V u (Final.pairing l ++ Final.finish l) V
    (Final.terminal l u bit) .halt

theorem invoke (fit : l.Fits) (hf : Final.Routines l f)
    (hs : V.get "success" = some 1)
    (hv : pairingValidInput (Final.input l u) = true) (ha : product (Final.input l u) = bit) :
    Invocation l f V u bit := by
  have ho : pairingOutput product (Final.input l u) = some (pairingOutputWord bit) := by
    rw [pairingOutput,ite_eq_left hv,ha]
  refine ⟨hf,Final.run_init _ _ _,Final.run_moves _ _ fit,Final.prepared_input fit _,?_,
    call_iff hv ho,do_static fit hv ha,Final.run_static _ fit hv ha,rfl,
    Final.answered_len _ _ _,Final.answered_word _ _ _,Final.run_tail fit (hf.fail.push rfl) _ _,
    Final.run_helper fit hf.fail hv ha,Final.run_terminal fit hf hs hv ha⟩
  rw [← Final.prepared_input fit]
  exact Opening.bytesAt_size ..

end LastCall

#assert_axioms LastCall.honest [propext, Classical.choice, Quot.sound] native []
#assert_axioms LastCall.call_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms LastCall.do_static [propext, Classical.choice, Quot.sound] native []
#assert_axioms LastCall.invoke [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
