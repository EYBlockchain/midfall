import Midfall.Compiler.Assembly

/-! The public ABI of the accepted Solidity fragment. A verifier call
either fails dispatch or executes both lexical assembly blocks. Normal
fallthrough would encode the default bool value, so proving successful
verification requires an actual RETURN of one. -/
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

open Midfall.Yul.Bridge (Obs)
open Midfall.Lowering.Stage

def finish (o : Obs) : Obs :=
  if o.outcome = .normal then returns o.state 0 else o

def Invoke (c : ExternalCalls) (g : ExternalGas) (v : Verifier)
    (C : Context) (cd : Bytes) (obs : Obs) : Prop :=
  let st := fresh C.world cd
  match dispatch C.world.callvalue cd with
  | .reject => obs = invalid st
  | .buildId => obs = returns st (word v.head.buildId)
  | .authorized => obs = returns st C.authorized
  | .verify => ∃ x, Assembly c g v C.authorized st x ∧ obs = finish x

def Run (c : ExternalCalls) (g : ExternalGas) (src : Bytes) (C : Context) (cd : Bytes)
    (obs : Obs) : Prop :=
  ∃ v, Source.verifier src = some v ∧ Invoke c g v C cd obs

theorem run_parsed {src : Bytes} {v : Verifier} (hv : Source.verifier src = some v)
    (C : Context) (cd : Bytes) (o : Obs) :
    Run c g src C cd o ↔ Invoke c g v C cd o := by
  simp only [Run, hv, Option.some.injEq, exists_eq_left']

theorem finish_halt {o : Obs} (h : o.outcome = .halt) : finish o = o := by
  rw [finish, h, ite_eq_right (by decide)]

variable {C : Context} {cd : Bytes} {obs : Obs}

theorem getters {src : Bytes} {v : Verifier} (hv : Source.verifier src = some v)
    (h0 : C.world.callvalue = 0) :
    ((bytesTake cd 0 4 = some buildSelector) →
      (Run c g src C cd obs ↔ obs = returns (fresh C.world cd) (word v.head.buildId))) ∧
    ((bytesTake cd 0 4 = some authorizedSelector) →
      (Run c g src C cd obs ↔ obs = returns (fresh C.world cd) C.authorized)) := by
  rw [run_parsed hv]
  constructor
  · intro h
    have hd : dispatch C.world.callvalue cd = .buildId := by
      rw [h0, dispatch, h]
      rfl
    simp only [Invoke, hd]
  · intro h
    have hd : dispatch C.world.callvalue cd = .authorized := by
      rw [h0, dispatch, h]
      rfl
    simp only [Invoke, hd]

theorem nonpayable {src : Bytes} {v : Verifier} (hv : Source.verifier src = some v)
    (hn : C.world.callvalue ≠ 0) :
    Run c g src C cd obs ↔ obs = invalid (fresh C.world cd) := by
  rw [run_parsed hv]
  have hd : dispatch C.world.callvalue cd = .reject := by
    unfold dispatch
    dsimp only
    exact ite_eq_left hn
  simp only [Invoke, hd]

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {b : Bundle}

theorem guarded_invoke (h : Protected gi m b) (hm : Runtime.Method cd)
    (h0 : C.world.callvalue = 0) (hc : c.Functional) (hg : g.Functional) :
    Run c g b.files.1 C cd obs ↔
      if Bounds cd then ∃ o, Runs c g b.files.1 C.authorized (fresh C.world cd) o ∧ obs = finish o
      else obs = invalid (fresh C.world cd) := by
  obtain ⟨v, hv, hp, hf, _⟩ := h.parsed
  have hi := front_guard h.source.entry (v := v) hf hp.2.2.2.2.1
  rw [run_parsed hv, Invoke, h0, dispatch_method hm]
  by_cases hd : Bounds cd
  · simp only [ite_eq_left hd, fused _ hi _ _ hc hg, runs_parsed _ hv]
  · simp only [ite_eq_right hd]

def wrongShape (C : Context) (cd : Bytes) : Obs :=
  let s := fresh C.world cd
  if Bounds cd then rolledBack s 0x1b99e37c else invalid s

theorem wrongShape_no : No (fresh C.world cd) (wrongShape C cd) := by
  unfold wrongShape
  dsimp only
  split
  · exact rolled_no ..
  · exact invalid_no ..

def loaded (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) (C : Context) (cd : Bytes) :=
  copied (viewOf gi a) (touchMemory (fresh C.world cd) 64 32)

theorem through_key (h : Protected gi m b) (hm : Runtime.Method cd)
    (h0 : C.world.callvalue = 0) (hC : C.Matches b.base.output)
    (hc : c.Functional) (hg : g.Functional) :
    Run c g b.files.1 C cd obs ↔
      if envelopeOk b.base.output.out.plan.proofLayout gi.cfg.numInstances cd then
        ∃ o, At (scope c g gi b.base C.authorized) (fresh C.world cd) (startLocals C.authorized)
            (loaded gi b.base C cd) (b.next gi) o ∧ obs = finish o
      else obs = wrongShape C cd := by
  rw [guarded_invoke h hm h0 hc hg]
  have hcut := guarded_key_cut _ h (call_of_context h hC hm) hc hg
  by_cases he : envelopeOk b.base.output.out.plan.proofLayout gi.cfg.numInstances cd = true
  · have hs := bounds_of_envelope he hm.2
    simp only [hcut, ite_eq_left he, ite_eq_left hs, loaded]
  · by_cases hs : Bounds cd
    · simp only [wrongShape, hcut, ite_eq_right he, ite_eq_left hs, exists_eq_left]
      rfl
    · simp only [wrongShape, ite_eq_right he, ite_eq_right hs]

theorem invalid_shape (h : Protected gi m b) (hm : Runtime.Method cd)
    (h0 : C.world.callvalue = 0) (hC : C.Matches b.base.output)
    (hc : c.Functional) (hg : g.Functional)
    (he : envelopeOk b.base.output.out.plan.proofLayout gi.cfg.numInstances cd = false) :
    (∃ o, Run c g b.files.1 C cd o) ∧
      ∀ o, Run c g b.files.1 C cd o → No (fresh C.world cd) o := by
  simp only [through_key h hm h0 hC hc hg, he, Bool.false_eq_true, ite_false]
  exact ⟨⟨_,rfl⟩, fun _ e => e.symm ▸ wrongShape_no⟩

#assert_axioms getters [propext, Classical.choice, Quot.sound] native []
#assert_axioms nonpayable [propext, Classical.choice, Quot.sound] native []
#assert_axioms guarded_invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms through_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms invalid_shape [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
