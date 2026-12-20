import Midfall.Compiler.Quotient
import Midfall.Compiler.Invoke

/-! Check the actual source after adding preflight validation of all raw
point encodings. The comparison at address zero lifts to every immutable
address by separating the two assembly blocks. No instruction of the
second block is supplied by the caller. -/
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

open YulSemantics
open Direct.Structured (guardBody guardText)
open Midfall.Lowering.Stage (envelopeOk)
open Midfall.Yul.Bridge (Obs)
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {b : Bundle} {fuel : Nat}

def Bundle.stamped (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Bytes × Bytes :=
  let m := b.base.output.out.model
  let p := partsOf m
  let preflight := Direct.indent (PointCheck.lines (viewOf gi b.base)) ++ "\n"
  let parts := { p with
    vkLoading := preflight ++ p.vkLoading
    lagrange := Weights.repairFor m.numInstances m.numNegLagranges p.lagrange ++ Direct.indent (guardText b.pieces) ++ "\n" }
  ((renderHalo2Verifier (rootCtxOfVerifier m) parts).toUTF8, b.base.files.2)

def Bundle.stampedMain (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Body :=
  let pv := viewOf gi b.base
  mainGuardBlock ++ routines pv ++ mainLocals ++ PointCheck.body pv ++
    emitVkLoading pv ++ emitTranscriptParser pv ++ Weights.emit pv ++
    guardBody b.pieces ++ numerator b.base ++ emitQuotientLin pv ++ remainder pv

def Bundle.stampedProgram (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (addr : U256) : Body :=
  let R := renderOf gi b.base.output
  R.preBlock addr ++ (PointCheck.body R.pv ++ (R.slice .vkLoading ++ b.next gi))

def Bundle.matchesStamp (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (src : Bytes) : Bool :=
  match Source.verifier src with
  | none => false
  | some v => Source.compare b.base.output (b.stampedMain gi) v &&
      SyntaxEq.stmtsBeq (v.body 0) (b.stampedProgram gi 0)

def verifyStamp (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Bool :=
  decide (Slots b.base.output) && b.matchesStamp gi (b.stamped gi).1

def stamp (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (relative : Bool := false) : Option Bundle :=
  (guarded fuel gi m relative).filter (verifyStamp gi)

def stampPair (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) : Option (Bundle × Bundle) :=
  (guardedPair fuel gi).filter fun p => verifyStamp gi p.1 && verifyStamp gi p.2

structure Stamped (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (b : Bundle) : Prop
    extends Protected gi m b where
  slots : Slots b.base.output
  emitted : ∃ v, Source.verifier (b.stamped gi).1 = some v ∧ Source.pins b.base.output v ∧
    v.first = abiGuardBlock b.base.output.out.model ∧ v.second = b.stampedMain gi ∧
      ∀ addr, v.body addr = b.stampedProgram gi addr

omit [DecidableEq G₂] in
private theorem readStamp {src : Bytes} (he : b.matchesStamp gi src = true) :
    ∃ v, Source.verifier src = some v ∧ Source.pins b.base.output v ∧
      v.first = abiGuardBlock b.base.output.out.model ∧ v.second = b.stampedMain gi ∧
        v.body 0 = b.stampedProgram gi 0 := by
  unfold Bundle.matchesStamp at he
  split at he
  · cases he
  · rename_i v hp
    simp only [Source.compare, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨⟨pins, first⟩, second⟩, body⟩ := he
    exact ⟨v, hp, pins, SyntaxEq.stmtsBeq_eq _ _ first, SyntaxEq.stmtsBeq_eq _ _ second,
      SyntaxEq.stmtsBeq_eq _ _ body⟩

theorem stamp_ok (h : Protected gi m b) (check : verifyStamp gi b = true) : Stamped gi m b := by
  obtain ⟨hs, he⟩ := (Bool.and_eq_true _ _).mp check
  obtain ⟨v, hp, pins, hf, hsnd, hb⟩ := readStamp he
  refine ⟨h, of_decide_eq_true hs, v, hp, pins, hf, hsnd, ?_⟩
  · have hi := front_guard h.source.entry (v := v) hf pins.2.2.2.2.1
    intro addr
    dsimp only [Bundle.stampedProgram] at hb ⊢
    rw [hi.fuse, hi.1, preBlock_of_facts h.source.entry] at hb ⊢
    simp only [firstBlock, pfxHead, bindVk, List.cons_append, List.nil_append,
      List.cons.injEq, true_and] at hb ⊢
    exact ⟨rfl, hb.2⟩

theorem stamp_sound {relative : Bool} (e : stamp fuel gi m relative = some b) : Stamped gi m b := by
  obtain ⟨hg, he⟩ := Option.filter_eq_some_iff.mp e
  exact stamp_ok (guarded_ok hg) he

theorem stampPair_sound {x y : Bundle} (e : stampPair fuel gi = some (x,y)) :
    Stamped gi .qvm x ∧ Stamped gi .direct y ∧
      SameInterface (renderOf gi x.base.output) (renderOf gi y.base.output) := by
  obtain ⟨hg, he⟩ := Option.filter_eq_some_iff.mp e
  obtain ⟨hx, hy⟩ := (Bool.and_eq_true _ _).mp he
  obtain ⟨ha, hb, hi⟩ := guardedPair_ok hg
  exact ⟨stamp_ok ha hx, stamp_ok hb hy, hi⟩

omit [DecidableEq G₂] in
theorem Bundle.stamped_scope (b : Bundle) (addr : U256) :
    top c g (b.stampedProgram gi addr) = scope c g gi b.base addr := by
  rw [← b.scope_eq]
  simp only [top, Bundle.stampedProgram, Bundle.program, hoist, List.filterMap_append]
  rfl

theorem Stamped.invoke {C : Context} {cd : Bytes} {obs : Obs} (h : Stamped gi m b)
    (hm : Runtime.Method cd) (h0 : C.world.callvalue = 0) (hc : c.Functional) (hg : g.Functional) :
    Run c g (b.stamped gi).1 C cd obs ↔
      if Bounds cd then ∃ o, At (scope c g gi b.base C.authorized) (fresh C.world cd) []
          (fresh C.world cd) (b.stampedProgram gi C.authorized) o ∧ obs = finish o
      else obs = invalid (fresh C.world cd) := by
  obtain ⟨v, hv, hp, hf, _, he⟩ := h.emitted
  have hi := front_guard h.source.entry (v := v) hf hp.2.2.2.2.1
  rw [run_parsed hv, Invoke, h0, dispatch_method hm]
  by_cases hd : Bounds cd
  · simp only [ite_eq_left hd, fused _ hi _ _ hc hg, he, body_cut, Bundle.stamped_scope]
  · simp only [ite_eq_right hd]

#assert_axioms stamp_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms stamp_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms stampPair_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bundle.stamped_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stamped.invoke [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
