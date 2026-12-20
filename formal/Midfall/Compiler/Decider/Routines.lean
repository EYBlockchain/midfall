import Midfall.Compiler.Decider.RoutinesLookup

/-! Closed helper bindings for the transcript, carried accumulator, quotient and final pairing. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul.Bridge (Dialect)
open YulSemantics (FunEnv FDecl lookupFun hoist)
open YulSemantics.EVM
open Source (Body)
open Solidity (top Artifact Bundle viewOf)

variable {c : ExternalCalls} {gas : ExternalGas} {whole : Body}

open Midfall.LoweringV2
open Midfall.LoweringV3.TranscriptRows
open Midfall.LoweringV3.BatchInvert (biSingleArm)
open Midfall.LoweringV2.Blocks.TraceReturn (failFDecl)

namespace Routine

def parserCheck (tm : Nat) (whole : Body) : Bool :=
  check whole "fail" failFDecl &&
  check whole "transcript_init" ⟨[],["buf_len"],transcriptInitBody tm⟩ &&
  check whole "common_word" ⟨["buf_len","word"],["ret"],commonWordBody⟩ &&
  check whole "common_uncompressed_g1" ⟨["buf_len","cptr"],["ret"],Parser.pointBody⟩ &&
  check whole "squeeze_to" ⟨["buf_len","mptr"],["ret"],squeezeToBody tm r⟩

theorem parser_ok {tm : Nat} (h : parserCheck tm whole = true) :
    Parser.Routines tm (top c gas whole) := by
  simp only [parserCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hf,hi⟩,hw⟩,hp⟩,hs⟩ := h
  exact ⟨⟨_,checked hf⟩,⟨_,checked hi⟩,⟨_,checked hw⟩,⟨_,checked hp⟩,⟨_,checked hs⟩⟩

def carryCheck (l : Vm.Plan) (i : Nat) (whole : Body) : Bool :=
  check whole "load_acc_coord_shifted" Accumulator.shiftDecl &&
  check whole "is_bls_p_minus_one" Accumulator.sentinelDecl &&
  check whole "check_acc_coord_packing" Accumulator.packingDecl &&
  check whole "load_acc_coord" Accumulator.coordDecl &&
  check whole "load_acc_point" Accumulator.pointDecl &&
  check whole "validate_public_accumulator" (Accumulator.validateDecl l i)

theorem carry_ok {l : Vm.Plan} {i : Nat} (h : carryCheck l i whole = true) :
    Accumulator.HasHelpers (top c gas whole) l i := by
  simp only [carryCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := h
  exact ⟨checked ha,checked hb,checked hc,checked hd,checked he,checked hf⟩

def batchCheck (single : Body) (gasN : Nat) (whole : Body) : Bool :=
  check whole "batch_invert" (Weights.Batch.decl single gasN)

theorem batch_ok {single : Body} {gasN : Nat} (h : batchCheck single gasN whole = true) :
    Weights.Batch.HasBatch (top c gas whole) :=
  ⟨_,single,gasN,checked h⟩

def inverseCheck (p gasN : Nat) (whole : Body) : Bool :=
  decide (p + 192 < 2^256) &&
  check whole "scalar_inv" (Opening.inverseDecl p gasN 0x77530042 0x84e81692)

theorem inverse_ok {p gasN : Nat} (hf : Solidity.HasFail (top c gas whole))
    (h : inverseCheck p gasN whole = true) :
    Opening.HasInverse (top c gas whole) p := by
  simp only [inverseCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,_,gasN,0x77530042,0x84e81692,checked h.2,hf⟩

def finalCheck (l : Vm.Plan) (whole : Body) : Bool :=
  check whole "ec_pairing" (Final.declaration (Final.layout l) ExternalCalls.none ExternalGas.any)

theorem final_ok {l : Vm.Plan} (hf : Solidity.HasFail (top c gas whole))
    (h : finalCheck l whole = true) :
    Final.Routines (Final.layout l) (top c gas whole) :=
  ⟨hf,checked h⟩

end Routine

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- Inspect the actual lexical scope once its constants have been inlined.
External quotient evaluators and optimized inline Direct code do not need
a QVM power helper in this scope. Inline QVM checks it with `powerCheck`. -/
def routineCheck (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (whole : Body) : Bool :=
  let R := renderOf gi b.base.output
  let l := b.base.output.out.plan
  let gasN := R.model.templateConstants.gas.modexp
  Routine.parserCheck (viewOf gi b.base).memory.transcriptMptr whole &&
    (match gi.cfg.accumulator with
     | some e => Routine.carryCheck l e.offset whole
     | none => true) &&
    Routine.batchCheck (biSingleArm R.consts) gasN whole &&
    Routine.inverseCheck (Opening.scratch l) gasN whole &&
    Routine.finalCheck l whole

theorem routines_ok {gi : GenInput r G₁ G₂ Gₜ} {b : Bundle}
    (h : routineCheck gi b whole = true) : Routines gi b (top c gas whole) := by
  simp only [routineCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hp,hc⟩,hw⟩,hi⟩,hf⟩ := h
  have parser := Routine.parser_ok (c := c) (gas := gas) hp
  refine ⟨parser,?_,Routine.batch_ok hw,Routine.inverse_ok parser.fail hi,
    Routine.final_ok parser.fail hf⟩
  intro i hcarried
  rw [hcarried.encoding] at hc
  exact Routine.carry_ok hc

#assert_axioms routines_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider

