import Midfall.Compiler.Coverage.External.Select

/-! The call block expands to both freshness checks, the exact static call and checked return copies. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

namespace External

open Midfall.Generator.PlanNew (pn)
open Flow (Origin pn_offset offset_add Hits get_shared Upper Planned)
open Solidity (Parameters Artifact Bundle)
variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
  {o : CertOut} {ar : Solidity.Artifact} {pv : PlanView} {m : Model}
  {B : Bundle} {k b : Nat} {cs : Array Nat}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Midfall.Generator.QuotientFold
open Decider (Variant)
variable {ext : QuotientExternal} {pin : Evaluator.Pin} {a : PlannedQuotient} {v : Variant}

open Evaluator (ports pointer target requireValue freshCode pinnedCode invoke sizeOK magicOK
  receiveBody unpack callBody callerRaw caller raw init test next copyOne copyWords idx compact second)
open Inline (inlineScan inlineContractConstants inlineStmtStep boundOf inExpr)
open Flow (scan_cons scan_nil expr_var expr_op expr_call)

structure Names (l : Vm.Plan) (pin : Evaluator.Pin) (table : Source.Table) : Prop where
  keys : Upper table
  ret : table.lookup "QUOTIENT_RETURN_MPTR" = some l.memory.quotientReturnMptr
  result : table.lookup "QUOTIENT_EVAL_MPTR" = some (Vm.Execution.resultSlot l)
  selectors : table.lookup "SELECTOR_ACC_MPTR" = some l.memory.selectorAccMptr
  size : table.lookup "EXPECTED_QUOTIENT_LENGTH" = some pin.1
  codehash : table.lookup "EXPECTED_QUOTIENT_CODEHASH_WORD" = some pin.2.toNat
  key : table.lookup "ERR_VK_MISMATCH" = some Evaluator.mismatch
  program : table.lookup "ERR_QUOTIENT_PROGRAM_INVALID" = some Evaluator.invalid

theorem names {src : Bytes} (hc : Decider.connection o (.pinned ext pin src))
    (he : o.out.model.quotientExternal = some ext) (hv : pv.memory = o.out.plan.memory)
    (h : Parameters pv o.out.model ar.extra) :
    Names o.out.plan pin (constTableOf o.out.model) := by
  have h1 : o.out.model.expectedQuotientLen = some pin.1 := hc.1
  have h2 : o.out.model.expectedQuotientCodehash = some pin.2 := hc.2.1
  refine ⟨Flow.upper h,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (get_shared (v := pv.memory.quotientReturnMptr) h (by decide +kernel)
      (by kernel_rfl)).trans (by rw [hv])
  · exact (get_shared (v := pn pv.memory.quotientEvalMptr) h (by decide +kernel)
      (by kernel_rfl)).trans (by rw [hv]; rfl)
  · exact (get_shared (v := pv.memory.selectorAccMptr) h (by decide +kernel)
      (by kernel_rfl)).trans (by rw [hv])
  · apply h.lookup
    simp only [LoweringV3.expectedConsts,he,h1,h2]
    split <;> rfl
  · apply h.lookup
    simp only [LoweringV3.expectedConsts,he,h2]
    split <;> rfl
  · exact get_shared h (by decide +kernel) (by kernel_rfl)
  · exact get_shared h (by decide +kernel) (by kernel_rfl)

theorem inline_call {tab : Source.Table} (h : Names l pin tab) (ext : QuotientExternal) :
    inlineContractConstants tab (callerRaw l ext (some pin)) =
      caller l ext (some pin) := by
  by_cases hn : (ports l ext).count = 0 <;> (
    simp (disch := first | exact hn | decide +kernel) only [inlineContractConstants,
      Inline.inlineContractConstantsAt,callerRaw,callBody,raw,pinnedCode,freshCode,
      requireValue,receiveBody,invoke,sizeOK,magicOK,unpack,copyWords,copyOne,compact,idx,
      init,test,next,second,pointer,Evaluator.target,hn,↓reduceIte,List.cons_append,
      List.nil_append,scan_cons,scan_nil,inlineStmtStep,expr_var,expr_op,expr_call,
      Option.map_some,List.map_cons,List.map_nil,h.ret,h.result,h.selectors,h.size,h.codehash,
      h.key,h.program,h.keys.none,boundOf,Flow.seek]
    simp only [caller,callBody,receiveBody,unpack,copyWords,hn,↓reduceIte]
    kernel_rfl)

theorem caller_checked {src : Bytes} (hc : Decider.connection o (.pinned ext pin src))
    (he : o.out.model.quotientExternal = some ext) (hv : pv.memory = o.out.plan.memory)
    (h : Parameters pv o.out.model ar.extra) :
    Evaluator.checkCaller (constTableOf o.out.model) o.out.plan ext (some pin) = true := by
  rw [Evaluator.checkCaller,inline_call (names hc he hv h),Parity.body_self]

end External


#assert_axioms External.names [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.inline_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.caller_checked [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
