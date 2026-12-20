import Midfall.Compiler.Coverage.SyntaxCaller
import Midfall.Compiler.Coverage.SyntaxTemplate
import Midfall.Compiler.Coverage.SyntaxPreamble

/-! Only a pinned two-address context admits the call block. Its two deployment constants are mandatory. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {u x : String} {a sh xs ys : Names} {γ δ : Ctx} {cs : Table} {b : Body} {s : S}

variable {d n : Nat}


open Evaluator
open Direct (num)
variable {l : Vm.Plan} {ext : QuotientExternal} {pin : Evaluator.Pin}
  {extra : Prototypes} {c : Bool}

def callerContext := {main with vars := "quotientEvaluator" :: main.vars}
def callerNames := Constants.optionNames ++ common

theorem caller_supply {ctx : PartialCtx} {hash : Word256} {e : Table}
    (hr : Constants.Readable ctx hash (some pin) e) (he : Constants.Shape e) :
    Supply callerNames (Constants.head ctx hash (some pin) e).constants := by
  apply (supplies hr he).sub
  intro x hx
  apply List.mem_append_left
  rcases List.mem_append.mp hx with h | h
  · change x ∈ Constants.fixed true _
    simp only [Constants.fixed,ite_true,List.mem_append,h,true_or,or_true]
  · exact common_subset _ _ h

theorem caller_bridge (h : Supply callerNames cs) (he : Optional extra) (hx : xs ⊆ walked) :
    Bridge callerNames callerContext (frame cs (some pin) c extra (xs ++ active)) := by
  have hm := bridge_main h (some pin) c he hx
  refine ⟨h,hm.locals,?_,?_,hm.funs,rfl,rfl,rfl⟩
  · intro y hy
    change y ∈ "quotientEvaluator" :: main.vars at hy
    rcases List.mem_cons.mp hy with rfl | hv
    · exact List.mem_append_right _ (by simp [Decider.Shell.locals])
    · exact hm.vars hv
  · intro y ht hu
    have hk := hm.used y ht hu
    simp only [Ctx.used,callerContext,List.mem_append,List.mem_cons] at hk ⊢
    tauto

def call0 (n : Nat) : Body :=
  [.block (callBody Evaluator.raw ⟨⟨0,0,0,0⟩,0,0,0,n⟩ (some (0,0)))]

theorem caller_shape (h : (ports l ext).Fits) :
    shape 64 (callerRaw l ext (some pin)) = shape 64 (call0 (if (ports l ext).count = 0 then 0 else 1)) := by
  have hb := h.frameBase
  have hf := h.frameLen
  have ho := h.outputLen
  have hm := h.2.2.2.2.2.2.2
  by_cases hn : (ports l ext).count = 0 <;>
    simp only [callerRaw,call0,callBody,pinnedCode,receiveBody,unpack,copyWords,hn,ite_true,ite_false,
      shape_append,shape_cons,shape_nil,shapeStmt,requireValue,invoke,sizeOK,magicOK,
      copyOne,Evaluator.test,num,reduced,List.map_cons,List.map_nil,lit_num hb,lit_num hf,lit_num ho,
      lit_num hm,lit_num h.count,one_ne_zero]
  all_goals rfl

theorem caller_typed (h : (ports l ext).Fits) :
    seq 63 callerNames callerContext (callerRaw l ext (some pin)) = true := by
  apply seq_of_shape (caller_shape h)
  split <;> decide +kernel

theorem caller_ok (h : Supply callerNames cs) (he : Optional extra) (hx : xs ⊆ walked)
    (hd : (ports l ext).Fits) :
    Chunk (frame cs (some pin) c extra (xs ++ active)) (callerRaw l ext (some pin)) :=
  Chunk.of_seq (caller_bridge h he hx) (caller_typed hd)

#assert_axioms caller_supply [propext, Classical.choice, Quot.sound] native []
#assert_axioms caller_typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms caller_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
