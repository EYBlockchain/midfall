import Midfall.Compiler.Evaluator.Attempt
import Midfall.Compiler.Accumulator.Carry
import Midfall.Compiler.Values

/-!
The caller preserves all live input regions, the verification key and
both accumulator points. Its scratch buffer and returndata may change.
Every selector word is identified by the native fixed-column index.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl FScope VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun selectSwitch bindZeros restore)
open YulSemantics.EVM
open Permissions (Permit Oracle machine)

open Midfall.CheckedGenerator.Source (Table Body)

open Midfall.Generator (QuotientExternal)
open Midfall.Generator.Certified (CertOut)
open Midfall.CheckedGenerator.Direct (num word)

variable {d : Ports} {a : Window} {s t u : EvmState}
  {floor p q n i : Nat} {w v : U256}
  {impl : Oracle} {f : FunEnv (machine impl)} {V W : VEnv (machine impl)}

variable {b : Body} {src : Bytes} {c : ExternalCalls} {g : ExternalGas}
  {xs : List (Ident × U256)} {o : Outcome} {bs : List UInt8}

open Midfall.Halo2 Midfall.Assumptions
open Midfall.Lowering (FrR bytesAt)
open Midfall.Generator (PlannedQuotient)
open Vm.Execution (vkBase ySlot Live Covered checkResults inputFields windows resultSlot selectorSlot)
open Direct.Structured (Bindings Output folded)
variable {l : Vm.Plan} {B : Bindings} {O : Output} {m : Vm.Memory}
  {G : Type} {vk : VerifyingKey FrR G} {out : CertOut}
  {plan : PlannedQuotient} {ext : QuotientExternal} {es : Direct.Terms r}

open Midfall.LoweringV2 (callsOf)
open Bridge.Evaluator (calleeState responseOf)
open YulSemantics.EVM (CallResponse CallKind)

variable {product : PairingProduct} {world : ExecEnv} {lyt : Layout}
  {addr : U256} {req : Call} {resp : CallResponse}
  {ys : List (Ident × U256)} {whole : Body} {c' : ExternalCalls}

variable {pin : Pin} {amount : U256} {err : Nat} {e : Expr Op}
open Midfall.LoweringV2.Blocks.TraceReturn (failFDecl)

open Midfall.LoweringV2 (constTableOf)
open Direct (heap)
open Vm.Execution (Free mainSlot)


def Kept (l : Vm.Plan) (ext : QuotientExternal) : Prop :=
  Accumulator.Away l l.memory.quotientReturnMptr ext.outputLen ∧
  Accumulator.Away l (resultSlot l) 32 ∧
  Accumulator.Away l l.memory.selectorAccMptr (32*l.sortedSimple.length)

instance (l : Vm.Plan) (ext : QuotientExternal) : Decidable (Kept l ext) := by
  unfold Kept;infer_instance

theorem Unpacked.carry (h : Unpacked (ports l ext) s t resp) (keep : Kept l ext) :
    Accumulator.Carry l s t := by
  have hc := Accumulator.Carry.of_outside keep.1 (received_outside (ports l ext) s resp)
  have hc' : Accumulator.Carry l s (checked (ports l ext) s resp) :=
    hc.trans (.of_memory (t := checked (ports l ext) s resp) rfl)
  exact (hc'.trans (.of_outside keep.2.1 (moved_writes _ _ _).outside)).trans
    (.of_outside keep.2.2 h.writes.outside)

theorem Elsewhere.above (h : Solidity.beforeWrites l p)
    (hp : l.memory.quotientReturnMptr + ext.outputLen ≤ p) : Elsewhere (ports l ext) p 32 :=
  ⟨.inr hp,h.1,.inl h.2.1⟩

theorem Certificate.unchanged (h : Certificate n vk out B O ext src plan)
    (done : Unpacked (ports out.out.plan ext) s t resp)
    (hs : Live out.out.plan B m s) : Live out.out.plan B m t := by
  let l := out.out.plan
  let d := ports l ext
  obtain ⟨_,_,math⟩ := h.math
  obtain ⟨vkEnd,_,selEnd,tmpEnd,stack,_,yr,br,_⟩ := math.safe
  obtain ⟨key,_,_,y,_,fields⟩ := h.inputs
  have fit := h.safe.fit
  have before : d.output + d.outputLen ≤ ext.frameBase := fit.2.2.1
  have prior (p : Nat) (lo : ext.frameBase ≤ p) (hp : Free l p) :
      Elsewhere d p 32 := by
    refine ⟨.inr (before.trans lo),hp.1,?_⟩
    exact hp.2.imp_right ((show d.selectors + 32*d.count ≤ l.memory.quotientStackHi by
      exact selEnd.trans ((Nat.le_add_right _ _).trans (tmpEnd.trans stack))).trans)
  constructor
  · intro p hp
    exact (done.load (prior _ (fields p hp).1 (br p hp))).trans (hs.reads p hp)
  · exact (done.load (prior _ y yr)).trans hs.y
  · have keySafe : Elsewhere d (vkBase l) l.vk.len :=
      ⟨.inr (before.trans key),.inl vkEnd,.inl (vkEnd.trans (by
        have h := fit.2.2.2.2.2.1
        change resultSlot out.out.plan + 32 ≤ out.out.plan.memory.selectorAccMptr at h
        change resultSlot out.out.plan ≤ out.out.plan.memory.selectorAccMptr
        omega))⟩
    exact (done.bytes keySafe).trans hs.key

structure Result (l : Vm.Plan) (ext : QuotientExternal) (B : Bindings) (m : Vm.Memory)
    (s t : EvmState) (es : Direct.Terms r) : Prop extends Opening.Frame s t where
  live : Live l B m t
  expected : heap t (resultSlot l) = frWord (-folded es (m 0 (ySlot l)) none)
  selectors : ∀ k ∈ l.sortedSimple,
    heap t (selectorSlot l k) = frWord (folded es (m 0 (ySlot l)) (some k))
  absent : ∀ k, k ∉ l.sortedSimple → folded es (m 0 (ySlot l)) (some k) = 0
  frame : ∀ p, l.memory.quotientReturnMptr+ext.outputLen ≤ p → Solidity.beforeWrites l p →
    heap t p = heap s p
  state : t = {s with
    memory := t.memory, activeWords := t.activeWords, returndata := t.returndata}
  answer : Answer l m es ext t.returndata
  written : ∃ resp, Unpacked (ports l ext) s t resp

theorem Result.carry (h : Result l ext B m s t es) (keep : Kept l ext) :
    Accumulator.Carry l s t := by
  obtain ⟨_,done⟩ := h.written
  exact done.carry keep

theorem Certificate.result (h : Certificate n vk out B O ext src plan)
    (hs : Live out.out.plan B m s) (done : Unpacked (ports out.out.plan ext) s t resp)
    (answer : Answer out.out.plan m es ext resp.returndata) :
    Result out.out.plan ext B m s t es := by
  have len : SizeOK (ports out.out.plan ext) resp := congrArg word answer.size
  have hd : t.returndata = resp.returndata := by rw [done.state]
  refine ⟨done.frame,h.unchanged done hs,(done.expected h.safe.fit len).trans answer.expected,
    ?_,answer.absent,fun _ hp h => done.load (.above h hp),?_,?_,_,done⟩
  · intro k hk
    exact (done.selectors h.safe.fit len (List.idxOf_lt_length_iff.mpr hk)).trans
      (answer.selector hk)
  · rw [hd]
    exact done.state
  · rw [hd]
    exact answer

#assert_axioms Unpacked.carry [propext, Quot.sound] native []
#assert_axioms Elsewhere.above [propext] native []
#assert_axioms Certificate.unchanged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Result.carry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.result [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

