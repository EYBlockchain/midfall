import Midfall.Compiler.Evaluator.Checks

/-!
Expanding the compact returndata into the canonical verifier slots.
All writes are localized to the compact return buffer, the expected
evaluation word, and the contiguous selector table.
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


def first (d : Ports) (s : EvmState) (resp : CallResponse) : EvmState :=
  moved (checked d s resp) d.expected (d.output+32)

def Unpacked (d : Ports) (s t : EvmState) (resp : CallResponse) : Prop :=
  Copy d.selectors (d.output+64) d.count (first d s resp) t

def Elsewhere (d : Ports) (p n : Nat) : Prop :=
  (p+n ≤ d.output ∨ d.output+d.outputLen ≤ p) ∧
  (p+n ≤ d.expected ∨ d.expected+32 ≤ p) ∧
  (p+n ≤ d.selectors ∨ d.selectors+32*d.count ≤ p)

instance (d : Ports) (p n : Nat) : Decidable (Elsewhere d p n) := by
  unfold Elsewhere
  infer_instance

theorem unpack_exec (support : Supports d.output impl) (fit : d.Fits)
    (f : FunEnv (machine impl)) (V : VEnv (machine impl))
    (s : EvmState) (resp : CallResponse) :
    ∃ t, ExecStmts (machine impl) f (localVars d V) (checked d s resp) (unpack literals d)
      (localVars d V) t .normal ∧ Unpacked d s t resp := by
  have addr : Plain (impl := impl) (localVars d V) pointer d.output := .var rfl
  have bound : d.output ≤ d.output+32 ∧ d.output+32+32 ≤ 2^256 := by
    unfold Ports.Fits at fit;omega
  have step := one support (.num _ d.expected) (Plain.second support addr)
    fit.expected bound f (checked d s resp)
  have src : Pointer (impl := impl) (localVars d V) (compact pointer) (d.output+64) :=
    Pointer.compact support (fun _ => .var rfl)
  obtain ⟨t,copy,done⟩ := copy_words support f (Pointer.slot support _ d) src
    (fit.expand le_rfl) (first d s resp)
  exact ⟨_,.seqCons step copy,done⟩

theorem Unpacked.state (h : Unpacked d s t resp) :
    t = {s with
      memory := t.memory, activeWords := t.activeWords,
      returndata := resp.returndata} := by
  have he := h.writes.state
  rw [first,checked,received_eq] at he
  exact he

theorem Unpacked.frame (h : Unpacked d s t resp) : Opening.Frame s t := by
  rw [h.state]
  exact ⟨Bridge.WorldEq.refl s,rfl,rfl⟩

theorem Unpacked.outside (h : Unpacked d s t resp)
    (ho : i < d.output ∨ d.output+d.outputLen ≤ i)
    (he : i < d.expected ∨ d.expected+32 ≤ i)
    (hs : i < d.selectors ∨ d.selectors+32*d.count ≤ i) :
    t.memory i = s.memory i := by
  rw [h.writes.outside i hs,first,(moved_writes _ _ _).outside i he]
  exact received_outside d s resp i ho

theorem Unpacked.bytes (h : Unpacked d s t resp) (hp : Elsewhere d p n) :
    bytesAt t p n = bytesAt s p n := by
  unfold bytesAt readBytes
  congr 2
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  unfold Elsewhere at hp
  exact h.outside (by omega) (by omega) (by omega)

theorem Unpacked.load (h : Unpacked d s t resp) (hp : Elsewhere d p 32) :
    loadWord t.memory p = loadWord s.memory p := by
  apply Midfall.Yul.Word.loadWord_congr
  intro j hj
  unfold Elsewhere at hp
  exact h.outside (by omega) (by omega) (by omega)

theorem Unpacked.expected (h : Unpacked d s t resp) (fit : d.Fits)
    (size : SizeOK d resp) : result d t = wordFrom resp.returndata 32 := by
  have lo : d.expected+32 ≤ d.selectors := fit.2.2.2.2.2.1
  unfold result
  rw [h.writes.load (.inl lo),first,moved_load]
  exact received_word s (size.enough fit) (by unfold Ports.Fits at fit;omega)

theorem Unpacked.selectors (h : Unpacked d s t resp) (fit : d.Fits)
    (size : SizeOK d resp) (hi : i < d.count) :
    coefficient d t i = wordFrom resp.returndata (64+32*i) := by
  have hf := fit
  unfold Ports.Fits at hf
  unfold coefficient
  rw [h.words i hi,first,(moved_writes _ _ _).load (.inl (by omega)),Nat.add_assoc]
  exact received_word s (size.enough fit) (by omega)

#assert_axioms unpack_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Unpacked.state [propext, Quot.sound] native []
#assert_axioms Unpacked.frame [propext, Quot.sound] native []
#assert_axioms Unpacked.outside [propext, Quot.sound] native []
#assert_axioms Unpacked.bytes [propext, Quot.sound] native []
#assert_axioms Unpacked.load [propext, Quot.sound] native []
#assert_axioms Unpacked.expected [propext, Quot.sound] native []
#assert_axioms Unpacked.selectors [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

