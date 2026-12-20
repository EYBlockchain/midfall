import Midfall.Compiler.Opening.Memory
import Midfall.LoweringV3.ScalarInvSummary
import Midfall.LoweringV3.ModexpGeneral

/-!
Constructive honest precompile calls. The post-state includes the complete
return buffer and memory copy, with the caller's world, environment and
halt status preserved.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (Value Locals bindings modulus restore get update)
open Midfall.CheckedGenerator.Vm.Execution (Opcode Expr Stmt Block Code arguments)
open Midfall.LoweringV2 (callsOf)
open Midfall.Yul.Bridge (hits honestOf ofOutcome toYulReq)

open Midfall.LoweringV3
open Midfall.Yul (ExternalCallRelation honestRelations)

def Picks (product : PairingProduct) (rel : ExternalCallRelation) : Prop :=
  ∀ req : CallRequest, req.target = rel.address →
    (honestRelations product).find? (fun r => hits r req) = some rel

theorem picks_modexp (product : PairingProduct) : Picks product Yul.modexpRelation :=
  ModexpGeneral.honestOf_modexp_find product

theorem picks_add (product : PairingProduct) : Picks product Yul.g1AddRelation := by
  intro req ht
  unfold honestRelations
  rw [List.find?_cons_of_pos (by simp [hits,ht])]

theorem picks_msm (product : PairingProduct) : Picks product Yul.g1MsmRelation := by
  intro req ht
  unfold honestRelations
  rw [List.find?_cons_of_neg (by simp [hits,ht,Yul.g1AddRelation,Yul.g1MsmRelation,
    Yul.g1AddAddress,Yul.g1MsmAddress,accountKey])]
  rw [List.find?_cons_of_pos (by simp [hits,ht])]

def response (s : EvmState) (b : Bytes) : CallResponse :=
  ofOutcome s ⟨true,b⟩

def returned (s : EvmState) (i n o k : Nat) (b : Bytes) : EvmState :=
  finishCall .staticcall s (response s b) i n o k

variable {product : PairingProduct} {rel : ExternalCallRelation}
  {s : EvmState} {b : Bytes} {gas : ExternalGas}

theorem returned_frame (s : EvmState) (i n o k : Nat) (b : Bytes) :
    Frame s (returned s i n o k b) :=
  ⟨Yul.Bridge.finishCall_staticcall_worldEq .., ModexpGeneral.finishCall_staticcall_env ..,
    Yul.Bridge.finishCall_staticcall_halted ..⟩

theorem returned_outside (s : EvmState) (i n o k : Nat) (b : Bytes) :
    Outside s (returned s i n o k b) o k :=
  fun a ha => Midfall.LoweringV3.ScalarInvSummary.finishCall_memory_outside i n o k a ha

theorem returned_buffer (s : EvmState) (i n o k : Nat) (b : Bytes) :
    (returned s i n o k b).returndata = b.data.toList := rfl

theorem returned_bytes (s : EvmState) (i n o : Nat) {k : Nat} (b : Bytes) (hk : b.size = k) :
    bytesAt (returned s i n o k b) o k = b := by
  have hn : b.data.toList.length = k := by rw [Array.length_toList,ByteArray.size_data,hk]
  have hread : readBytes (returned s i n o k b).memory o k = b.data.toList := by
    unfold readBytes
    apply List.ext_getElem
    · rw [List.length_map, List.length_range, hn]
    intro j _ hj
    have hjk : j < k := hn ▸ hj
    rw [List.getElem_map, List.getElem_range]
    change copyReturn s.memory o k b.data.toList (o+j) = _
    rw [copyReturn, ite_eq_left (by rw [hn, min_self]; omega),
      byteFrom, Nat.add_sub_cancel_left, List.getD, List.getElem?_eq_getElem hj, Option.getD_some]
  unfold bytesAt
  rw [hread, Array.toArray_toList]

theorem honest_call
    (hp : Picks product rel) {req : CallRequest} (ht : req.target = rel.address)
    (hv : rel.validInput (ByteArray.mk req.input.toArray) = true)
    (ho : rel.output (ByteArray.mk req.input.toArray) = some b) :
    (callsOf product).Call req s (response s b) := by
  apply Or.inl
  unfold honestOf
  rw [hp _ ht]
  simp only [ExternalCallRelation.respond, toYulReq, ht, bne_self_eq_false, hv, ho,
    Bool.not_true, Bool.false_or, Option.map_some]
  rfl

theorem staticcall (hp : Picks product rel)
    (amount i n o k : U256)
    (hv : rel.validInput (bytesAt s i.toNat n.toNat) = true)
    (ho : rel.output (bytesAt s i.toNat n.toNat) = some b) :
    (Dialect (callsOf product) gas).Builtin .staticcall [amount,rel.address,i,n,o,k] s
      (.ok [1] (returned s i.toNat n.toNat o.toNat k.toNat b)) := by
  exact ⟨response s b, honest_call hp rfl hv ho, rfl⟩

#assert_axioms staticcall [propext, Quot.sound] native []
#assert_axioms returned_bytes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
