import Midfall.Compiler.Coverage.Vm.Room
import Midfall.Compiler.DirectLive
import Midfall.Compiler.Coverage.VkImage

/-! Fetch high-order bytes of the exact concrete MLOAD window. The remaining lower-order bytes are unconstrained and never affect a decoded operand. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Midfall.Lowering (FrR)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}

open Direct.Structured (Bindings Output asTree covered)
open Direct (Tree Write)
variable {α β γ : Formal.Algebra} {X Y : Vm.Term} {B : Bindings} {O : Output}

open Midfall.Generator (PlannedQuotient QuotientProgram Halo2VerifyingKey)
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator (PartialCtx)
open Writes (Storage)
open Evaluator (offset spanWords stream)
variable {l : Vm.Plan} {g : PlannedQuotient} {m : Nat}

open Midfall.Generator (bytesToNats)
open Midfall.Lowering (cdWord bytesToNats_bytesTake cdWord_eq_bytesToNatBE_of_take
  bytesToNatBE_lt_pow)
open Midfall.LoweringV3.VkWindow (wordFrom_cdWord runtimeBytes_length)
open YulSemantics.EVM (wordFrom)
variable {ds bs : List Nat} {i j len : Nat} {v : Halo2VerifyingKey}

def be (ds : List Nat) := ds.foldl (fun a b => a*256+b) 0

theorem be_append (ds bs : List Nat) :
    be (ds ++ bs) = be ds * 256^bs.length + be bs := by
  induction bs using List.reverseRecOn with
  | nil => simp [be]
  | append_singleton bs b ih =>
    have snoc (us : List Nat) : be (us ++ [b]) = be us * 256 + b := by
      simp [be]
    rw [← List.append_assoc,snoc,ih,snoc,List.length_append,List.length_singleton,pow_succ]
    ring

theorem be_lt (h : ∀ x ∈ ds, x < 256) : be ds < 256^ds.length := by
  induction ds using List.reverseRecOn with
  | nil => exact Nat.zero_lt_one
  | append_singleton ds b ih =>
    have hd := ih fun x hx => h x (List.mem_append_left _ hx)
    have hb := h b (by simp)
    rw [be_append,List.length_append,List.length_singleton,pow_succ]
    have he : be [b] = b := by simp [be]
    rw [he]
    omega

theorem be_eq (b : Bytes) : be (bytesToNats b) = bytesToNatBE b := by
  rw [be,bytesToNats,List.foldl_map,bytesToNatBE,← Array.foldl_toList]

theorem window_word (vk : Halo2VerifyingKey) (hi : i+32 ≤ vk.len) :
    (window vk i).toNat = be (Vm.slice vk.runtimeBytes (1+i) 32) := by
  have hs : 1+i+32 ≤ vk.runtimeBytes.size := by
    rw [Midfall.LoweringV2.Halo2VerifyingKey.runtimeBytes_size]
    omega
  rw [window_runtime,wordFrom_cdWord,cdWord_eq_bytesToNatBE_of_take hs,BitVec.toNat_ofNat,
    Vm.slice,← bytesToNats_bytesTake hs,be_eq]
  apply Nat.mod_eq_of_lt
  have hz : ((bytesTake vk.runtimeBytes (1+i) 32).getD Bytes.empty).size = 32 := by
    rw [← Midfall.Lowering.bytesToNats_length,bytesToNats_bytesTake hs,List.length_take,
      List.length_drop,Midfall.Lowering.bytesToNats_length]
    omega
  have hh := bytesToNatBE_lt_pow ((bytesTake vk.runtimeBytes (1+i) 32).getD Bytes.empty)
  rw [hz] at hh
  exact hh

theorem slice_size (vk : Halo2VerifyingKey) (hi : i+32 ≤ vk.len) :
    (Vm.slice vk.runtimeBytes (1+i) 32).length = 32 := by
  rw [Vm.slice,List.length_take,List.length_drop,Midfall.Lowering.bytesToNats_length,
    Midfall.LoweringV2.Halo2VerifyingKey.runtimeBytes_size]
  omega

theorem slice_digits (b : Bytes) (i len : Nat) : ∀ x ∈ Vm.slice b i len, x < 256 := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp
    (List.mem_of_mem_drop (List.mem_of_mem_take hx) : x ∈ bytesToNats b)
  exact UInt8.toNat_lt _

theorem upper (vk : Halo2VerifyingKey) (hi : i+32 ≤ vk.len)
    (hn : ds.length ≤ 32) (h : Vm.slice vk.runtimeBytes (1+i) ds.length = ds) :
    (window vk i).toNat / 256^(32-ds.length) = be ds := by
  let all := Vm.slice vk.runtimeBytes (1+i) 32
  have he : all.take ds.length = ds := by
    unfold all
    rw [Vm.slice,List.take_take,Nat.min_eq_left hn]
    exact h
  have ha : all = ds ++ all.drop ds.length :=
    (List.take_append_drop ds.length all).symm.trans (by rw [he])
  have hl : (all.drop ds.length).length = 32-ds.length := by
    rw [List.length_drop,slice_size vk hi]
  have hd : be (all.drop ds.length) < 256^(32-ds.length) := by
    rw [← hl]
    exact be_lt fun x hx => slice_digits _ _ _ x (List.mem_of_mem_drop hx)
  rw [window_word vk hi]
  change be all / _ = _
  rw [ha,be_append,hl,Nat.mul_comm,Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt hd,Nat.add_zero]

#assert_axioms be_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms be_lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms be_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms window_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms slice_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms slice_digits [propext, Classical.choice, Quot.sound] native []
#assert_axioms upper [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

