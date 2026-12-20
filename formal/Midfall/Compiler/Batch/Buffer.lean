import Midfall.Compiler.Batch.Layout

/-! The exact 576-byte domain-separated Keccak preimage, including the right-before-left ordering. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Batch

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open Midfall.Yul YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  Outcome lookupFun hoist)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Direct (num word number_eval)
open Vm.Execution (Expr Stmt Block)
open Opening (Outside Frame store copy copy_read returned returned_bytes returned_outside
  returned_frame returned_buffer bytesAt_add Curve)
open Midfall.LoweringV2.Blocks

variable {G : Type}
variable {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {s t u : EvmState} {codec : G1Codec G} {a : Fr r} {p q n m : Nat}


variable {l : Layout} {V : VEnv (Dialect c gas)} {f : FunEnv (Dialect c gas)}

variable {digest : Word256} {x y left right : G}

def tag (l : Layout) (s : EvmState) := store s l.ptr accPairingBatchDomainTag

def seed (l : Layout) (s : EvmState) (d : Word256) :=
  store (touchMemory (tag l s) l.digest 32) (l.ptr+32) d

def message (l : Layout) (s : EvmState) (d : Word256) : EvmState :=
  let a := copy (seed l s d) (l.ptr+64) l.result.rhs
  let b := copy a (l.ptr+192) l.result.lhs
  let c := copy b (l.ptr+320) l.right
  copy c (l.ptr+448) l.left

def preimage (codec : G1Codec G) (digest : Word256) (x y left right : G) : Bytes :=
  wordToBytesBE accPairingBatchDomainTag ++ wordToBytesBE digest ++
    codec.toEip y ++ codec.toEip x ++ codec.toEip right ++ codec.toEip left

theorem seed_out (l : Layout) (s : EvmState) (d : Word256) :
    Outside s (seed l s d) l.ptr 64 :=
  outside_append (store_out s l.ptr accPairingBatchDomainTag)
    (store_out (touchMemory (tag l s) l.digest 32) (l.ptr+32) d)

theorem seed_read (l : Layout) (s : EvmState) (d : Word256) :
    bytesAt (seed l s d) l.ptr 64 =
      wordToBytesBE accPairingBatchDomainTag ++ wordToBytesBE d := by
  rw [show (64 : Nat) = 32+32 from rfl,bytesAt_add,seed,store_read,
    (store_out _ (l.ptr+32) d).bytes (Or.inl (le_refl _))]
  exact congrArg (· ++ wordToBytesBE d) (store_read s l.ptr accPairingBatchDomainTag)

theorem message_out (l : Layout) (s : EvmState) (d : Word256) :
    Outside s (message l s d) l.ptr 576 :=
  outside_append (outside_append (outside_append (outside_append (seed_out l s d)
    (copy_out _ _ l.result.rhs)) (copy_out _ _ l.result.lhs)) (copy_out _ _ l.right))
    (copy_out _ _ l.left)

theorem message_frame (l : Layout) (s : EvmState) (d : Word256) : Frame s (message l s d) :=
  ⟨WorldEq.refl s,rfl,rfl⟩

theorem Live.after_tag (b : Live codec l s digest x y left right) (h : Fits l) :
    loadWord (tag l s).memory l.digest = digest := by
  have hs := h.2.1.2
  unfold Apart at hs
  change loadWord (storeWord s.memory l.ptr _) _ = _
  rw [Yul.Word.loadWord_storeWord_disjoint _ _ _ _ (by omega), b.key]

theorem safe_read {k : Nat} (hs : Safe l q n) (hk : k ≤ 576) (h : Outside s t l.ptr k) :
    bytesAt t q n = bytesAt s q n := by
  obtain ⟨_,hh⟩ := hs
  unfold Apart at hh
  exact h.bytes (by omega)

theorem Live.bytes (b : Live codec l s digest x y left right) (h : Fits l) :
    bytesAt (message l s digest) l.ptr 576 = preimage codec digest x y left right := by
  obtain ⟨_,_,hl,hr,hx,hy,_⟩ := h
  have b₀ := seed_read l s digest
  have f₀ := seed_out l s digest
  have b₁ := append_copy b₀ ((safe_read hr (by decide) f₀).trans b.rhs)
  have f₁ := outside_append f₀ (copy_out _ _ l.result.rhs)
  have b₂ := append_copy b₁ ((safe_read hl (by decide) f₁).trans b.lhs)
  have f₂ := outside_append f₁ (copy_out _ _ l.result.lhs)
  have b₃ := append_copy b₂ ((safe_read hy (by decide) f₂).trans b.accRhs)
  have f₃ := outside_append f₂ (copy_out _ _ l.right)
  exact append_copy b₃ ((safe_read hx (by decide) f₃).trans b.accLhs)


#assert_axioms seed_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms message_out [propext, Classical.choice, Quot.sound] native []
#assert_axioms message_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Live.after_tag [propext, Classical.choice, Quot.sound] native []
#assert_axioms Live.bytes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Batch
