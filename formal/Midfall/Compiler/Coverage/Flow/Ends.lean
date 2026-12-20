import Midfall.Compiler.Coverage.Flow.Public

/-! Initial digest, identity commitment, public checks and final cursor tests. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

def common (e : Expr) := yset "buf_len" (ycall "common_word" [yvar "buf_len",e])

def committed : Block :=
  [ yexpr (yop .mstore [yvar "buf_len",ylit 0])
  , yexpr (yop .mstore [yop .add [yvar "buf_len",ylit 32],ylit 0])
  , yexpr (yop .mstore [yop .add [yvar "buf_len",ylit 64],ylit 0])
  , yexpr (yop .mstore [yop .add [yvar "buf_len",ylit 96],ylit 0])
  , yset "buf_len" (yop .add [yvar "buf_len",ylit 128]) ]

def inputs (i k : Nat) : Block :=
  [ common (ylit k)
  , ylet "instance_cptr" (ylit i)
  , publish k
  , zero_guard (yvar "success") ]

def introCode (vk p endp k : Nat) : Block :=
  [ ylet "buf_len" (ycall "transcript_init" [])
  , common (yop .mload [ylit vk])
  , yblock committed
  , yblock (inputs (endp+32) k)
  , ylet "proof_cptr" (ylit p) ]

def closeCode (endp : Nat) (err : Block) : Block :=
  [ yif (yop .iszero [yop .eq [yvar "proof_cptr",ylit endp]]) err
  , zero_guard (yvar "success") ]

variable {tm a k i p vk endp : Nat} {acc : Bool} {ps : List Nat} {xs : Vars}

theorem zero_at (tm : Nat) (acc : Bool) (h : a+k < cap) :
    Does tm 4 (start a acc [])
      (yexpr (yop .mstore [yop .add [yvar "buf_len",ylit k],ylit 0]))
      (start a acc []) [.store (a+k) (.atom (.lit 0))] :=
  store tm h (fun f => add_eq (x := "buf_len") (a := a) rfl k (f+1))
    (fun f => literal _ _ (f+2))

theorem committed_ok (acc : Bool) (ht : tm+128 < cap) :
    Does tm 10 (start (tm+32) acc []) (yblock committed) (start (tm+160) acc [])
      [ .store (tm+32) (.atom (.lit 0))
      , .store (tm+64) (.atom (.lit 0))
      , .store (tm+96) (.atom (.lit 0))
      , .store (tm+128) (.atom (.lit 0)) ] := by
  have h1 := store tm (dst := tm+32) (by omega) (w := yvar "buf_len")
    (σ := start (tm+32) acc []) (fun f => rfl) (e := ylit 0) (v := box 0) (fun f => rfl)
  have h2 := set_add tm (x := "buf_len") (a := tm+32) (b := 128)
    (σ := start (tm+32) acc []) (τ := start (tm+160) acc []) rfl rfl
  exact (scope (cons h1 (cons (zero_at (a := tm+32) (k := 32) tm acc (by omega))
    (cons (zero_at (a := tm+32) (k := 64) tm acc (by omega))
      (cons (zero_at (a := tm+32) (k := 96) tm acc (by omega)) (single h2)))))
    rfl (pop_eq rfl)).more (by decide)

theorem inputs_ok (acc : Bool) (ht : tm+192+32*k < cap) (hi : i+32*k < cap) :
    Does tm (k+13) (start (tm+160) acc []) (yblock (inputs i k))
      (start (tm+192+32*k) acc (instanceOffsets i k))
      ([.store (tm+160) (box k)] ++ publicWords (tm+192) (instanceOffsets i k) ++
        [.check (instanceOffsets i k)]) := by
  have h1 := common_word (tm := tm) (a := tm+160)
    (σ := start (tm+160) acc []) (τ := start (tm+192) acc [])
    rfl (by omega) rfl (e := ylit k) (v := box k) (fun f => rfl)
  have h2 := let_var tm (start (tm+192) acc []) "instance_cptr" i
  have h3 := public_for tm ht hi acc
  have h4 := single <| guard_flag tm (ps := instanceOffsets i k)
    (σ := given (tm+192+32*k) (i+32*k) acc (instanceOffsets i k)) (by cases acc <;> rfl)
  rw [List.append_assoc]
  exact (scope (cons h1 (cons h2 (cons h3 h4))) rfl
    (pop_cons (by cases acc <;> rfl))).more (by omega)

theorem intro_ok (acc : Bool) (p : Nat) (ht : tm+192+32*k < cap) (hv : vk < cap)
    (hi : endp+32+32*k < cap) :
    Steps tm (k+17) (base acc []) (introCode vk p endp k)
      (frame tm p (192+32*k) acc (instanceOffsets (endp+32) k) [])
      (preamble tm vk k (instanceOffsets (endp+32) k)) := by
  have h1 := transcript_init tm (base acc [])
  have h2 := common_word (tm := tm) (σ := start tm acc []) (τ := start (tm+32) acc [])
    (a := tm) rfl (by omega) rfl (mload _ hv)
  have h3 := committed_ok (tm := tm) acc (by omega)
  have h4 := inputs_ok acc ht hi
  have h5 := single <| let_var tm (start (tm+192+32*k) acc (instanceOffsets (endp+32) k))
    "proof_cptr" p
  have ha := cons h1 (cons h2 (cons h3 (cons h4 h5)))
  exact ha.change (by omega) (by simp [frame,start,Nat.add_assoc]) (by simp [preamble,startWords,box,lit])

theorem close_ok (h : Clear xs) (err : Block) :
    Steps tm 4 (frame tm p a acc ps xs) (closeCode p err)
      (frame tm p a acc ps xs) [.check ps] :=
  cons (guard_eq tm h.proof err) (single (guard_flag tm h.flag))

#assert_axioms intro_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
