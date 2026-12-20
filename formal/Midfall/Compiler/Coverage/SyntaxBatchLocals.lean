import Midfall.Compiler.Coverage.SyntaxAbstract

/-! The batch inversion cursor advances through the input and separate scratch regions. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open Direct (num word)
variable {a c f g t : E} {u w : Value} {p q i j z : Nat}
  {post : Vars → Heap → Prop} {ePost : Values → Heap → Prop}

open Weights.Batch (beginBody forward forwardTest forwardBody bridgeBody stores
  invertBody backward backwardTest backwardBody endBody)
open Early
variable {cell : Cell} {count gasN : Nat} {suc gp last modVal : Value} {single : Body}


structure Fits (cell : Cell) (p q count : Nat) : Prop where
  low : boundary ≤ q
  below : cell.pos + cell.size ≤ q
  space : q + 32*count + 192 ≤ p
  high : p + 32*(count+2) < 2^256

theorem Fits.input (hf : Fits cell p q count) (hi : i ≤ count+1) :
    boundary ≤ p + 32*i ∧ p + 32*i + 32 ≤ 2^256 ∧ Away cell (p+32*i) 32 := by
  obtain ⟨hl,ha,hs,hh⟩ := hf
  unfold Away
  omega

theorem Fits.scratch (hf : Fits cell p q count) (hi : i ≤ count) :
    boundary ≤ q + 32*i ∧ q + 32*i + 192 ≤ 2^256 ∧ Away cell (q+32*i) 192 := by
  obtain ⟨hl,ha,hs,hh⟩ := hf
  unfold Away
  omega

def params (p q count : Nat) (suc modVal ret bad : Value) : Vars :=
  [("success",suc),("mptr_start",.number (word p)),
    ("mptr_end",.number (word (p+32*(count+2)))),
    ("scratch_mptr",.number (word q)),("r",modVal),("ret",ret),("precompile_failed",bad)]

def cursor (p q count i : Nat) (suc modVal ret bad gp : Value) : Vars :=
  [("mptr",.number (word (p+32*(i+1)))),("gp",gp),("gp_mptr",.number (word (q+32*i))),
    ("count_bytes",.number (word (32*(count+2))))] ++ params p q count suc modVal ret bad

def walk (p q count i : Nat) (suc modVal gp : Value) : Vars :=
  cursor p q count i suc modVal suc (.number 0) gp

def At (cell : Cell) (p q count i : Nat) (suc modVal : Value) (ys : Vars) (k : Heap) : Prop :=
  (∃ gp, ys = walk p q count i suc modVal gp) ∧ Saved cell k

#assert_axioms Fits.input [propext, Classical.choice, Quot.sound] native []
#assert_axioms Fits.scratch [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
