import Midfall.Compiler.Coverage.Flow.Runs

/-! Constant-time transfer rules for words and loop guards in the parser. -/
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

abbrev cap := 2^256
abbrev lit (n : Nat) : Atom := .lit (word n)
abbrev box (n : Nat) : Val := .atom (lit n)
abbrev find (x : String) (σ : Vars) (a : Atom) : Prop := Parser.get x σ = some a
abbrev write (x : String) (σ : Vars) (a : Atom) (τ : Vars) : Prop := put x a σ = some τ

variable {σ τ : Vars} {x y : String} {a b tm k f : Nat} {e : Expr} {v : Val}

theorem unpack (h : a < cap) : (word a).toNat = a := by
  exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)

theorem word_add (a b : Nat) : word a + word b = word (a+b) := (BitVec.ofNat_add a b).symm

theorem word_delta (a b : Nat) : word (a+b) - word a = word b := by
  rw [Nat.add_comm,← word_add,BitVec.add_sub_cancel]

theorem literal (σ : Vars) (a : Nat) (f : Nat) :
    eval σ (f+1) (ylit a) = some (box a) := rfl

theorem variable_eq {u : Atom} (hx : find x σ u) (f : Nat) :
    eval σ (f+1) (yvar x) = some (.atom u) := by
  change (Parser.get x σ).map _ = _
  rw [hx]
  rfl

theorem add_eq (hx : find x σ (lit a)) (b f : Nat) :
    eval σ (f+2) (yop .add [yvar x,ylit b]) = some (box (a+b)) := by
  simp only [yop,eval,args,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    variable_eq hx,literal]
  change some (Val.atom (.lit (word a + word b))) = _
  rw [word_add]

theorem var_lt (hx : find x σ (lit a)) (hy : find y σ (lit b))
    (ha : a < cap) (hb : b < cap) (f : Nat) :
    test σ (f+2) (yop .lt [yvar x,yvar y]) = some (b2w (a < b)) := by
  simp only [test,yop,eval,args,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    variable_eq hx,variable_eq hy]
  change some (b2w ((word a).ult (word b))) = _
  simp only [BitVec.ult,unpack ha,unpack hb]

theorem rhs_builtin (tm : Nat) (σ : Vars) (k : Nat) (op : Opcode) (es : List Expr) :
    rhs tm σ k (yop op es) = plainArg σ k (yop op es) := rfl

theorem let_var (tm : Nat) (σ : Vars) (x : String) (a : Nat) :
    Does tm 2 σ (ylet x (ylit a)) ((x,lit a)::σ) [] := by
  intro fuel hf
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rfl

theorem let_add (tm : Nat) (hx : find x σ (lit a)) (y : String) (b : Nat) :
    Does tm 3 σ (ylet y (yop .add [yvar x,ylit b])) ((y,lit (a+b))::σ) [] := by
  intro fuel hf
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [execute,step,ylet,one,declare,rhs_builtin,plainArg,add_eq hx]
  rfl

theorem set_add (tm : Nat) (hx : find x σ (lit a)) (hw : write x σ (lit (a+b)) τ) :
    Does tm 3 σ (yset x (yop .add [yvar x,ylit b])) τ [] := by
  intro fuel hf
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [execute,step,yset,one,assign,rhs_builtin,plainArg,add_eq hx]
  simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,Val.local?,hw]

theorem let_calldata (tm : Nat) (hx : find x σ (lit a)) (ha : a < cap) (y : String) :
    Does tm 3 σ (ylet y (yop .calldataload [yvar x])) ((y,.input a)::σ) [] := by
  intro fuel hf
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [execute,step,ylet,one,declare,rhs_builtin,plainArg]
  simp only [yop,eval,args,Option.bind_eq_bind,Option.bind_some,Option.pure_def,variable_eq hx]
  change some (Result.mk ((y,.input (word a).toNat)::σ) []) = _
  rw [unpack ha]

theorem bound_true (hx : find x σ (lit a)) (hy : find y σ (lit b))
    (hlt : a < b) (hb : b < cap) (hf : 2 ≤ f) :
    test σ f (yop .lt [yvar x,yvar y]) = some 1 := by
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [var_lt hx hy (hlt.trans hb) hb]
  simp [hlt,b2w]

theorem bound_false (hx : find x σ (lit a)) (hy : find y σ (lit a))
    (ha : a < cap) (hf : 2 ≤ f) :
    test σ f (yop .lt [yvar x,yvar y]) = some 0 := by
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [var_lt hx hy ha ha]
  simp [b2w]

#assert_axioms set_add [propext, Classical.choice, Quot.sound] native []
#assert_axioms let_calldata [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
