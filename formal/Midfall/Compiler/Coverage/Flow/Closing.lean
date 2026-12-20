import Midfall.Compiler.Coverage.Flow.Literals

/-! Compositional inlining for fragments that introduce local names only. -/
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

open Source (Table)
open Inline (inlineScan inlineContractConstants inlineStmtStep boundOf inExpr)

variable {z : Site} {cs : Table} {x : String} {a b c d : Block}

structure Closing (cs : Table) (a b : Block) : Prop where
  localNames : (topBinders a).all lower = true
  result : inlineContractConstants cs a = b

theorem Closing.disjoint (h : Closing cs a b) (hu : Upper cs) :
    Solidity.DisjointNames cs a := by
  intro x hx
  exact hu.not_mem (List.all_eq_true.mp h.localNames x hx)

theorem Closing.append (h : Closing cs a b) (g : Closing cs c d) (hu : Upper cs) :
    Closing cs (a ++ c) (b ++ d) := by
  constructor
  · rw [show topBinders (a ++ c) = topBinders a ++ topBinders c by
      simp only [topBinders,List.flatMap_append],List.all_append,h.localNames,g.localNames]
    rfl
  · rw [Solidity.cut (h.disjoint hu),h.result,g.result]

theorem Closing.nil : Closing cs [] [] := ⟨rfl,rfl⟩

theorem Closing.optional (h : Closing cs a b) (p : Prop) [Decidable p] :
    Closing cs (if p then a else []) (if p then b else []) := by
  split
  · exact h
  · exact Closing.nil

theorem scan_nil (fuel : Nat) (cs : Table) (sh : List String) :
    (inlineScan fuel cs sh []).blks = [] := by cases fuel <;> rfl

theorem scan_cons (fuel : Nat) (cs : Table) (sh : List String) (t : Stmt) (b : Block)
    (hf : 0 < fuel) :
    (inlineScan fuel cs sh (t::b)).blks =
      (inlineStmtStep (inlineScan (fuel-1) cs) cs sh t).1 ::
      (inlineScan fuel cs (sh ++ boundOf t) b).blks := by
  cases fuel with
  | zero => contradiction
  | succ f =>
    rw [show (t::b) = [t] ++ b by rfl,Inline.inlineScan_append,
      show [t].flatMap boundOf = boundOf t by simp]
    rfl

def seek (sh : List String) (x : String) : Option Nat → Expr
  | none => yvar x
  | some n => if Inline.shadowed sh x then yvar x else ylit n

theorem expr_var (fuel : Nat) (cs : Table) (sh : List String) (x : String) (h : 0 < fuel) :
    inExpr fuel (.var x) cs sh = seek sh x (cs.lookup x) := by
  cases fuel with
  | zero => contradiction
  | succ =>
    simp only [inExpr]
    cases hs : Inline.shadowed sh x <;> cases cs.lookup x <;> simp [seek,hs] <;> rfl

theorem expr_op (fuel : Nat) (cs : Table) (sh : List String) (op : Opcode) (es : List Expr)
    (h : 0 < fuel) :
    inExpr fuel (.builtin op es) cs sh =
      .builtin op (es.map (fun e => inExpr (fuel-1) e cs sh)) := by
  cases fuel <;> first | contradiction | rfl

theorem expr_call (fuel : Nat) (cs : Table) (sh : List String) (fn : String) (es : List Expr)
    (h : 0 < fuel) :
    inExpr fuel (.call fn es) cs sh = .call fn (es.map (fun e => inExpr (fuel-1) e cs sh)) := by
  cases fuel <;> first | contradiction | rfl

#assert_axioms Closing.append [propext, Classical.choice, Quot.sound] native []

theorem close_visit (h : Upper cs) (hx : lower x = true) {name : String} {d : Nat}
    (hd : cs.lookup name = some d) (k : Nat) :
    Closing cs [ylet x (yvar name),g1WalkLoop x (k*128)] (visit x d k) := by
  constructor
  · change (lower x && true) = true
    rw [hx]; rfl
  · rw [Nat.mul_comm k]
    simp (disch := first | assumption | decide +kernel) only [inlineContractConstants,
      Inline.inlineContractConstantsAt,g1WalkLoop,g1WalkBody,yop,yvar,ylet,yexpr,yfor,ycall,yset,
      scan_cons,scan_nil,inlineStmtStep,expr_var,expr_op,expr_call,
      Option.map_some,List.map_cons,List.map_nil,hd,h.none]
    kernel_rfl

end Midfall.CheckedGenerator.Coverage.Flow
