import Midfall.Compiler.Coverage.Flow.Loop

/-! Symbolic execution of the public input loop, including the deferred range flag. -/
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

def publicTest := yop .lt [yvar "instance_cptr",yvar "instance_cptr_end"]
def publicHead (k : Nat) : Block :=
  [ylet "instance_cptr_end" (yop .add [yvar "instance_cptr",ylit (k*32)])]
def publicPost : Block :=
  [yset "instance_cptr" (yop .add [yvar "instance_cptr",ylit 32])]
def publicBody : Block :=
  [ ylet "inst_be" (yop .calldataload [yvar "instance_cptr"])
  , yset "success" (yop .and [yvar "success",in_range "inst_be"])
  , yset "buf_len" (ycall "common_word" [yvar "buf_len",yvar "inst_be"]) ]

def publish (k : Nat) := yfor (publicHead k) publicTest publicPost publicBody

abbrev start (a : Nat) (acc : Bool) (ps : List Nat) : Vars :=
  ("buf_len",lit a)::base acc ps
abbrev given (a p : Nat) (acc : Bool) (ps : List Nat) : Vars :=
  ("instance_cptr",lit p)::start a acc ps
abbrev inside (a p stop : Nat) (acc : Bool) (ps : List Nat) : Vars :=
  ("instance_cptr_end",lit stop)::given a p acc ps

variable {tm a p k stop : Nat} {ps : List Nat} {acc : Bool}

theorem inst_next (p k : Nat) :
    instanceOffsets p (k+1) = p::instanceOffsets (p+32) k := by
  rw [instanceOffsets,List.range_succ_eq_map,List.map_cons,List.map_map,instanceOffsets]
  congr 1
  apply List.map_congr_left
  intro i _
  simp
  omega

theorem public_step (tm : Nat) (ha : a < cap) (hp : p < cap) (stop : Nat)
    (acc : Bool) (ps : List Nat) :
    Does tm 8 (inside a p stop acc ps) (yblock publicBody)
      (inside (a+32) p stop acc (ps++[p])) [.store a (.atom (.input p))] := by
  let σ := ("inst_be",Atom.input p)::inside a p stop acc ps
  have hv : find "inst_be" σ (.input p) := rfl
  have hr : find "r" σ (lit r) := by cases acc <;> rfl
  have hs : find "success" σ (.flag ps) := by cases acc <;> rfl
  let τ := ("inst_be",Atom.input p)::inside a p stop acc (ps++[p])
  have hw : write "success" σ (.flag (ps++[p])) τ := by cases acc <;> rfl
  have h1 := let_calldata tm (x := "instance_cptr") (σ := inside a p stop acc ps) rfl hp "inst_be"
  have h2 := set_flag tm hs hv hr hw
  have h3 := common_word (tm := tm) (σ := τ)
    (τ := ("inst_be",Atom.input p)::inside (a+32) p stop acc (ps++[p]))
    rfl ha rfl (e := yvar "inst_be") (v := .atom (.input p)) (fun f => rfl)
  exact (scope (cons h1 (cons h2 (single h3))) rfl
    (pop_cons (by cases acc <;> rfl))).more (by decide)

theorem public_post (tm a p stop : Nat) (acc : Bool) (ps : List Nat) :
    Does tm 5 (inside a p stop acc ps) (yblock publicPost) (inside a (p+32) stop acc ps) [] :=
  scope (single (set_add (x := "instance_cptr") (a := p) (b := 32) tm rfl rfl)) rfl (pop_eq rfl)

theorem public_loop (tm : Nat) (ha : a+32*k < cap) (hp : p+32*k < cap)
    (he : p+32*k = stop) (acc : Bool) (ps : List Nat) :
    Runs tm (k+8) (inside a p stop acc ps) (.loop publicTest publicPost publicBody)
      (inside (a+32*k) (p+32*k) stop acc (ps++instanceOffsets p k))
      (publicWords a (instanceOffsets p k)) := by
  induction k generalizing a p ps with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at ha hp he ⊢
    subst stop
    rw [show instanceOffsets p 0 = [] from rfl,List.append_nil,publicWords]
    apply loop_exit (k := 7)
    intro f hf
    exact bound_false rfl rfl hp (by omega)
  | succ k ih =>
    rw [stride_succ,← Nat.add_assoc] at hp ha he
    rw [stride_succ,← Nat.add_assoc,← Nat.add_assoc,inst_next,publicWords]
    have ht : ∀ f, k+8 ≤ f → test (inside a p stop acc ps) f publicTest = some 1 :=
      fun _ hf => bound_true (a := p) (b := stop) rfl rfl (by omega) (by omega) (by omega)
    have h1 := ih ha hp he (ps ++ [p])
    rw [List.append_assoc,List.singleton_append] at h1
    exact (loop_next ht (by decide)
      ((public_step tm (a := a) (p := p) (by omega) (by omega) stop acc ps).more (by omega))
      ((public_post tm _ _ _ _ _).more (by omega)) h1).more (by omega)

theorem public_for (tm : Nat) (ha : a+32*k < cap) (hp : p+32*k < cap) (acc : Bool) :
    Does tm (k+9) (given a p acc []) (publish k)
      (given (a+32*k) (p+32*k) acc (instanceOffsets p k)) (publicWords a (instanceOffsets p k)) := by
  have hi := single <| let_add tm (x := "instance_cptr") (σ := given a p acc []) (a := p)
    rfl "instance_cptr_end" (k*32)
  have hl := public_loop tm ha hp (show p+32*k = p+k*32 by omega) acc []
  exact loop_start (init := publicHead k) rfl (hi.more (by omega)) hl
    (pop_cons (by cases acc <;> rfl))

#assert_axioms public_for [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
