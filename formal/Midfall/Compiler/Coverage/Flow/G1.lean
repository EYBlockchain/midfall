import Midfall.Compiler.Coverage.Flow.Loop

/-! All commitment loops, including the alternating helper and lookup-product cursor. -/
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

abbrev active (x : String) (xs ys : Vars) (d : Nat) := ys ++ (x,lit d)::xs
abbrev atWalk (tm : Nat) (acc : Bool) (ps : List Nat) (x : String) (xs ys : Vars) : window :=
  fun p n d => frame tm p n acc ps (active x xs ys d)

variable {tm d p n k stride : Nat} {x : String} {acc : Bool} {ps : List Nat} {xs ys : Vars}

theorem active_clear (hx : available x) (h : Clear xs) (g : Clear ys) (d : Nat) :
    Clear (active x xs ys d) := g.join (Clear.push hx h)

theorem read_walk (hf : free x ys) : find x (atWalk tm acc ps x xs ys p n d) (lit d) := by
  rw [atWalk,frame,active,List.append_assoc]
  exact find.here hf

theorem advance_walk (hf : free x ys) (stride : Nat) :
    Does tm 3 (atWalk tm acc ps x xs ys p n d)
      (yset x (yop .add [yvar x,ylit stride]))
      (atWalk tm acc ps x xs ys p n (d+stride)) [] := by
  apply set_add tm (read_walk hf)
  simp only [atWalk,frame,active,List.append_assoc,List.cons_append]
  exact write.here hf

theorem g1_body (hx : available x) (h : Clear xs) (g : Clear ys) (hf : free x ys)
    (hp : p+96 < cap) (ht : tm+n < cap) (hd : d < cap) :
    Segment tm 7 p n (p+128) (n+128) (atWalk tm acc ps x xs ys p n d)
      (g1WalkBody x) (atWalk tm acc ps x xs ys (p+128) (n+128) (d+128)) [.point d] := by
  have h1 := active_clear hx h g d
  have h2 := active_clear hx h g (d+128)
  refine ⟨?_,Ends.one (.point d) p n⟩
  exact cons (h1.point ht hp) (cons (copy tm h1.proof (by omega) hd (variable_eq (read_walk hf)))
    (cons (advance_walk hf 128) (single (h2.inc_proof 128))))

theorem free.push (hf : free x ys) {y : String} {v : Atom} (hn : y ≠ x) : free x ((y,v)::ys) := by
  intro k w hk
  rcases List.mem_cons.mp hk with hh|hh
  · cases hh; exact hn
  · exact hf _ _ hh

theorem free.nil (x : String) : free x [] := by simp [free]

theorem g1_band (tm : Nat) (acc : Bool) (ps : List Nat) (hx : available x) (hne : "end" ≠ x)
    (h : Clear xs) (g : Clear ys) (hf : free x ys) :
    Band tm 128 (g1WalkBody x) (atWalk tm acc ps x xs ys) .point pointSlots := by
  refine ⟨by decide,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ d => (active_clear hx h g d).proof,?_,?_⟩
  · intro p n d
    simp [atWalk,frame_length,active]
  · intro p n d stop hp ht hd
    have g' := Clear.push (x := "end") (u := lit stop) (by decide) g
    have hb := g1_body (ps := ps) (acc := acc) hx h g' (hf.push hne) (p := p)
      (by omega) ht hd
    exact (scope hb.run rfl (pop_frame (by simp [active]))).more (by decide)

def visit (x : String) (d k : Nat) : Block :=
  [ylet x (ylit d),g1WalkLoop x (128*k)]

theorem Phase.g1 (hx : available x) (hne : "end" ≠ x)
    (hp : p+128*k < cap) (ht : tm+n+128*k < cap) (hd : d+128*k < cap) :
    Phase tm (k+19) p n (p+128*k) (n+128*k) (visit x d k) (pointSlots d k) := by
  intro acc ps xs h
  have spec := g1_band tm acc ps hx hne h clear_nil (free.nil x)
  exact ⟨_,active_clear hx h clear_nil (d+128*k),
    ((spec.walk hp ht hd).prepend (let_var tm (frame tm p n acc ps xs) x d)).more (by omega)⟩

#assert_axioms Phase.g1 [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
