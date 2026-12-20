import Midfall.Compiler.Coverage.Flow.Frame

/-! Compose parser fragments against the independently defined slot schedule. -/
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

/-- The final proof cursor and transcript size determine how the following
slots are interpreted, independently of the transcript buffer address. -/
def Ends (p n q m : Nat) (ss : List Slot) : Prop :=
  ∀ tm tail, script tm p n (ss ++ tail) = script tm p n ss ++ script tm q m tail

structure Segment (tm k p n q m : Nat) (σ : Vars) (b : Block) (τ : Vars) (ss : List Slot) : Prop where
  run : Steps tm k σ b τ (script tm p n ss)
  ends : Ends p n q m ss

def Phase (tm k p n q m : Nat) (b : Block) (ss : List Slot) : Prop :=
  ∀ (acc : Bool) (ps : List Nat) (xs : Vars), Clear xs → ∃ ys : Vars,
    Clear ys ∧ Segment tm k p n q m (frame tm p n acc ps xs) b (frame tm q m acc ps ys) ss

variable {tm k j p n q m u v a d : Nat} {xs ys σ τ ξ : Vars} {b z : Block}
  {ss ts ws : List Slot} {acc : Bool} {ps : List Nat} {s : Slot} {e : Stmt}

theorem Ends.nil (p n : Nat) : Ends p n p n [] := by intro tm tail; rfl

theorem Ends.one (s : Slot) (p n : Nat) : Ends p n (s.advance p) (s.nextSize n) [s] := by
  intro tm tail
  simp only [List.singleton_append,script,List.append_nil]

theorem Ends.join (h : Ends p n q m ss) (g : Ends q m u v ts) :
    Ends p n u v (ss ++ ts) := by
  intro tm tail
  rw [List.append_assoc,h,h,g,List.append_assoc]

theorem Segment.skip (tm p n : Nat) (σ : Vars) :
    Segment tm 1 p n p n σ [] σ [] := ⟨empty tm σ,Ends.nil p n⟩

theorem Segment.join (h : Segment tm k p n q m σ b τ ss)
    (g : Segment tm j q m u v τ z ξ ts) : Segment tm (k+j) p n u v σ (b ++ z) ξ (ss ++ ts) :=
  ⟨(append h.run g.run).change le_rfl rfl (h.ends tm ts).symm,h.ends.join g.ends⟩

theorem Segment.one (h : Does tm k σ e τ (s.effects tm p n)) :
    Segment tm (k+1) p n (s.advance p) (s.nextSize n) σ [e] τ [s] :=
  ⟨(single h).change le_rfl rfl (by simp [script]),Ends.one s p n⟩

theorem Segment.prepend (h : Does tm j ξ e σ []) (g : Segment tm k p n q m σ b τ ss) :
    Segment tm (max j k + 1) p n q m ξ (e::b) τ ss := ⟨cons h g.run,g.ends⟩

theorem Segment.more (h : Segment tm k p n q m σ b τ ss) (hk : k ≤ j) :
    Segment tm j p n q m σ b τ ss := ⟨h.run.more hk,h.ends⟩

theorem Phase.join (h : Phase tm k p n q m b ss)
    (g : Phase tm j q m u v z ts) : Phase tm (k+j) p n u v (b ++ z) (ss ++ ts) := by
  intro acc ps xs hc
  obtain ⟨ys,hy,ha⟩ := h acc ps xs hc
  obtain ⟨zs,hz,hb⟩ := g acc ps ys hy
  exact ⟨zs,hz,ha.join hb⟩

theorem Phase.more (h : Phase tm k p n q m b ss) (hk : k ≤ j) :
    Phase tm j p n q m b ss := by
  intro acc ps xs hc
  obtain ⟨ys,hy,ha⟩ := h acc ps xs hc
  exact ⟨ys,hy,ha.more hk⟩

theorem Phase.skip (tm p n : Nat) : Phase tm 1 p n p n [] [] := by
  intro acc ps xs hc
  exact ⟨xs,hc,Segment.skip ..⟩

def squeezeTo (a : Nat) := yset "buf_len" (ycall "squeeze_to" [yvar "buf_len",ylit a])

theorem Phase.challenge (p : Nat) (ht : tm < cap) (hn : n < cap) (ha : a < cap) :
    Phase tm 3 p n p 32 [squeezeTo a] [.challenge a] := by
  intro acc ps xs hc
  exact ⟨xs,hc,Segment.one (s := .challenge a) (hc.challenge ht hn ha)⟩

def absorbCopy (d : Nat) : Block :=
  [ yset "buf_len" (ycall "common_uncompressed_g1" [yvar "buf_len",yvar "proof_cptr"])
  , yexpr (yop .calldatacopy [ylit d,yvar "proof_cptr",ylit 128])
  , yset "proof_cptr" (yop .add [yvar "proof_cptr",ylit 128]) ]

theorem Phase.absorb (ht : tm+n < cap) (hp : p+96 < cap) (hd : d < cap) :
    Phase tm 6 p n (p+128) (n+128) (absorbCopy d) [.point d] := by
  intro acc ps xs hc
  refine ⟨xs,hc,?_,Ends.one (.point d) p n⟩
  exact cons (hc.point ht hp) (cons (copy tm hc.proof (by omega) hd (literal _ _))
    (single (hc.inc_proof 128)))

def cutAt (d a : Nat) : Block :=
  [ squeezeTo d
  , yexpr (yop .mstore [ylit d,yop .and [yop .mload [ylit d],ylit (2^128-1)]])
  , yexpr (yop .mstore [ylit a,yvar "proof_cptr"]) ]

theorem Phase.cut (ht : tm < cap) (hn : n < cap) (hd : d < cap) (ha : a < cap) (p : Nat) :
    Phase tm 7 p n p 32 (cutAt d a) [.cut d a p] := by
  intro acc ps xs hc
  refine ⟨xs,hc,?_,Ends.one (.cut d a p) p n⟩
  exact cons (hc.challenge ht hn hd) <| cons
    (store tm hd (fun f => literal _ _ (f+2)) (masked _ hd))
    (single (store tm ha (fun f => literal _ _ (f+2)) (fun f => variable_eq hc.proof (f+2))))

#assert_axioms Phase.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Phase.cut [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
