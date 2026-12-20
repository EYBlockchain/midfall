import Midfall.Compiler.Coverage.Vm.OptCalls

/-! Evaluate each typed argument expression with the optimized runner and add its weighted contribution to the main bucket. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned.Script

open Midfall Midfall.Halo2 Midfall.Assumptions
open Midfall.Lowering (FrR)
open YulSemantics.EVM (U256 Op evm)
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus
  unary binary ternary read arguments plus times effect update popScope restore)
open Direct (num word Build Layout Tree Write)
open Direct.Structured (Bindings Output)
open Formal (form scalar)
open Optimized (Stack run step one evaluate testWord localValue bindOne assignOne discard invoke
  initial outputs find scopeFind)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {c : Optimized.Context} {sc inner : Stack} {s t u v : Machine}
  {d k n p : Nat} {a b e : Expr} {x y z w : Value} {f : Op} {q : U256}
  {i : String} {vs : Locals} {xs ys ws : Cells}
  {j : Stmt} {body pre tail : Block} {code : Code} {r' : Vm.Term}
  {α β γ : Coeff} {B : Bindings} {O : Output} {db : Build} {L : Layout}

open Optimized.Emit (letOne assign load put add mul neg eachWord modulusAt)
open Interpret (nat_word)
variable {j' h : Nat} {X Y : Vm.Term}
open Optimized.Emit (Stats Generated identityName)
variable {compact : Bool} {st : Stats} {g : Generated} {es : List Expr}
  {fs : Block} {fn : String} {ps rs : List String}
open Optimized.Emit (zeroWords powerHelper sumHelper argumentDecl)
open CompactDirect (convolution)
variable {rows : Direct.Gates} {r₀ : Direct.Identity FrR}
variable {as bs ds : List Coeff} {m : Nat}
variable {cp xp yp row col : Nat} {out : Value}
open Direct.Structured (start modified Supported)
open Optimized (context consts Allowed)
variable {l : Vm.Plan} {u₀ : FrR} {bucket bucket' : Option Nat}
open Interpret (Written)
open Vm.Execution (vkBase)
open Direct (pool)
open Syntax.Access (OptimizerInput)
open Vm.Execution (Stream horner nativeRows)
variable {A A' : Option Nat → Coeff} {τ : Stream} {ts : List Vm.Term}

open Direct.Structured (asTree covered)
open Writes (depth Good)

theorem prime (hd : 1 ≤ d) : Eval c sc s (num r) (.lit modulus) d := Eval.imm _ hd

theorem term (hi : Writes.Image l B db) (h : Internal db s.writes) (hx : covered B X = true) :
    Computes (context db B) sc s (asTree X).emit (form X) (depth (asTree X)) := by
  induction X with
  | lit v =>
    rw [asTree,Tree.emit,frWord_toNat Vm.Execution.r_bound]
    exact Computes.lit v
  | load u =>
    obtain ⟨i,p⟩ := u
    obtain ⟨rfl,hp,hm⟩ := of_decide_eq_true
      (show decide (i = 0 ∧ p < 2^256 ∧ p ∈ B.addresses) = true from hx)
    exact (At.expr (s := s) (h.input hi hm) hp).computes
  | add X Y ih jh =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hx
    exact (((ih hx).mono (le_max_left _ (depth (asTree Y)))).add
      ((jh hy).mono (le_max_right _ _)) (prime ((Writes.positive _).trans (le_max_left _ _)))).computes
  | mul X Y ih jh =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hx
    exact (((ih hx).mono (le_max_left _ (depth (asTree Y)))).mul
      ((jh hy).mono (le_max_right _ _)) (prime ((Writes.positive _).trans (le_max_left _ _)))).computes
  | neg X ih => exact ((ih hx).neg (prime (Writes.positive _))).computes

theorem weightedTerm (h : Geometry l db B O fs) (hb : Board db xs db.layout.count A)
    (hx : Good B 400 X) (hk : k < db.layout.count) (vs : Locals) (sc : Stack) :
    ∃ ys, Board db ys db.layout.count (fun i => A i + credit none (form X) k i) ∧
      Exec (context db B) sc ⟨vs,xs⟩
        (.stmt (Direct.addTo db.layout none k (asTree X)).emit) ⟨vs,ys⟩ 403 := by
  let c := context db B
  let σ : Machine := ⟨vs,xs⟩
  have hw := h.bounds.addresses.main.2
  have hp := (h.bounds.addresses.power hk).2
  have ht := hb.buckets none List.mem_cons_self
  have hh := At.expr (c := c) (sc := sc) (s := σ) ht.read (by change db.layout.state < _; omega)
  have hy := At.expr (c := c) (sc := sc) (s := σ) (hb.powers _ hk).read (by omega)
  have hz := (term (s := σ) (sc := sc) h.image hb.internal hx.1).mono hx.2
  have hu := (hy.computes.mono (by decide : 2 ≤ 400)).mul hz (prime (by decide))
  have hg := (hh.computes.mono (by decide : 2 ≤ 401)).add hu.computes (prime (by decide))
  obtain ⟨Y,he,hr⟩ := hg.put (by decide) h.aligned hw
  exact ⟨_,hb.add h.supported.1 List.mem_cons_self he,hr⟩

#assert_axioms prime [propext, Classical.choice, Quot.sound] native []
#assert_axioms term [propext, Classical.choice, Quot.sound] native []
#assert_axioms weightedTerm [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
