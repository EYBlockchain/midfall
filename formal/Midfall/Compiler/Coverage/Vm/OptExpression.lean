import Midfall.Compiler.Coverage.Vm.OptPointers

/-! Execute every derived gate expression against the optimized symbolic interpreter with a budget linear in the original gate's node count. -/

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
  {j : Stmt} {body pre post tail : Block} {code : Code} {r' : Vm.Term}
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

theorem computes (h : Reads db c s.writes) (he : Environment db compact s.vars)
    (hf : Helpers db compact st sc) (hd : Derives db compact st d e α) :
    Computes c sc s e α (270 + 2*d) := by
  induction hd with
  | lit v => exact (Computes.lit v).mono (by decide)
  | read hl =>
    have hw := (hl.word h.valid).2
    exact (At.expr (s := s) (h.input hl) (by omega)).computes.mono (by decide)
  | plus _ _ hx hy =>
    exact (hx.add hy (Eval.var he.modulus (by omega))).computes.mono (by omega)
  | mul _ _ hx hy =>
    exact (hx.mul hy (Eval.var he.modulus (by omega))).computes.mono (by omega)
  | neg _ hx =>
    exact (hx.neg (Eval.var he.modulus (by omega))).computes.mono (by omega)
  | sub _ hx => exact (hx.sub (Eval.var he.modulus (by omega))).mono (by omega)
  | @power d e a hp _ hx =>
    obtain ⟨x,he,hv⟩ := hx
    obtain ⟨y,hr,hc⟩ := fifthCall (hf.power hp) h hv
    have hh := Eval.call (Args.cons he .nil) (hc.mono (by omega))
    exact ⟨y,hh.mono (by omega),.of_repr hr⟩
  | dot hp ha hb h₁ h₂ _ hn =>
    exact (call_dot h he (hf.dot hp) ha hb h₁ h₂ hn).mono (by decide)
  | conv hk hc ha hb h₀ h₁ h₂ _ hn =>
    exact (call_matrix h (hk ▸ he) (hf.matrix hk) hc ha hb h₀ h₁ h₂ hn).mono (by decide)
  | mono _ hd hx => exact hx.mono (by omega)

#assert_axioms computes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
