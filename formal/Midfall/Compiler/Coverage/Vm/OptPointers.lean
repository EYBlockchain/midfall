import Midfall.Compiler.Coverage.Vm.OptDotRun
import Midfall.Compiler.Coverage.Vm.OptMatrixRun

/-! Absolute and scratch-relative addresses give the same call arguments. Both helper calls preserve their result polynomials when used as expressions. -/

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

structure Environment (db : Build) (compact : Bool) (vs : Locals) : Prop where
  modulus : localValue vs "qo_r" = some (.lit Vm.Execution.modulus)
  base : compact = true →
    localValue vs "qc_temp" = some (.lit (word (db.layout.power db.layout.count)))

theorem Environment.address (h : Environment db compact s.vars) (p : Nat) :
    Eval c sc s (pointer db compact p) (.lit (word p)) 2 := by
  cases compact with
  | false => exact Eval.imm _ (by decide)
  | true =>
    have hv := Eval.at_local (c := c) (sc := sc) (s := s) (h.base rfl)
    rw [pointer,ite_eq_left rfl,CompactDirect.address]
    split
    · rename_i he
      rw [he]
      exact hv.mono (by decide)
    · split
      · rename_i hl
        have hh := Nat.add_sub_of_le (Nat.le_of_lt hl)
        have he : Eval c sc s (.var "qc_temp")
            (.lit (word (p + (db.layout.power db.layout.count - p)))) 1 := by rw [hh]; exact hv
        exact he.subtract (Eval.literal _)
      · rename_i hh
        have he := hv.addNat (Eval.literal (p-db.layout.power db.layout.count))
        rw [Nat.add_sub_of_le (Nat.le_of_not_lt hh)] at he
        exact he

theorem span_dot (h : Reads db c s.writes) (he : Environment db compact s.vars)
    (hf : Named sc (sumHelper db.layout))
    (ha : Span c s.writes p as) (hb : Span c s.writes m bs) (h₁ : as.length = n)
    (h₂ : bs.length = n) (hn : n ≤ 256) :
    Computes c sc s (sumCall db compact p m n) (Tuned.inner as bs) 269 := by
  obtain ⟨y,hv,hr⟩ := dotCall hf h ha hb h₁ h₂ hn
  refine ⟨y,?_,.of_repr hv⟩
  apply Eval.call _ hr
  exact .cons ((he.address _).mono (by decide))
    (.cons ((he.address _).mono (by decide)) (.cons (Eval.imm _ (by decide)) .nil))

theorem span_matrix (h : Reads db c s.writes) (he : Environment db true s.vars)
    (hf : Named sc (convolution db.layout)) (hc : Span c s.writes cp ds)
    (ha : Span c s.writes xp as) (hb : Span c s.writes yp bs) (h₀ : ds.length = 2*n-1)
    (h₁ : as.length = n) (h₂ : bs.length = n) (hn : n ≤ 32) :
    Computes c sc s (matrix db cp xp yp n) (product ds as bs) 83 := by
  obtain ⟨y,hv,hr⟩ := matrixCall hf h hc ha hb h₀ h₁ h₂ hn
  refine ⟨y,?_,.of_repr hv⟩
  apply Eval.call _ hr
  exact .cons ((he.address _).mono (by decide))
    (.cons ((he.address _).mono (by decide))
      (.cons ((he.address _).mono (by decide)) (.cons (Eval.imm _ (by decide)) .nil)))

theorem call_dot (h : Reads db c s.writes) (he : Environment db compact s.vars)
    (hf : Named sc (sumHelper db.layout))
    (ha : View db p as) (hb : View db m bs) (h₁ : as.length = n)
    (h₂ : bs.length = n) (hn : n ≤ 256) :
    Computes c sc s (sumCall db compact p m n) (Tuned.inner as bs) 269 := span_dot h he hf (h.span ha) (h.span hb) h₁ h₂ hn

theorem call_matrix (h : Reads db c s.writes) (he : Environment db true s.vars)
    (hf : Named sc (convolution db.layout)) (hc : View db cp ds)
    (ha : View db xp as) (hb : View db yp bs) (h₀ : ds.length = 2*n-1)
    (h₁ : as.length = n) (h₂ : bs.length = n) (hn : n ≤ 32) :
    Computes c sc s (matrix db cp xp yp n) (product ds as bs) 83 := span_matrix h he hf (h.span hc) (h.span ha) (h.span hb) h₀ h₁ h₂ hn

#assert_axioms span_dot [propext, Classical.choice, Quot.sound] native []
#assert_axioms span_matrix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Environment.address [propext, Classical.choice, Quot.sound] native []
#assert_axioms call_dot [propext, Classical.choice, Quot.sound] native []
#assert_axioms call_matrix [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
