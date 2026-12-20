import Midfall.Compiler.Coverage.Vm.OptNames

/-! Identifiers for numbered gate functions, fixed helpers and the argument procedure resolve to the exact declarations generated in the enclosing block. -/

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

theorem helpers_outside
    (hz : "qo_clear" ≠ fn) (hp : "qo_pow5" ≠ fn)
    (hs : "qo_sum_exprs" ≠ fn) (hc : "qc_conv" ≠ fn) :
    scopeFind (helpers db compact st) fn = none := by
  unfold helpers
  split_ifs <;>
    simp only [List.append_nil,List.cons_append,List.nil_append,zeroWords,powerHelper,sumHelper,
      convolution,find_cons,ite_eq_right hz,ite_eq_right hp,ite_eq_right hs,ite_eq_right hc] <;> rfl

theorem helpers_miss (j : Nat) :
    scopeFind (helpers db compact st) (identityName j) = none := by
  apply helpers_outside
  all_goals exact Ne.symm (Outside.different (by unfold Outside; decide) _)

theorem helpers_arguments :
    scopeFind (helpers db compact st) "qo_arguments" = none :=
  helpers_outside (by decide) (by decide) (by decide) (by decide)

theorem numbers_outside (hf : Outside fn) :
    scopeFind (numbered db compact rows es n) fn = none := by
  induction rows generalizing n es with
  | nil => rfl
  | cons r rs ih =>
    cases es with
    | nil => rfl
    | cons x es =>
      rw [numbered_cons,gate,find_cons,ite_eq_right (hf.different n)]
      exact ih

theorem numbers_here :
    Contains (numbered db compact (r₀ :: rows) (e :: es) n) (gate db compact r₀.1 e n) := by
  rw [numbered_cons,gate,Contains,find_cons,ite_eq_left rfl]

theorem arguments_here :
    Contains (helpers db compact st ++ definitions db compact es ++ [argumentDecl db fs])
      (argumentDecl db fs) := by
  apply Contains.segment
  · rfl
  · intro fn ps rs block he
    rw [argumentDecl] at he
    cases he
    rw [find_append,helpers_arguments]
    exact numbers_outside (n := 0) outside_arguments

structure Helpers (db : Build) (compact : Bool) (st : Stats) (sc : Stack) : Prop where
  clear : Named sc zeroWords
  power : 0 < st.powers → Named sc (powerHelper db.layout)
  dot : 0 < st.dots → Named sc (sumHelper db.layout)
  matrix : compact = true → Named sc (convolution db.layout)

theorem Helpers.push (h : Helpers db compact st sc) (hn : YulSemantics.hoist evm body = []) :
    Helpers db compact st (body :: sc) :=
  ⟨h.clear.push hn,fun hp => (h.power hp).push hn,fun hd => (h.dot hd).push hn,
    fun hc => (h.matrix hc).push hn⟩

theorem helpers_here : Helpers db compact st [Tuned.body db fs compact st es] := by
  have hh {j : Stmt} (h : Contains (helpers db compact st) j) :
      Named [Tuned.body db fs compact st es] j :=
    (((((h.append _).append _).append _).append _).append _).named
  constructor
  · apply hh
    unfold helpers
    split_ifs <;> rfl
  · intro hp
    apply hh
    rw [helpers,ite_eq_left hp]
    split_ifs <;> rfl
  · intro hd
    apply hh
    rw [helpers,ite_eq_left hd]
    split_ifs <;> rfl
  · intro hc
    apply hh
    rw [helpers,ite_eq_left hc]
    split_ifs <;> rfl

theorem arguments_named :
    Named [Tuned.body db fs compact st es] (argumentDecl db fs) :=
  (((arguments_here.append _).append _).append _).named

#assert_axioms helpers_outside [propext, Classical.choice, Quot.sound] native []
#assert_axioms helpers_miss [propext, Classical.choice, Quot.sound] native []
#assert_axioms helpers_arguments [propext, Classical.choice, Quot.sound] native []
#assert_axioms numbers_outside [propext, Classical.choice, Quot.sound] native []
#assert_axioms numbers_here [propext, Classical.choice, Quot.sound] native []
#assert_axioms arguments_here [propext, Classical.choice, Quot.sound] native []
#assert_axioms Helpers.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms helpers_here [propext, Classical.choice, Quot.sound] native []
#assert_axioms arguments_named [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
