import Midfall.Compiler.Coverage.Vm.OptFinish

/-! The validator's native operand coverage check succeeds even after folding constant and neutral terms. -/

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
open Writes (Good Suitable)

open Direct.Structured (covered)
open Optimized (covers)

theorem covered_add (hx : covered B X = true) (hy : covered B Y = true) :
    covered B (plus X Y) = true := by
  unfold plus
  split <;> try split
  all_goals first | exact hx | exact hy | rfl | exact Bool.and_eq_true_iff.mpr ⟨hx,hy⟩

theorem covered_mul (hx : covered B X = true) (hy : covered B Y = true) :
    covered B (Vm.Execution.times X Y) = true := by
  unfold Vm.Execution.times
  split <;> try split
  all_goals try split
  all_goals first | exact hx | exact hy | rfl | exact Bool.and_eq_true_iff.mpr ⟨hx,hy⟩

theorem covered_expr (h : Geometry l db B O fs) {z : Optimized.Formula} (hz : genuine db z) :
    covered B (Vm.Execution.gate B.input z) = true := by
  induction z with
  | constant | simpleSelector => rfl
  | slot s =>
    obtain ⟨r,hr,hl⟩ := hz s List.mem_cons_self
    obtain ⟨hp,he⟩ := h.supported.2.2.2.2.1 r hr s hl
    have hh := (h.image.input_free hp).2.1
    rw [Vm.Execution.gate,he]
    exact decide_eq_true (show 0 = 0 ∧ db.layout.ptr s < 2^256 ∧ db.layout.ptr s ∈ B.addresses from
      ⟨rfl,by omega,hp⟩)
  | negated z ih => exact ih hz
  | sum x y hx hy =>
    obtain ⟨h₁,h₂⟩ := genuine.sum.mp hz
    exact covered_add (hx h₁) (hy h₂)
  | product x y hx hy =>
    obtain ⟨h₁,h₂⟩ := genuine.product.mp hz
    exact covered_mul (hx h₁) (hy h₂)

theorem covers_all (h : Geometry l db B O fs) : covers db B O = true := by
  rw [covers,nativeRows,List.all_append,Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact covered_expr h (z := r.2) (fun _ hl => ⟨r,hr,hl⟩)
  · rw [List.all_map]
    exact h.supported.2.2.2.2.2

#assert_axioms covered_add [propext, Classical.choice, Quot.sound] native []
#assert_axioms covered_mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms covered_expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms covers_all [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
