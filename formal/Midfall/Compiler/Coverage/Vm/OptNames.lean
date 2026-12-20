import Midfall.Compiler.Coverage.Vm.OptEach
import Midfall.Compiler.Coverage.SyntaxUpper

/-! Lexical helper lookup inside a generated optimized block. Identity names are injective and are distinct from the fixed helper names. -/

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

open YulSemantics (FDecl)

def Named (sc : Stack) : Stmt → Prop
  | .funDef n ps rs b => ∃ sc', find sc n = some (⟨ps,rs,b⟩,sc')
  | _ => False

def Contains (b : Block) : Stmt → Prop
  | .funDef n ps rs body => scopeFind b n = some ⟨ps,rs,body⟩
  | _ => False

theorem Contains.named (h : Contains body j) : Named (body :: sc) j := by
  cases j <;> try contradiction
  rw [Contains] at h
  rw [Named]
  exact ⟨_,by rw [Optimized.find,h]⟩

theorem Named.push (h : Named sc j) (hn : YulSemantics.hoist evm body = []) :
    Named (body :: sc) j := by
  cases j <;> try contradiction
  rw [Named] at h ⊢
  obtain ⟨inner,hf⟩ := h
  refine ⟨inner,?_⟩
  rw [Optimized.find,scopeFind,hn]
  exact hf

theorem find_append (pre tail : Block) (fn : String) :
    scopeFind (pre ++ tail) fn = (scopeFind pre fn <|> scopeFind tail fn) := by
  unfold scopeFind YulSemantics.hoist
  rw [List.filterMap_append,List.find?_append]
  cases List.find? _ (List.filterMap _ pre) <;> rfl

theorem Contains.append (h : Contains pre j) (tail : Block) : Contains (pre ++ tail) j := by
  cases j <;> try contradiction
  rw [Contains] at h ⊢
  rw [find_append,h]
  rfl

theorem Contains.segment (h : Contains body j)
    (hn : ∀ fn ps rs block, j = .funDef fn ps rs block → scopeFind pre fn = none) :
    Contains (pre ++ body) j := by
  cases j <;> try contradiction
  rw [Contains] at h ⊢
  rw [find_append,hn _ _ _ _ rfl]
  exact h

theorem name_inj : Function.Injective identityName :=
  Syntax.Constants.series_injective "qo_identity_"

def Outside (fn : String) := fn.toList.take 4 ≠ "qo_i".toList

theorem Outside.different (hf : Outside fn) (n : Nat) : identityName n ≠ fn := by
  rintro rfl
  apply hf
  change ("qo_identity_" ++ toString n).toList.take 4 = _
  rw [String.toList_append]
  rfl

theorem outside_arguments : Outside "qo_arguments" := by unfold Outside; decide

theorem find_cons (n : String) (ps rs : List String) (b tail : Block) (fn : String) :
    scopeFind (.funDef n ps rs b :: tail) fn =
      if n = fn then some ⟨ps,rs,b⟩ else scopeFind tail fn := by
  unfold scopeFind YulSemantics.hoist
  by_cases h : n = fn <;> simp [h]

#assert_axioms Contains.named [propext, Classical.choice, Quot.sound] native []
#assert_axioms Named.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms find_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Contains.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Contains.segment [propext, Classical.choice, Quot.sound] native []
#assert_axioms name_inj [propext, Classical.choice, Quot.sound] native []
#assert_axioms Outside.different [propext, Classical.choice, Quot.sound] native []
#assert_axioms outside_arguments [propext, Classical.choice, Quot.sound] native []
#assert_axioms find_cons [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
