import Midfall.Compiler.Coverage.Vm.OptLookups

/-! The ordered gate functions resolve at every call site. Function declarations step over in linear fuel with no changes to the store or local environment. -/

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

theorem numbers_at (hr : rows[k]? = some r₀) (hx : es[k]? = some e) :
    Contains (numbered db compact rows es n) (gate db compact r₀.1 e (n+k)) := by
  induction k generalizing n rows es with
  | zero =>
    cases rows with
    | nil => contradiction
    | cons r rs =>
      obtain rfl := Option.some.inj hr
      cases es with
      | nil => contradiction
      | cons x es =>
        obtain rfl := Option.some.inj hx
        exact numbers_here
  | succ k ih =>
    cases rows with
    | nil => contradiction
    | cons r rs =>
      cases es with
      | nil => contradiction
      | cons x es =>
        have hh := ih (rows := rs) (es := es) (n := n+1) hr hx
        have hne : identityName n ≠ identityName (n + k.succ) := by
          intro h
          have := name_inj h
          omega
        rw [show n+1+k = n+k.succ by omega] at hh
        rw [numbered_cons,gate,gate,Contains,find_cons,ite_eq_right hne]
        exact hh

def Entries (db : Build) (compact : Bool) (sc : Stack)
    (n : Nat) (rows : Direct.Gates) (es : List Expr) :=
  ∀ k r e, rows[k]? = some r → es[k]? = some e →
    Named sc (gate db compact r.1 e (n+k))

theorem Entries.head (h : Entries db compact sc n (r₀ :: rows) (e :: es)) :
    Named sc (gate db compact r₀.1 e n) := h 0 _ _ rfl rfl

theorem Entries.next (h : Entries db compact sc n (r₀ :: rows) (e :: es)) :
    Entries db compact sc (n+1) rows es := by
  intro k r x hr hx
  rw [show n+1+k = n+k.succ by omega]
  exact h k.succ r x hr hx

theorem entries : Entries db compact [Tuned.body db fs compact st es] 0 db.gs es := by
  intro k r x hr hx
  have hh : Contains (helpers db compact st ++ definitions db compact es)
      (gate db compact r.1 x (0+k)) := by
    refine Contains.segment (numbers_at (n := 0) hr hx) ?_
    intro fn ps rs block he
    rw [gate] at he
    cases he
    exact helpers_miss _
  exact ((((hh.append _).append _).append _).append _).named

def Declarations (body : Block) :=
  ∀ j ∈ body, ∃ fn ps rs b, j = .funDef fn ps rs b

theorem Declarations.run (h : Declarations body) :
    Exec c sc s (.stmts body) s (body.length + 1) := by
  induction body with
  | nil => exact Exec.nil
  | cons j body ih =>
    obtain ⟨fn,ps,rs,b,rfl⟩ := h j List.mem_cons_self
    have hh := ih (fun _ hj => h _ (List.mem_cons_of_mem _ hj))
    rw [List.length_cons]
    exact ((Exec.declaration _ _ _ _).cons hh).mono (by omega)

theorem helpers_decl : Declarations (helpers db compact st) := by
  unfold helpers
  split_ifs <;> simp only [Declarations,List.forall_mem_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true] <;> repeat' constructor

theorem definitions_decl : Declarations (definitions db compact es) := by
  intro j hj
  obtain ⟨⟨⟨r,x⟩,i⟩,_,rfl⟩ := List.mem_map.mp hj
  exact ⟨_,_,_,_,rfl⟩

theorem decl : Declarations
    (helpers db compact st ++ definitions db compact es ++ [argumentDecl db fs]) := by
  simp only [Declarations,List.forall_mem_append,List.mem_singleton,forall_eq]
  exact ⟨⟨helpers_decl,definitions_decl⟩,_,_,_,_,rfl⟩

#assert_axioms numbers_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Entries.head [propext, Classical.choice, Quot.sound] native []
#assert_axioms Entries.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms entries [propext, Classical.choice, Quot.sound] native []
#assert_axioms Declarations.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms helpers_decl [propext, Classical.choice, Quot.sound] native []
#assert_axioms definitions_decl [propext, Classical.choice, Quot.sound] native []
#assert_axioms decl [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
