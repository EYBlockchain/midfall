import Midfall.Compiler.Coverage.Vm.OptBoard

/-! The clear procedure initializes all selector words, including the zero-selector case, and leaves no live local variables. -/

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

def clearBody : Block := [put (add (.var "qo_dst") (.var "qo_i")) (num 0)]

def clearLocals (db : Build) : Locals :=
  [("qo_dst",.lit (word db.layout.selector)),("qo_n",.lit (word (32*db.layout.columns.length)))]

structure Cleared (db : Build) (xs : Cells) (j : Nat) : Prop where
  internal : Internal db xs
  zero : ∀ i < j, Written xs (db.layout.selector+32*i) 0

def clearLoop (db : Build) (j : Nat) (s : Machine) : Prop :=
  s.vars = clearLocals db ∧ Cleared db s.writes j

theorem zero_term : form ((Value.lit 0).reduce) = 0 := Interpret.Represents.zero.2

theorem clearStep (h : Geometry l db B O fs)
    (hj : j' < db.layout.columns.length) (hs : clearLoop db j' s) (sc : Stack) :
    ∃ t, clearLoop db (j'+1) t ∧
      Exec c sc (cursor "qo_i" j' s) (.stmt (.block clearBody)) (cursor "qo_i" j' t) 5 := by
  obtain ⟨vs,xs⟩ := s
  obtain ⟨rfl,hx⟩ := hs
  obtain ⟨hi,hb,hp⟩ := h.column hj
  let p := db.layout.selector+32*j'
  let t : Machine := ⟨clearLocals db,(p,(Value.lit 0).reduce) :: xs⟩
  let σ := cursor "qo_i" j' (⟨clearLocals db,xs⟩ : Machine)
  have he : Eval c (clearBody :: sc) σ (add (.var "qo_dst") (.var "qo_i"))
      (.lit (word p)) 2 := (Eval.at_local rfl).addNat (Eval.at_local rfl)
  have hw := Exec.store he (Eval.imm 0 (by decide)) (nat_word (by unfold p; omega))
    Interpret.Represents.zero.1 (by unfold p; have := h.selector; omega) hb
  refine ⟨t,⟨rfl,hx.internal.cons hi hp,?_⟩,hw.single.same rfl⟩
  intro i hi
  by_cases he : i = j'
  · subst i
    exact Written.push zero_term
  · exact (hx.zero i (by omega)).frame (by unfold p; omega)

theorem clearCalc (h : Geometry l db B O fs) (c : Optimized.Context) (sc : Stack) :
    ∃ xs, Cleared db xs db.layout.columns.length ∧
      Exec c sc ⟨clearLocals db,[]⟩
        (.stmt (.block [eachWord "qo_i" (.var "qo_n") clearBody]))
        ⟨clearLocals db,xs⟩ 136 := by
  let code := [eachWord "qo_i" (.var "qo_n") clearBody]
  have hi : clearLoop db 0 ⟨clearLocals db,[]⟩ :=
    ⟨rfl,.nil,by intro _ hi; omega⟩
  have hn := h.bounds.selectors
  obtain ⟨⟨vs,xs⟩,⟨hv,hx⟩,hr⟩ := each (c := c) (sc := code :: sc)
    (i := "qo_i") (e := .var "qo_n") (body := clearBody) (d := 5)
    (n := db.layout.columns.length) (by decide) (by omega) hi
    (by rintro _ _ ⟨vs,_⟩ ⟨hv,_⟩; change vs = _ at hv; subst vs; exact Eval.at_local rfl)
    (fun _ hj _ hs => clearStep h hj hs _)
    (by intro t ht; rw [ht.1])
  change vs = _ at hv
  subst vs
  exact ⟨xs,hx,hr.single.scope.mono (by omega)⟩

theorem clearCall (h : Geometry l db B O fs) (hf : Named sc zeroWords) (c : Optimized.Context) :
    ∃ xs, Cleared db xs db.layout.columns.length ∧
      Exec c sc ⟨[],[]⟩
        (.stmt (Optimized.Emit.clear db.layout.selector db.layout.columns.length))
        ⟨[],xs⟩ 137 := by
  obtain ⟨inner,hf⟩ := hf
  obtain ⟨xs,hx,hr⟩ := clearCalc h c inner
  have hc := Call.of_block (vals := [.lit (word db.layout.selector),
    .lit (word (32*db.layout.columns.length))]) (results := []) hf rfl hr rfl
  exact ⟨xs,hx,Exec.call (.cons (Eval.imm _ (by decide))
    (.cons (Eval.imm _ (by decide)) .nil)) hc⟩

#assert_axioms zero_term [propext, Classical.choice, Quot.sound] native []
#assert_axioms clearStep [propext, Classical.choice, Quot.sound] native []
#assert_axioms clearCalc [propext, Classical.choice, Quot.sound] native []
#assert_axioms clearCall [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
