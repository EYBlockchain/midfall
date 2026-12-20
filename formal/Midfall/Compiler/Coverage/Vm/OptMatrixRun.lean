import Midfall.Compiler.Coverage.Vm.OptMatrixRow

/-! The compact convolution function returns the ordered matrix product and preserves the store. Its two bounded loops fit eighty-two recursive steps. -/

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

def matrixBody : Block :=
  [letOne "qc_x" (load (add (.var "qc_xs") (.var "qc_i"))),
   letOne "qc_s" (num 0),
   eachWord "qc_j" (.var "qc_n") rowBody,
   assign "qc_out" (Optimized.Emit.plus (.var "qc_out") (mul (.var "qc_x") (.var "qc_s")))]

def matrixLoop (cp xp yp n : Nat) (ds as bs : List Coeff) (xs : Cells)
    (row : Nat) (s : Machine) : Prop :=
  ∃ acc, s = matrixState cp xp yp n xs acc ∧
    Interpret.Represents acc (partialSum (rowAt ds as bs n) row)

theorem matrixStep (h : Reads db c xs) (hc : Span c xs cp ds) (ha : Span c xs xp as)
    (hb : Span c xs yp bs) (h₀ : ds.length = 2*n-1) (h₁ : as.length = n)
    (h₂ : bs.length = n) (hn : n ≤ 32) (hi : row < n)
    (hs : matrixLoop cp xp yp n ds as bs xs row s) (sc : Stack) :
    ∃ t, matrixLoop cp xp yp n ds as bs xs (row+1) t ∧
      Exec c sc (cursor "qc_i" row s) (.stmt (.block matrixBody)) (cursor "qc_i" row t) 46 := by
  obtain ⟨acc,rfl,hacc⟩ := hs
  let σ := cursor "qc_i" row (matrixState cp xp yp n xs acc)
  have he : Eval c (matrixBody :: sc) σ (add (.var "qc_xs") (.var "qc_i"))
      (.lit (word (xp+32*row))) 2 := (Eval.at_local rfl).addNat (Eval.at_local rfl)
  obtain ⟨x,hx,hv⟩ := index_legal ha (by omega) he
  let tmp : Machine := ⟨("qc_x",x) :: σ.vars,xs⟩
  have hz := Exec.letVal (Eval.literal (c := c) (sc := matrixBody :: sc) (s := tmp) 0) "qc_s"
  obtain ⟨y,hy,hr⟩ := rowCalc h hc hb h₀ h₂ hi hn xp acc x (matrixBody :: sc)
  let τ := rowState cp xp yp n row xs acc x y
  have hh := Computes.var (c := c) (sc := matrixBody :: sc) (s := τ) (i := "qc_x") rfl
    (.of_repr hv) le_rfl
  have hg := Computes.var (c := c) (sc := matrixBody :: sc) (s := τ) (i := "qc_s") rfl
    (.of_repr hy) le_rfl
  have hp := hh.mul hg (Eval.at_local (i := "qo_r") rfl)
  have ho := Computes.var (c := c) (sc := matrixBody :: sc) (s := τ) (i := "qc_out") rfl
    (.of_repr hacc) (by decide : 1 ≤ 2)
  obtain ⟨out,hv',hq⟩ := ho.add hp.computes (Eval.var (i := "qo_r") rfl (by decide))
  let t := matrixState cp xp yp n xs out
  have hu := Exec.assign hv' (i := "qc_out") (vs := (rowState cp xp yp n row xs out x y).vars) rfl
  have hrun := (Exec.letVal hx "qc_x").cons (hz.cons (hr.cons hu.single))
  exact ⟨t,⟨out,rfl,by rw [partial_succ]; exact hq⟩,hrun.scope⟩

theorem matrixCalc (h : Reads db c xs) (hc : Span c xs cp ds) (ha : Span c xs xp as)
    (hb : Span c xs yp bs) (h₀ : ds.length = 2*n-1) (h₁ : as.length = n)
    (h₂ : bs.length = n) (hn : n ≤ 32) (sc : Stack) :
    ∃ out, Interpret.Represents out (product ds as bs) ∧
      Exec c sc ⟨matrixLocals cp xp yp n (.lit 0),xs⟩
        (.stmt (.block [modulusAt db.layout,eachWord "qc_i" (.var "qc_n") matrixBody]))
        ⟨matrixLocals cp xp yp n out,xs⟩ 82 := by
  let code := [modulusAt db.layout,eachWord "qc_i" (.var "qc_n") matrixBody]
  have hi : matrixLoop cp xp yp n ds as bs xs 0 (matrixState cp xp yp n xs (.lit 0)) :=
    ⟨_,rfl,Interpret.Represents.zero⟩
  have hh := each (c := c) (sc := code :: sc) (i := "qc_i") (e := .var "qc_n")
    (body := matrixBody) (d := 46) (by decide) (by omega) hi
    (by rintro _ _ _ ⟨_,rfl,_⟩; exact Eval.at_local rfl)
    (fun _ hi _ hs => matrixStep h hc ha hb h₀ h₁ h₂ hn hi hs _)
    (by rintro _ ⟨_,rfl,_⟩; rfl)
  obtain ⟨t,⟨out,rfl,ho⟩,hr⟩ := hh
  rw [product_eq ds h₁ h₂] at ho
  have hg := (h.modulus (code :: sc) (matrixLocals cp xp yp n (.lit 0))).cons hr.single
  exact ⟨out,ho,hg.scope.mono (by omega)⟩

theorem matrixCall (hf : Named sc (convolution db.layout)) (h : Reads db c xs)
    (hc : Span c xs cp ds) (ha : Span c xs xp as) (hb : Span c xs yp bs)
    (h₀ : ds.length = 2*n-1) (h₁ : as.length = n) (h₂ : bs.length = n) (hn : n ≤ 32) :
    ∃ y, Interpret.Represents y (product ds as bs) ∧ Call c sc xs "qc_conv"
      [.lit (word cp),.lit (word xp),.lit (word yp),.lit (word (32*n))] [y] xs 82 := by
  obtain ⟨inner,hf⟩ := hf
  obtain ⟨out,hv,he⟩ := matrixCalc h hc ha hb h₀ h₁ h₂ hn inner
  exact ⟨out,hv,Call.of_block
    (vals := [.lit (word cp),.lit (word xp),.lit (word yp),.lit (word (32*n))])
    (results := [out]) hf rfl he rfl⟩

#assert_axioms matrixStep [propext, Classical.choice, Quot.sound] native []
#assert_axioms matrixCalc [propext, Classical.choice, Quot.sound] native []
#assert_axioms matrixCall [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
