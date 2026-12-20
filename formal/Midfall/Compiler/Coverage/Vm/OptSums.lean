import Midfall.Compiler.Coverage.Vm.OptFifth

/-! Indexed prefixes for the exact loop order of the dot-product and coefficient-matrix helpers. -/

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

noncomputable def index (as : List Coeff) (j : Nat) := (as[j]?).getD 0

noncomputable def partialSum (F : Nat → Coeff) (n : Nat) := ((List.range n).map F).sum

theorem partial_zero (F : Nat → Coeff) : partialSum F 0 = 0 := rfl

theorem partial_succ (F : Nat → Coeff) (j : Nat) :
    partialSum F (j+1) = partialSum F j + F j := by
  simp [partialSum,List.range_succ]

/-- A contiguous sequence of live coefficients. Packed views can reside in scratch. -/
def Span (c : Optimized.Context) (xs : Cells) (p : Nat) (as : List Coeff) : Prop :=
  ∀ i a, as[i]? = some a → Writes.Word (p+32*i) ∧ At c xs (p+32*i) a

theorem Reads.span (h : Reads db c xs) (ha : View db p as) : Span c xs p as := by
  intro i a hi
  exact ⟨(ha _ _ hi).word h.valid,h.input (ha _ _ hi)⟩

theorem index_read (h : Span c xs p as) (hj : j' < as.length) :
    Writes.Word (p+32*j') ∧ At c xs (p+32*j') (index as j') := by
  unfold index
  rw [List.getElem?_eq_getElem hj]
  exact h _ _ (List.getElem?_eq_getElem hj)

theorem index_legal (h : Span c xs p as) (hj : j' < as.length)
    (he : Eval c sc ⟨vs,xs⟩ e (.lit (word (p+32*j'))) d) :
    Reduced c sc ⟨vs,xs⟩ (load e) (index as j') (d+1) := by
  have hh := index_read h hj
  have hw := hh.1.2
  exact At.atExpr hh.2 he (by omega)

noncomputable def dotAt (as bs : List Coeff) (j : Nat) := index as j * index bs j

theorem inner_eq (ha : as.length = n) (hb : bs.length = n) :
    partialSum (dotAt as bs) n = Tuned.inner as bs := by
  unfold partialSum Tuned.inner
  congr 1
  apply List.ext_getElem
  · simp [ha,hb]
  · intro j hj hj'
    rw [List.length_map,List.length_range] at hj
    have hi : j < as.length := by omega
    have hk : j < bs.length := by omega
    rw [List.getElem_map,List.getElem_range,List.getElem_zipWith,dotAt,index,index,
      List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hk]
    rfl

theorem indexed_sum (ha : as.length = n) (F : Coeff × Nat → Coeff) :
    partialSum (fun j => F (index as j,j)) n = (as.zipIdx.map F).sum := by
  unfold partialSum
  congr 1
  apply List.ext_getElem
  · simp [ha]
  · intro j hj hj'
    rw [List.length_map,List.length_range] at hj
    rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_zipIdx,index,
      List.getElem?_eq_getElem (by omega),zero_add]
    rfl

noncomputable def termAt (ds bs : List Coeff) (i j : Nat) :=
  index ds (i+j) * index bs j

noncomputable def rowAt (ds as bs : List Coeff) (n i : Nat) :=
  index as i * partialSum (termAt ds bs i) n

theorem product_eq (ds : List Coeff) (ha : as.length = n) (hb : bs.length = n) :
    partialSum (rowAt ds as bs n) n = product ds as bs := by
  unfold product
  rw [← indexed_sum ha]
  congr 1
  funext i
  unfold rowAt
  dsimp only
  rw [← indexed_sum hb]
  rfl

#assert_axioms partial_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms partial_succ [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reads.span [propext, Classical.choice, Quot.sound] native []
#assert_axioms index_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms index_legal [propext, Classical.choice, Quot.sound] native []
#assert_axioms inner_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms indexed_sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms product_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
