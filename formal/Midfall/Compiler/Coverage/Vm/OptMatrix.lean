import Midfall.Compiler.Coverage.Vm.OptGrid

/-! The checked degree equalities imply exact matrix evaluation, including zeros, repeated products, shifted limbs and sorted axes. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Optimized
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus)
open Direct (Build Layout num word Slot)
open Direct.Structured (Bindings Output)
open Optimized.Emit (Stats Draft Generated Search)
open Syntax.Access (OptimizerInput)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {b : Build} {k : Bool} {opts : Options} {fs : Block} {cs : Source.Table}
  {st : Stats} {g : Generated} {d n i j p q : Nat} {e x y : Expr}
  {es : List Expr} {z : Formula} {s t u : Draft}

open Formal (form scalar)

variable {a a' : Coeff} {z₁ z₂ : Formula} {xs ys ts : List Formula}
  {l : Slot} {v : FrR}

open Qvm (nodes)

open CompactDirect (ordered)
variable {L R : Limb} {P : PairTerm} {ps : List PairTerm}
  {ls rs : List Limb} {m : Convolution}

variable {cs' : List FrR}

theorem indexed (ls : List Limb) (f : Coeff × Nat → Coeff) (g : Limb → Coeff)
    (h : ∀ l i, (l,i) ∈ ls.zipIdx → f (limbValue b l,i) = g l) :
    ((ls.map (limbValue b)).zipIdx.map f).sum = (ls.map g).sum := by
  rw [List.zipIdx_map,List.map_map]
  have he : f ∘ Prod.map (limbValue b) id = (fun t => f (limbValue b t.1,t.2)) := rfl
  rw [he]
  have hm : (ls.zipIdx.map fun t => f (limbValue b t.1,t.2)) = ls.zipIdx.map (g ∘ Prod.fst) :=
    List.map_congr_left fun ⟨l,i⟩ hl => h l i hl
  rw [hm,← List.map_map,List.zipIdx_map_fst]

theorem matrix_eq (h : ∀ l i, (l,i) ∈ ls.zipIdx → ∀ r j, (r,j) ∈ rs.zipIdx →
    cs'[i+j]? = some (coefficient ps l r)) :
    product (cs'.map scalar) (ls.map (limbValue b)) (rs.map (limbValue b)) = grid b ps ls rs := by
  unfold product grid
  apply indexed
  intro l i hl
  dsimp only
  congr 1
  unfold line
  apply indexed
  intro r j hr
  dsimp only
  rw [List.getElem?_map,h _ _ hl _ _ hr]
  rfl

noncomputable def matrixValue (b : Build) (m : Convolution) :=
  product (m.coeffs.map scalar) (m.xs.map (limbValue b)) (m.ys.map (limbValue b))

structure MatrixOk (b : Build) (m : Convolution) : Prop where
  left : Original b (m.xs.map Limb.value)
  right : Original b (m.ys.map Limb.value)
  lower : 2 ≤ m.xs.length
  upper : m.xs.length ≤ 32
  width : m.ys.length = m.xs.length
  count : m.coeffs.length = 2*m.xs.length-1

theorem recognized (ho : options opts) (hz : Original b xs)
    (h : CompactDirect.recognize b opts xs = some m) :
    MatrixOk b m ∧ matrixValue b m = total b xs ∧ 0 < xs.length := by
  unfold CompactDirect.recognize guard at h
  split at h
  · rename_i hsize
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hsize
    rw [pure_bind] at h
    obtain ⟨ps,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hal,hsum⟩ := pairs_ok hz hm
    dsimp only at h
    let ls := ordered b (ps.map PairTerm.x)
    let rs := ordered b (ps.map PairTerm.y)
    split at h
    · rename_i hb
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hb
      rw [pure_bind] at h
      obtain ⟨coefs,hc,h⟩ := Option.bind_eq_some_iff.mp h
      have hlen := map_length hc
      rw [List.length_range] at hlen
      split at h
      · rename_i he
        obtain rfl := Option.some.inj h
        have hwidth : ls.length = rs.length := hb.1.2
        have lmem : ∀ z ∈ ls.map Limb.value, genuine b z := by
          intro z hz
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
          obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (mem_ordered.mp hx)
          exact (hal p hp).1
        have rmem : ∀ z ∈ rs.map Limb.value, genuine b z := by
          intro z hz
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
          obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (mem_ordered.mp hx)
          exact (hal p hp).2
        refine ⟨⟨lmem,rmem,hb.1.1,hb.2.trans ho.2.2.2.2,hwidth.symm,?_⟩,?_,
          lt_of_lt_of_le ho.1 hsize.1.2⟩
        · change coefs.length = 2 * ls.length - 1
          change coefs.length = ls.length + rs.length - 1 at hlen
          omega
        · have hw : ∀ l i, (l,i) ∈ ls.zipIdx → ∀ r j, (r,j) ∈ rs.zipIdx →
              coefs[i+j]? = some (coefficient ps l r) := by
            intro l i hl r j hr
            exact of_decide_eq_true
              (List.all_eq_true.mp (List.all_eq_true.mp he (l,i) hl) (r,j) hr)
          rw [← hsum]
          refine (matrix_eq hw).trans (grid_sum (ordered_unique b _) (ordered_unique b _) ?_)
          intro p hp
          exact ⟨mem_ordered.mpr (List.mem_map_of_mem hp),
            mem_ordered.mpr (List.mem_map_of_mem hp)⟩
      · contradiction
    · contradiction
  · contradiction

#assert_axioms indexed [propext, Classical.choice, Quot.sound] native []
#assert_axioms matrix_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms recognized [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
