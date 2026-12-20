import Midfall.Compiler.Coverage.Vm.OptPair

/-! The sum on unique ordered axes equals the original multiset of products. Repeated terms and missing pairs are handled by the actual coefficient accumulator. -/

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

open CompactDirect (ordered recognize)
variable {L R : Limb} {P : PairTerm} {ps : List PairTerm}
  {ls rs : List Limb} {m : Convolution}

theorem insert_start (ps : List PairTerm) (L R : Limb) (c : FrR) :
    ps.foldl (fun s t => if t.x = L ∧ t.y = R then s + t.coeff else s) c =
      c + coefficient ps L R := by
  unfold coefficient
  induction ps generalizing c with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons,List.foldl_cons]
    split
    · rw [ih,zero_add,ih p.coeff,add_assoc]
    · exact ih c

theorem coefficient_cons :
    coefficient (P :: ps) L R =
      (if P.x = L ∧ P.y = R then P.coeff else 0) + coefficient ps L R := by
  rw [coefficient,List.foldl_cons,insert_start,zero_add]

theorem indicator (ls : List Limb) (h : ls.Nodup) (hl : L ∈ ls) (F : Limb → Coeff) :
    (ls.map fun l => if L = l then F l else 0).sum = F L := by
  induction ls with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hl with rfl|hl
    · have he : (xs.map fun l => if L = l then F l else 0) = xs.map (fun _ => (0 : Coeff)) :=
        List.map_congr_left fun _ hl => ite_eq_right (by rintro rfl; exact h.1 hl)
      rw [he]
      simp
    · have hne : L ≠ x := fun he => h.1 (he ▸ hl)
      rw [ite_eq_right hne,zero_add,ih h.2 hl]

noncomputable def line (b : Build) (ps : List PairTerm) (rs : List Limb) (l : Limb) :=
  (rs.map fun r => scalar (coefficient ps l r) * limbValue b r).sum

noncomputable def grid (b : Build) (ps : List PairTerm) (ls rs : List Limb) :=
  (ls.map fun l => limbValue b l * line b ps rs l).sum

theorem line_cons (hr : rs.Nodup) (hy : P.y ∈ rs) :
    line b (P :: ps) rs L =
      (if P.x = L then scalar P.coeff * limbValue b P.y else 0) + line b ps rs L := by
  unfold line
  simp only [coefficient_cons,Formal.scalar_add,add_mul,List.sum_map_add]
  congr 1
  by_cases hx : P.x = L
  · rw [ite_eq_left hx,← indicator rs hr hy (fun l => scalar P.coeff * limbValue b l)]
    congr 1
    apply List.map_congr_left
    intro l hl
    by_cases h : P.y = l <;> simp [h,hx]
  · simp [hx]

theorem grid_cons (hl : ls.Nodup) (hr : rs.Nodup) (hx : P.x ∈ ls) (hy : P.y ∈ rs) :
    grid b (P :: ps) ls rs = pairValue b P + grid b ps ls rs := by
  unfold grid
  simp only [line_cons hr hy,mul_add,List.sum_map_add]
  congr 1
  rw [pairValue,← indicator ls hl hx
    (fun l => limbValue b l * (scalar P.coeff * limbValue b P.y))]
  congr 1
  apply List.map_congr_left
  intro l hs
  by_cases h : P.x = l <;> simp [h]

theorem grid_sum (hl : ls.Nodup) (hr : rs.Nodup)
    (hc : ∀ p ∈ ps, p.x ∈ ls ∧ p.y ∈ rs) :
    grid b ps ls rs = (ps.map (pairValue b)).sum := by
  induction ps with
  | nil => simp [grid,line,coefficient]
  | cons p ps ih =>
    obtain ⟨hx,hy⟩ := hc _ List.mem_cons_self
    rw [grid_cons hl hr hx hy,List.map_cons,List.sum_cons,ih]
    exact fun _ hp => hc _ (List.mem_cons_of_mem _ hp)

#assert_axioms insert_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms coefficient_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms indicator [propext, Classical.choice, Quot.sound] native []
#assert_axioms line_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms grid_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms grid_sum [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
