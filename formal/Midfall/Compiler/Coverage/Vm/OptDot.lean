import Midfall.Compiler.Coverage.Vm.OptFold

/-! Both weighted and dynamic dot-product recognition branches preserve the native sum, including negated factors. -/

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

variable {α β : Type} {us : List α} {vs : List β} {f : α → Option β}

theorem splitMap {x : α} (h : (x :: us).mapM f = some vs) :
    ∃ y ys, f x = some y ∧ us.mapM f = some ys ∧ vs = y :: ys := by
  rw [List.mapM_cons] at h
  obtain ⟨y,hx,ht⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ys,hy,he⟩ := Option.bind_eq_some_iff.mp ht
  exact ⟨y,ys,hx,hy,(Option.some.inj he).symm⟩

theorem map_length (h : us.mapM f = some vs) : vs.length = us.length := by
  induction us generalizing vs with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons x xs ih =>
    obtain ⟨_,ys,_,ht,rfl⟩ := splitMap h
    rw [List.length_cons,List.length_cons,ih ht]

structure Paired (b : Build) (z x y : Formula) : Prop where
  left : genuine b x
  right : genuine b y
  value_eq : value b x * value b y = value b z

theorem scaled_ok (hz : genuine b z) {w : FrR × Formula} (h : scaled z = some w) :
    Paired b z (.constant w.1) w.2 := by
  have hp := factors_ok hz
  unfold scaled at h
  generalize factors z = pair at h hp
  obtain ⟨c,us⟩ := pair
  dsimp only at h hp
  unfold guard at h
  split at h
  · obtain rfl := Option.some.inj h
    obtain ⟨hg,he⟩ := product_ok hp.1
    exact ⟨genuine.constant _ _,hg,by dsimp only; rw [value,he,hp.2.2]⟩
  · contradiction

theorem dynamic_ok (hz : genuine b z) {w : Formula × Formula}
    (h : dynamicTerm z = some w) : Paired b z w.1 w.2 := by
  have hp := factors_ok hz
  unfold dynamicTerm at h
  generalize factors z = pair at h hp
  obtain ⟨c,us⟩ := pair
  dsimp only at h hp
  rcases us with _ | ⟨x, _ | ⟨y,ys⟩⟩ <;> try contradiction
  · obtain rfl := Option.some.inj h
    obtain ⟨hx,ht⟩ := original_cons.mp hp.1
    obtain ⟨hg,he⟩ := product_ok ht
    refine ⟨?_,hg,?_⟩
    · dsimp only
      split
      · exact hx
      · exact genuine.product.mpr ⟨genuine.constant _ _,hx⟩
    · dsimp only
      rw [he,hp.2.2]
      split
      · rename_i h
        simp [h,times]
      · simp [value,times,mul_assoc]

structure PairedLists (b : Build) (xs ys zs : List Formula) : Prop where
  left : Original b ys
  right : Original b zs
  left_size : ys.length = xs.length
  right_size : zs.length = xs.length
  value_eq : inner (ys.map (value b)) (zs.map (value b)) = total b xs

theorem pair_map {fn : Formula → Option α} {left right : α → Formula}
    (ok : ∀ {z w}, genuine b z → fn z = some w → Paired b z (left w) (right w))
    (hx : Original b xs) (h : xs.mapM fn = some us) :
    PairedLists b xs (us.map left) (us.map right) := by
  induction xs generalizing us with
  | nil =>
    obtain rfl := Option.some.inj h
    exact ⟨original_nil,original_nil,rfl,rfl,rfl⟩
  | cons z xs ih =>
    obtain ⟨hz,ht⟩ := original_cons.mp hx
    obtain ⟨w,ws,he,hf,rfl⟩ := splitMap h
    have hu := ok hz he
    have hv := ih ht hf
    rw [List.map_cons,List.map_cons]
    refine ⟨original_cons.mpr ⟨hu.left,hv.left⟩,original_cons.mpr ⟨hu.right,hv.right⟩,
      by rw [List.length_cons,hv.left_size,List.length_cons],
      by rw [List.length_cons,hv.right_size,List.length_cons],?_⟩
    change value b (left w) * value b (right w) +
      inner ((ws.map left).map (value b)) ((ws.map right).map (value b)) =
      value b z + total b xs
    rw [hu.value_eq,hv.value_eq]

#assert_axioms splitMap [propext, Classical.choice, Quot.sound] native []
#assert_axioms map_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms scaled_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms dynamic_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair_map [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
