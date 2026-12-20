import Midfall.Compiler.Coverage.Vm.OptDotCall

/-! The compact recognizer extracts shifted limbs and their coefficients without changing formal values or introducing a new runtime operand. -/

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

noncomputable def limbValue (b : Build) (l : Limb) := value b l.value

noncomputable def pairValue (b : Build) (p : PairTerm) :=
  limbValue b p.x * (scalar p.coeff * limbValue b p.y)

theorem limb_ok (hz : genuine b z) (hl : limb z = some L) :
    genuine b L.value ∧ limbValue b L = value b z := by
  unfold limb at hl
  split at hl <;> try contradiction
  all_goals
    obtain rfl := Option.some.inj hl
    simp only [limbValue,Limb.value]
    split <;> simp_all [genuine,Vm.slots,value,add_comm]

theorem pair_ok (hz : genuine b z) (h : pairTerm z = some P) :
    genuine b P.x.value ∧ genuine b P.y.value ∧ pairValue b P = value b z := by
  have hp := factors_ok hz
  unfold pairTerm at h
  generalize factors z = pair at h hp
  obtain ⟨c,us⟩ := pair
  dsimp only at h hp
  rcases us with _ | ⟨x, _ | ⟨y,_ | ⟨_,_⟩⟩⟩ <;> try contradiction
  obtain ⟨x',hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y',hy,h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  obtain ⟨hg,hx'⟩ := limb_ok (original_cons.mp hp.1).1 hx
  obtain ⟨hg',hy'⟩ := limb_ok (original_cons.mp (original_cons.mp hp.1).2).1 hy
  refine ⟨hg,hg',?_⟩
  simp only [pairValue,hx',hy',hp.2.2,times,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  ac_rfl

theorem pairs_ok (hz : Original b xs) (h : xs.mapM pairTerm = some ps) :
    (∀ p ∈ ps, genuine b p.x.value ∧ genuine b p.y.value) ∧
    (ps.map (pairValue b)).sum = total b xs := by
  induction xs generalizing ps with
  | nil =>
    obtain rfl := Option.some.inj h
    exact ⟨by simp,rfl⟩
  | cons z xs ih =>
    obtain ⟨p,ps,hp,ht,rfl⟩ := splitMap h
    obtain ⟨hg,hs⟩ := original_cons.mp hz
    obtain ⟨hx,hy,he⟩ := pair_ok hg hp
    obtain ⟨hw,hq⟩ := ih hs ht
    rw [List.forall_mem_cons,List.map_cons,List.sum_cons,he,hq]
    exact ⟨⟨⟨hx,hy⟩,hw⟩,rfl⟩

theorem unique (ls : List Limb) : ls.eraseDups.Nodup := by
  cases ls with
  | nil => simp
  | cons l ls =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,unique _⟩
termination_by ls.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem ordered_unique (b : Build) (ls : List Limb) : (ordered b ls).Nodup :=
  List.nodup_mergeSort.mpr (unique _)

theorem mem_ordered : L ∈ ordered b ls ↔ L ∈ ls := by
  simp [ordered]

#assert_axioms limb_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms pairs_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms ordered_unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms mem_ordered [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
