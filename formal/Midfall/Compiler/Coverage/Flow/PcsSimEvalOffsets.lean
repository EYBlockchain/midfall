import Midfall.Compiler.Coverage.Flow.PcsSimEvalDone

/-! Capacity and offset facts for the sequence of evaluation vectors. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


open Typing (mapRaw mapExpr mapStmt Supply atom)
open PcsCode (numbered)
variable {cs : Source.Table} {D : Nat}

open PlanNew (pn)
open Opening (header wordAt)
variable {l : Vm.Plan}


namespace Evaluations

open Opening (weights powTerm)
open Vm.Execution (plus times)
open PcsProof (scalar vector combineRow content matrix evalAddr)
open PcsCode (evaluationName block3 foldAt seed persist staged stage advance cursor)
variable {es : List CommitmentEntry} {entry : CommitmentEntry} {wd : Generator.Word}
  {α β : Opening.Heap} {as₀ bs₀ : List Vm.Term} {a₀ b₀ : Vm.Term}


open Pcs.Render (powerCount)
open PcsText (offset slots)
variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping} {rs : List Int}
  {cap o : Nat}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

def total (out : Generator.IntermediateSets) :=
  (out.pointSets.map List.length).foldl (fun a b => a+b) 0

theorem offset_zero : offset out 0 = 0 := by simp [offset]

theorem offset_full : offset out out.pointSets.length = total out := by simp [offset,total]

theorem offset_succ (h : out.pointSets[i]? = some rs) :
    offset out (i+1) = offset out i + rs.length := by
  rw [offset,offset,List.take_add_one,h,Option.toList_some,List.map_append,
    List.map_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem offset_mono (out : Generator.IntermediateSets) : Monotone (offset out) := by
  apply monotone_nat_of_le_succ
  intro i
  rcases lt_or_ge i out.pointSets.length with hi|hi
  · rw [offset_succ (List.getElem?_eq_getElem hi)]
    omega
  · rw [offset,offset,List.take_of_length_le hi,List.take_of_length_le (Nat.le_succ_of_le hi)]

theorem offset_bound (h : out.pointSets[i]? = some rs) :
    offset out i + rs.length ≤ total out := by
  rw [←offset_succ h,← offset_full]
  exact offset_mono _ (List.getElem?_eq_some_iff.mp h).choose

theorem offset_small (h : out.pointSets[i]? = some rs) :
    Encloses (addr l) (total out*32) (baseAt l (offset out i)) (rs.length*32) := by
  have := offset_bound h
  unfold Encloses baseAt cellAt
  omega

theorem offset_distinct {ss : List Int} (hi : out.pointSets[i]? = some rs)
    (_hj : out.pointSets[j]? = some ss) (h : i < j) :
    Outside (baseAt l (offset out i)) (rs.length*32) (baseAt l (offset out j)) (ss.length*32) := by
  have hu := offset_mono out (show i+1 ≤ j from h)
  rw [offset_succ hi] at hu
  unfold Outside baseAt cellAt
  omega

theorem max_left {zs : List Nat} : n ≤ zs.foldl max n := by
  induction zs generalizing n with
  | nil => exact Nat.le_refl _
  | cons a zs ih => exact (le_max_left n a).trans ih

theorem max_mem {zs : List Nat} (h : i ∈ zs) : i ≤ zs.foldl max n := by
  induction zs generalizing n with
  | nil => cases h
  | cons a zs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact (le_max_right n i).trans max_left
    · exact ih h

theorem power_bound (h : es ∈ bs) : es.length ≤ powerCount bs :=
  max_mem (List.mem_map_of_mem h)

theorem power_limit (h : Pcs.Planned l.meta_ l.data out bs) : powerCount bs ≤ 2000 := by
  apply Pcs.maximum (by decide)
  intro x hx
  obtain ⟨es,he,rfl⟩ := List.mem_map.mp hx
  exact (h.groups.limits h.indexed he).2

theorem same_index {α β : Type} {xs : List α} {ys : List β} {a : α} {b : β}
    (ha : xs[i]? = some a) (hb : ys[i]? = some b) : (a,b) ∈ xs.zip ys := by
  apply List.mem_of_getElem? (i := i)
  rw [List.zip,List.getElem?_zipWith,ha,hb]

theorem rolled_bound (he : bs[i]? = some es) (hr : out.pointSets[i]? = some rs)
    (h : (qEvalStrategy es == QEvalStrategy.rolled) = true) :
    es.length * rs.length ≤ Pcs.rolled bs out.pointSets := by
  apply max_mem
  exact List.mem_filterMap.mpr ⟨(es,rs),same_index he hr,by simp [h]⟩

#assert_axioms offset_small [propext, Classical.choice, Quot.sound] native []
#assert_axioms rolled_bound [propext, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
