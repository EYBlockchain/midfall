import Midfall.Compiler.Coverage.Vm.OptActions

/-! Every compact matrix and dot call reads the proved cached views. Folding a list of lowered actions preserves its total value and height bound. -/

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

open CompactDirect (Piece pieces collect candidates Pattern Catalog Action actions)
variable {us vs ws : List Piece} {cat : Catalog} {pat : Pattern}

variable {as : List Action} {act : Action} {st' st₁ st₂ : Stats}

open CompactDirect (Lower)

theorem Prepared.weave (h : Prepared b cat) (hm : MatrixOk b m)
    (hr : (CompactDirect.weave b cat m).run st = some (e,st')) :
    st.powers ≤ st'.powers ∧ st.dots ≤ st'.dots ∧ Derives b true st' 0 e (matrixValue b m) := by
  rw [CompactDirect.weave] at hr
  split at hr
  · rename_i p hp
    split at hr
    · rename_i q hq
      split at hr
      · rename_i t ht
        rw [StateT.run_bind,StateT.run_modify,pure_bind] at hr
        obtain ⟨rfl,rfl⟩ := pureRun hr
        have h₀ := h.ready.constants hp
        have h₁ := contiguous hm.left (h.ready.located _ _ hq)
        have h₂ := contiguous hm.right (h.ready.located _ _ ht)
        rw [List.map_map] at h₁ h₂
        refine ⟨le_rfl,le_rfl,?_⟩
        exact .conv rfl h₀ h₁ h₂ (by rw [List.length_map,hm.count]) (by rw [List.length_map])
          (by rw [List.length_map,hm.width]) (lt_of_lt_of_le (by decide : 0 < 2) hm.lower) hm.upper
      · contradiction
    · contradiction
  · contradiction

theorem PatternOk.dot (hp : PatternOk b pat)
    (hr : (CompactDirect.dot b pat).run st = some (e,st')) :
    st.powers ≤ st'.powers ∧ st.dots ≤ st'.dots ∧ Derives b true st' 0 e (pairedValue b pat) := by
  rw [CompactDirect.dot,StateT.run_bind,StateT.run_modify,pure_bind] at hr
  obtain ⟨rfl,rfl⟩ := pureRun hr
  exact ⟨le_rfl,Nat.le_succ _,.dot (Nat.succ_pos _) hp.left hp.right
    (by simp [weights]) (by simp [readings]) hp.lower hp.upper⟩

theorem charge_pos (act : Action) : 0 < charge act := by
  cases act <;> simp [charge]

inductive Trees (b : Build) (st : Stats) : List Action → List Expr → Prop where
  | nil : Trees b st [] []
  | cons {act : Action} {x : Expr} {as : List Action} {es : List Expr} : Derives b true st (charge act-1) x (target b act) → Trees b st as es →
      Trees b st (act :: as) (x :: es)

theorem Trees.fold (h : Trees b st as es) (hh : Derives b true st d e a) :
    Derives b true st (d + (as.map charge).sum) (es.foldl Emit.plus e)
      (a + (as.map (target b)).sum) := by
  induction h generalizing e d a with
  | nil => simpa
  | @cons act x as es hd _ ih =>
    have hz := charge_pos act
    have hc : Derives b true st (d + charge act) (Emit.plus e x) (a + target b act) := by
      have hh' := hh.mono (n := d + charge act - 1) (by omega)
      have hd' := hd.mono (n := d + charge act - 1) (by omega)
      have hr := hh'.plus hd'
      rw [Nat.sub_add_cancel (by omega)] at hr
      exact hr
    rw [List.map_cons,List.sum_cons,List.foldl_cons,List.map_cons,List.sum_cons,
      ← add_assoc,← add_assoc]
    exact ih hc

#assert_axioms Prepared.weave [propext, Classical.choice, Quot.sound] native []
#assert_axioms PatternOk.dot [propext, Classical.choice, Quot.sound] native []
#assert_axioms charge_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms Trees.fold [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
