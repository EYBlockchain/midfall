import Midfall.Compiler.Coverage.Vm.OptDotCall

/-! Successful sum and fifth-power shortcuts respect both the gate polynomial and the structural expression budget. -/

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

theorem Tidy.asPower (h : Tidy b s) (hz : genuine b z)
    (hr : (Emit.asPower b opts z).run s = some (e,t)) :
    Tidy b t ∧ Progress s t ∧ Derives b false t.stats (nodes z) e (value b z) := by
  unfold Emit.asPower guard at hr
  split at hr
  · rw [pure_bind] at hr
    split at hr
    · rename_i x hx
      obtain ⟨hg,hn,he⟩ := fifth_ok hz hx
      rw [StateT.run_bind,StateT.run_modify,pure_bind] at hr
      obtain ⟨rfl,rfl⟩ := pureRun hr
      refine ⟨⟨h.clean,h.tables,h.stats,h.located⟩,⟨Nat.le_succ _,le_rfl⟩,?_⟩
      rw [he]
      exact .mono (.power (Nat.succ_pos _) (plain hg)) hn
    · contradiction
  · contradiction

theorem split_run (opts : Options) (xs : List Formula) :
    (splitRun opts xs).1 ++ (splitRun opts xs).2 = xs := by
  unfold splitRun
  dsimp only
  split
  · have h : xs.reverse.takeWhile weighted ++ xs.reverse.dropWhile weighted = xs.reverse :=
      List.takeWhile_append_dropWhile
    generalize xs.reverse.takeWhile weighted = tail at *
    generalize xs.reverse.dropWhile weighted = head at h
    have hs : head.reverse ++ tail.reverse = xs := by
      rw [← List.reverse_append,h,List.reverse_reverse]
    rw [← hs,List.length_append,List.length_reverse,List.length_reverse,Nat.add_sub_cancel]
    rw [← List.length_reverse (as := head),List.take_left]
  · rfl

theorem Tidy.optimizedSum (h : Tidy b s) (h0 : b.layout.stackWords = 0)
    (ho : options opts) (hz : genuine b z)
    (hr : (Emit.optimizedSum b opts z).run s = some (e,t)) :
    Tidy b t ∧ Progress s t ∧ Derives b false t.stats (nodes z) e (value b z) := by
  unfold Emit.optimizedSum guard at hr
  split at hr
  · rw [pure_bind] at hr
    have eq := split_run opts (sumTerms z)
    generalize splitRun opts (sumTerms z) = pair at hr eq
    obtain ⟨xs,ys⟩ := pair
    dsimp only at hr eq
    have hp := sums_ok hz
    rw [← eq,original_append,mass_append,total_append] at hp
    obtain ⟨x,u,hd,hr⟩ := bindRun hr
    obtain ⟨ht,hg,hn,he⟩ := h.reduceSum h0 ho hp.1.2 hd
    cases xs with
    | nil =>
      obtain ⟨rfl,rfl⟩ := pureRun hr
      have hh := hp.2.2
      rw [show total b [] = 0 from rfl,zero_add] at hh
      exact ⟨ht,hg,(he.change hh).mono (Nat.zero_le _)⟩
    | cons y ys =>
      obtain ⟨rfl,rfl⟩ := pureRun hr
      obtain ⟨hf,hm,hu⟩ := prefix_sum hp.1.1
      refine ⟨ht,hg,?_⟩
      rw [← hp.2.2,← hu]
      have := mass_pos hn
      have hk := hp.2.1
      exact .mono (.plus (plain hf) (he.mono (Nat.zero_le _))) (by omega)
  · contradiction

#assert_axioms Tidy.asPower [propext, Classical.choice, Quot.sound] native []
#assert_axioms split_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tidy.optimizedSum [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
