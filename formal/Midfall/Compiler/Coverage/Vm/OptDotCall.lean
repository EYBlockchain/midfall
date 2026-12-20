import Midfall.Compiler.Coverage.Vm.OptDot
import Midfall.Compiler.Coverage.Domain

/-! The actual ordinary optimizer selects only proved dot products on existing views, with the advertised length bounds. -/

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

theorem dot_ok (ho : options opts) (hx : Original b xs)
    {w : Dot} (h : dot opts xs = some w) :
    PairedLists b xs w.coeffs w.values ∧ 0 < xs.length ∧ xs.length ≤ 256 := by
  unfold dot guard at h
  split at h
  · rename_i hq
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hq
    refine ⟨?_,lt_of_lt_of_le ho.1 hq.1.2,hq.2.trans ho.2.2.1⟩
    rw [pure_bind] at h
    obtain ⟨parts,hp,hr⟩ := Option.bind_eq_some_iff.mp h
    split at hr
    · obtain rfl := Option.some.inj hr
      exact pair_map (left := fun p : FrR × Formula => .constant p.1) (right := Prod.snd)
        (fun hz he => scaled_ok hz he) hx hp
    · obtain ⟨vs,hv,he⟩ := Option.bind_eq_some_iff.mp hr
      obtain rfl := Option.some.inj he
      exact pair_map (left := Prod.fst) (right := Prod.snd)
        (fun hz he => dynamic_ok hz he) hx hv
  · contradiction

theorem Tidy.dotExpr (h : Tidy b s) (h0 : b.layout.stackWords = 0)
    (ho : options opts) (hx : Original b xs) {w : Dot} (hd : dot opts xs = some w)
    (hr : (Emit.dotExpr b w).run s = some (e,t)) :
    Tidy b t ∧ Progress s t ∧ 0 < xs.length ∧ Derives b false t.stats 0 e (total b xs) := by
  obtain ⟨he,hz,hn⟩ := dot_ok ho hx hd
  rw [Emit.dotExpr] at hr
  obtain ⟨p,t₁,hp,hr⟩ := bindRun hr
  obtain ⟨q,t₂,hq,hr⟩ := bindRun hr
  obtain ⟨h₁,hp₁,hc₁⟩ := h.view h0 hp
  obtain ⟨h₂,hp₂,hc₂⟩ := h₁.view h0 hq
  rw [StateT.run_bind,StateT.run_modify,pure_bind] at hr
  obtain ⟨rfl,rfl⟩ := pureRun hr
  refine ⟨⟨h₂.clean,h₂.tables,h₂.stats,h₂.located⟩,hp₁.trans (hp₂.trans
    ⟨le_rfl,Nat.le_succ _⟩),hz,?_⟩
  rw [← he.value_eq,he.left_size]
  exact .dot (Nat.succ_pos _) (contiguous he.left hc₁) (contiguous he.right hc₂)
    (by rw [List.length_map,he.left_size]) (by rw [List.length_map,he.right_size]) hz hn

theorem Tidy.reduceSum (h : Tidy b s) (h0 : b.layout.stackWords = 0)
    (ho : options opts) (hx : Original b xs)
    (hr : (Emit.reduceSum b opts xs).run s = some (e,t)) :
    Tidy b t ∧ Progress s t ∧ 0 < xs.length ∧ Derives b false t.stats 0 e (total b xs) := by
  rw [Emit.reduceSum] at hr
  rcases orRun hr with hr|hr
  · cases hh : byDegree opts xs <;> rw [hh] at hr
    · contradiction
    · exact False.elim (h.noTableCall h0 hr)
  · cases hh : dot opts xs <;> rw [hh] at hr
    · contradiction
    · exact h.dotExpr h0 ho hx hh hr

#assert_axioms dot_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tidy.dotExpr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tidy.reduceSum [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
