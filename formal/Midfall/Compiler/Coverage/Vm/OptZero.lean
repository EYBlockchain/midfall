import Midfall.Compiler.Coverage.Vm.OptAvailable

/-! Successful search with no reserved stack cannot allocate. The remaining caches point into original contiguous inputs. -/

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

variable {xs ys : List Formula} {α β σ : Type} {a : StateT σ Option α}
  {f : α → StateT σ Option β} {v : α} {w : β} {r r' : σ}

theorem bindRun (h : (a >>= f).run r = some (w,r')) :
    ∃ x mid, a.run r = some (x,mid) ∧ (f x).run mid = some (w,r') := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨x,mid⟩,hx,hh⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨x,mid,hx,hh⟩

theorem pureRun {x : α} (h : (pure x : StateT σ Option α).run r = some (v,r')) :
    x = v ∧ r = r' := Prod.mk.inj (Option.some.inj h)

theorem orRun {z : StateT σ Option α} (h : (a <|> z).run r = some (v,r')) :
    a.run r = some (v,r') ∨ z.run r = some (v,r') := by
  rw [StateT.run_orElse] at h
  cases hx : a.run r <;> rw [hx] at h
  · exact .inr h
  · exact .inl h

structure Tidy (b : Build) (s : Draft) : Prop where
  clean : s.prepare = []
  tables : s.tables = []
  stats : s.stats.tables = 0
  located : ∀ xs p, s.views.lookup xs = some p → Emit.contiguous b xs = some p

structure Progress (s t : Draft) : Prop where
  power : s.stats.powers ≤ t.stats.powers
  dot : s.stats.dots ≤ t.stats.dots

theorem Progress.refl (s : Draft) : Progress s s := ⟨le_rfl,le_rfl⟩

theorem Progress.trans (h : Progress s t) (h' : Progress t u) : Progress s u :=
  ⟨h.power.trans h'.power,h.dot.trans h'.dot⟩

theorem Tidy.start (b : Build) : Tidy b {} :=
  ⟨rfl,rfl,rfl,by intro _ _ h; contradiction⟩

theorem allocate_none (h : b.layout.stackWords = 0) (n : Nat) (s : Draft) :
    (Emit.allocate b n).run s = none := by
  rw [Emit.allocate,StateT.run_bind,StateT.run_get,pure_bind]
  dsimp only
  simp only [guard,h,show (0 < n && decide (s.stats.scratch + n ≤ 0)) = false from by
    simp; omega,Bool.false_eq_true,ite_false,StateT.run_bind,StateT.run_failure]
  rfl

theorem Tidy.reused (h : Tidy b s) (hr : (Emit.reused p).run s = some (q,t)) :
    Tidy b t ∧ Progress s t ∧ p = q := by
  change some (p,{s with stats := {s.stats with reused := s.stats.reused + 1}}) = some (q,t) at hr
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
  exact ⟨⟨h.clean,h.tables,h.stats,h.located⟩,⟨le_rfl,le_rfl⟩,rfl⟩

theorem Tidy.remember (h : Tidy b s) (hc : Emit.contiguous b xs = some p)
    (hr : (Emit.remember xs p).run s = some (q,t)) :
    Tidy b t ∧ Progress s t ∧ p = q := by
  change some (p,{s with views := (xs,p) :: s.views}) = some (q,t) at hr
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
  refine ⟨⟨h.clean,h.tables,h.stats,?_⟩,⟨le_rfl,le_rfl⟩,rfl⟩
  intro ys q he
  change ((xs,p) :: s.views).lookup ys = some q at he
  rw [List.lookup_cons] at he
  split at he
  · rename_i h'
    obtain rfl := eq_of_beq h'
    obtain rfl := Option.some.inj he
    exact hc
  · exact h.located _ _ he

#assert_axioms bindRun [propext, Classical.choice, Quot.sound] native []
#assert_axioms pureRun [propext, Classical.choice, Quot.sound] native []
#assert_axioms orRun [propext, Classical.choice, Quot.sound] native []
#assert_axioms Progress.refl [propext, Classical.choice, Quot.sound] native []
#assert_axioms Progress.trans [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tidy.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms allocate_none [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tidy.reused [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tidy.remember [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
