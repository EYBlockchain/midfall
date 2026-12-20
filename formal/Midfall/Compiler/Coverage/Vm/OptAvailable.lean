import Midfall.Compiler.Coverage.Vm.OptShape

/-! The ordinary optimizer is total. Optional recognition can fail at any depth because the structural branch runs from the same draft. -/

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

variable {α β : Type}

def Reaches (a : Search α) : Prop := ∀ s, ∃ x t, a.run s = some (x,t)

theorem Reaches.pass (x : α) : Reaches (pure x) := fun s => ⟨x,s,rfl⟩

theorem Reaches.bind {a : Search α} {f : α → Search β}
    (h : Reaches a) (hf : ∀ x, Reaches (f x)) : Reaches (a >>= f) := by
  intro s
  obtain ⟨x,t,hx⟩ := h s
  obtain ⟨y,u,hy⟩ := hf x t
  exact ⟨y,u,by rw [StateT.run_bind,hx]; exact hy⟩

theorem Reaches.fallback {a z : Search α} (h : Reaches z) : Reaches (a <|> z) := by
  intro s
  rw [StateT.run_orElse]
  cases ha : a.run s with
  | none => exact h s
  | some p => exact ⟨p.1,p.2,rfl⟩

theorem Reaches.mapM {f : α → Search β} (h : ∀ x, Reaches (f x)) (xs : List α) :
    Reaches (xs.mapM f) := by
  induction xs with
  | nil => exact pass []
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (h x).bind fun _ => ih.bind fun _ => pass _

theorem reaches_lower (b : Build) (opts : Options) (z : Formula) :
    Reaches (Emit.lower b opts z) := by
  induction z using Emit.lower.induct with
  | case1 x y hx hy =>
    rw [Emit.lower.eq_1]
    exact .fallback (hx.bind fun _ => hy.bind fun _ => .pass _)
  | case2 c y hy => rw [Emit.lower.eq_2]; exact hy
  | case3 x c hc hx => rw [Emit.lower.eq_3 _ _ _ _ hc]; exact hx
  | case4 x y h₁ h₂ hx hy =>
    rw [Emit.lower.eq_4 _ _ _ _ h₁ h₂]
    exact .fallback (hx.bind fun _ => hy.bind fun _ => .pass _)
  | case5 x hx => rw [Emit.lower.eq_5]; exact hx.bind fun _ => .pass _
  | case6 x h₁ h₂ h₃ h₄ h₅ =>
    rw [Emit.lower.eq_6 _ _ _ h₁ h₂ h₃ h₄ h₅]
    exact .pass _

theorem reaches_gate (b : Build) (opts : Options) (a : Direct.Identity FrR × Nat) :
    Reaches (Emit.identity b opts a.1 a.2) := by
  unfold Emit.identity
  exact (reaches_lower b opts _).bind fun _ => .pass _

theorem generate (b : Build) (opts : Options) (fs : Block) :
    ∃ g, Emit.generate b opts fs = some g := by
  obtain ⟨ds,t,ht⟩ := Reaches.mapM (reaches_gate b opts) b.gs.zipIdx {}
  unfold Emit.generate
  rw [ht]
  exact ⟨_,rfl⟩

theorem translate (b : Build) (cs : Source.Table) (fs : Block) (opts : Options) :
    ∃ g, Emit.translate b cs fs opts = some g := by
  have h := generate b opts (Direct.Structured.closedFamilies cs fs)
  unfold Emit.translate
  dsimp only
  split
  · generalize (Emit.generate b opts _) = r at *
    obtain ⟨z,rfl⟩ := h
    apply Option.isSome_iff_exists.mp
    simp
  · exact h

#assert_axioms Reaches.pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reaches.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reaches.fallback [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reaches.mapM [propext, Classical.choice, Quot.sound] native []
#assert_axioms reaches_lower [propext, Classical.choice, Quot.sound] native []
#assert_axioms reaches_gate [propext, Classical.choice, Quot.sound] native []
#assert_axioms generate [propext, Classical.choice, Quot.sound] native []
#assert_axioms translate [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
