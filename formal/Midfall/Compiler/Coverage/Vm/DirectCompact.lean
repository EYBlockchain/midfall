import Midfall.Compiler.Coverage.Vm.DirectPowers

/-! The compact pointer loop reaches the one-past-the-end value without wrapping and preserves it for gate calls. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Permission.DirectPass

open Midfall Midfall.Yul Midfall.Assumptions Midfall.Lowering
open Source (Body)
open Scope (S E)
open YulSemantics.EVM
open YulSemantics (lookupFun hoist)
open Permissions
open Syntax.Access
open Direct (word num Tree Write Build Layout)
open Direct.Structured (Bindings Output asTree)
open Vm.Execution (vkBase)
variable {key : Option (List UInt8)} {fs parent : Funs} {whole b : Body}
  {l : Vm.Plan} {B : Bindings} {O : Output} {db : Build}
  {i j d p q n m : Nat} {xs ys zs : Vars} {vs : Values} {h k : Heap}
  {v u : Value} {s : S} {e a c : E} {t : Tree} {w : Write} {ws : List Write}
  {x : String} {post : Vars → Heap → Prop} {term : Vm.Term}
open Optimized.Emit (Stats Generated letOne assign plus mul load put add modulusAt eachWord)
variable {compact : Bool} {st : Stats} {g : Generated} {es : List E} {family : Body}
  {decl : Decider.Routine.Template} {fn : String} {ps rs : List String}
  {row : Direct.Identity FrR} {rows : Direct.Gates} {label : Option Nat}
  {a₁ a₂ a₃ a₄ : E} {v₁ v₂ v₃ : Value} {off : Nat}
  {args : List E} {ws' : Values} {t₀ : Nat}
  {r z : Nat}

def compactVars (db : Build) (v u : Value) (i j : Nat) (xs : Vars) :=
  powerVars v u j (("qc_base",.number (word (db.layout.power i))) :: xs)

def advance : Body := [assign "qc_base" (add (.var "qc_base") (num 32))]

def test (db : Build) : E :=
  .builtin .lt [.var "qc_base",num (db.layout.power db.layout.count)]

theorem compact_step (hg : Placement db) (hi : i < db.layout.count) :
    Exec key boundary fs (compactVars db v u i i xs) h (.block (powerStep (.var "qc_base")))
      (Keep (compactVars db v u i (i+1) xs)) 32 := by
  have hr := hg.power i hi
  apply Exec.block (after := Keep (compactVars db v u i (i+1) xs))
  · apply Exec.thenKeep (Free.store (n := 4) (.var rfl (by decide))
      (Atom.var (x := "qo_a") (v := factor i) rfl (by decide)).free (by decide)
      (word_address hr.1 hr.2) (by decide))
    intro k
    apply Exec.one _ (by decide)
    apply Exec.assign (p := fun vs _ => vs = [.unknown])
    · exact (mulmod (n := 2) (d := 6) (v := v) (Atom.var (x := "qo_a") (v := factor i)
        rfl (by decide)).free (Atom.var (x := "qo_y") (v := u) rfl (by decide)).free
        rfl (by decide) (by decide)).weaken (fun _ _ h' => h'.1) (by decide)
    · rintro _ _ rfl
      rfl
  · rintro _ _ rfl
    simp [Keep,compactVars,powerVars,restore]

theorem compact_post :
    Exec key boundary fs (compactVars db v u i (i+1) xs) h (.block advance)
      (Keep (compactVars db v u (i+1) (i+1) xs)) 32 := by
  apply Exec.block (after := Keep (compactVars db v u (i+1) (i+1) xs))
  · apply Exec.one _ (by decide)
    have he : Atom key boundary ([]::fs) (compactVars db v u i (i+1) xs) h
        (add (.var "qc_base") (num 32)) (.number (word (db.layout.power (i+1)))) 29 := by
      have hp : db.layout.power (i+1) = db.layout.power i + 32 := by
        unfold Layout.power
        omega
      rw [hp]
      exact Atom.plus (n := 1) (.var rfl le_rfl) (.num 32 le_rfl) le_rfl (by decide)
    exact Exec.update (x := "qc_base") he
  · rintro _ _ rfl
    simp [Keep,compactVars,powerVars,restore]

theorem compact_test (hg : Placement db) (hi : i ≤ db.layout.count) :
    Atom key boundary fs (compactVars db v u i i xs) h (test db)
      (.number (if i < db.layout.count then 1 else 0)) 32 := by
  have h₁ : db.layout.power i < 2^256 := by
    have := hg.endPower
    unfold Layout.power at *
    omega
  have h₂ : i < db.layout.count ↔ db.layout.power i < db.layout.power db.layout.count := by
    unfold Layout.power
    omega
  simp only [h₂]
  exact Atom.lt (n := 1) (.var rfl le_rfl) (.num _ le_rfl) le_rfl h₁ hg.endPower (by decide)

#assert_axioms compact_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms compact_post [propext, Classical.choice, Quot.sound] native []
#assert_axioms compact_test [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
