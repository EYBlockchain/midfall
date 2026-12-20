import Midfall.Compiler.Coverage.Vm.DirectCompact

/-! The compact power loop consumes only the number of powers plus fixed control overhead. -/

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

def compactLoop (db : Build) : S :=
  .forLoop [] (test db) advance (powerStep (.var "qc_base"))

def compactPowers (db : Build) : S :=
  .block [modulusAt db.layout,letOne "qo_y" (load (num db.yp)),letOne "qo_a" (num 1),
    compactLoop db]

theorem compact_loop (hg : Placement db) :
    Exec key boundary fs (compactVars db v u 0 0 xs) h (compactLoop db)
      (Keep (compactVars db v u db.layout.count db.layout.count xs))
      (32+db.layout.count+2) := by
  let inv := fun i => Keep (compactVars db v u i i xs)
  let mid := fun i => Keep (compactVars db v u i (i+1) xs)
  apply Exec.loop (localPost := inv db.layout.count)
    ((Runs.nil (post := inv 0) rfl).cost (by omega))
  · rintro _ k rfl
    apply Iter.walk (j := db.layout.count) (d := 32) inv mid
    · rintro i hi _ k rfl
      have ht := compact_test (fs := []::fs) (key := key) (h := k)
        (v := v) (u := u) (xs := xs) hg hi.le
      rw [ite_eq_left hi] at ht
      exact ⟨_,ht,by decide⟩
    · rintro i hi _ k rfl
      exact compact_step hg hi
    · rintro i hi _ k rfl
      exact compact_post
    · rintro _ k rfl
      have ht := compact_test (fs := []::fs) (key := key) (h := k)
        (v := v) (u := u) (xs := xs) hg le_rfl
      rw [ite_eq_right (lt_irrefl _)] at ht
      exact ⟨ht,rfl⟩
    · rfl
  · rintro _ _ rfl
    simp [Keep,compactVars,powerVars,restore]

theorem compact_powers (hg : Placement db) :
    Exec key boundary fs (("qc_base",.number (word (db.layout.power 0))) :: xs) h
      (compactPowers db)
      (Keep (("qc_base",.number (word (db.layout.power db.layout.count))) :: xs)) 33000 := by
  have hn := hg.count
  apply Exec.block (after := Keep (compactVars db (rvalue db key h)
    (Permissions.read key h db.yp) db.layout.count db.layout.count xs))
  · apply Exec.thenExact (r_init hg (by decide))
    apply Exec.thenExact (Exec.introOne (hg.y.load (by decide)))
    apply Exec.thenExact (Exec.introOne (Atom.num _ (by decide)))
    apply Exec.one _ (by decide)
    exact (compact_loop hg).cost (by omega)
  · rintro _ _ rfl
    simp [Keep,compactVars,powerVars,restore,
      show xs.length+1+1+1+1-(xs.length+1) = 3 by omega]

#assert_axioms compact_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms compact_powers [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
