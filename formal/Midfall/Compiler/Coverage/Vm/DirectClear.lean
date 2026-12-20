import Midfall.Compiler.Coverage.Vm.DirectInvoke

/-! The selector clear helper writes exactly one bounded word per generated simple selector. -/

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

def clearVars (p n : Nat) : Vars :=
  [("qo_dst",.number (word p)),("qo_n",.number (word (32*n)))]

def clearStep : Body := [put (add (.var "qo_dst") (.var "qo_i")) (num 0)]

theorem clear_step (hp : Room (p+32*i)) :
    Exec key boundary fs (index "qo_i" i (clearVars p n)) h (.block clearStep)
      (Keep (index "qo_i" i (clearVars p n))) 24 := by
  apply Exec.block (after := Keep (index "qo_i" i (clearVars p n)))
  · apply Exec.one _ (by decide)
    exact Free.store (n := 4) (Atom.plus (n := 1) (.var rfl le_rfl) (.var rfl le_rfl)
      le_rfl le_rfl) (Atom.num _ (by decide)).free (by decide)
      (word_address hp.1 hp.2) (by decide)
  · rintro _ _ rfl
    rfl

theorem clear_loop (hn : n ≤ 128) (hr : ∀ i, i < n → Room (p+32*i)) :
    Exec key boundary fs (clearVars p n) h (eachWord "qo_i" (.var "qo_n") clearStep)
      (Keep (clearVars p n)) (24+n+2) := by
  apply each_word (P := fun _ => Keep (clearVars p n)) (n := n) (by omega) rfl (by decide)
  · rintro i _ _ _ rfl
    exact .var rfl (by decide)
  · rintro i hi _ _ rfl
    exact (clear_step (n := n) (hr i hi)).weaken (fun _ _ h' => ⟨_,h',rfl⟩) le_rfl
  · rintro _ _ rfl
    rfl

theorem Book.zero (hb : Book db compact st fs parent) (hg : Placement db) :
    Exec key boundary fs xs h (Optimized.Emit.clear db.layout.selector db.layout.columns.length)
      (Keep xs) 192 := by
  let p := db.layout.selector
  let n := db.layout.columns.length
  have hn : n ≤ 128 := hg.selectors
  apply Located.effect (vs := [.number (word p),.number (word (32*n))])
    (ys := clearVars p n) (n := 170) (d := 24+n+2+1) hb.clear
  · exact (clear_loop hg.selectors hg.selector).one (by omega)
  · exact .cons (.num _ (by decide)) (.cons (.num _ (by decide)) .nil)
  · decide
  · simp only [List.length_cons,List.length_nil]; omega
  · simp

#assert_axioms clear_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms clear_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.zero [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
