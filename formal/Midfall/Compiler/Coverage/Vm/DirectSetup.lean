import Midfall.Compiler.Coverage.Vm.DirectClear
import Midfall.Compiler.Coverage.Vm.DirectCompactLoop
import Midfall.Compiler.Coverage.Vm.DirectCalls

/-! The setup for ordinary and compact gates installs the bounded coefficient sequence in the same frame. -/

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

theorem Book.setup (hb : Book db compact st fs parent) (hg : Placement db) :
    Runs key boundary fs xs h (Tuned.setup db compact) (Keep (setupVars db compact xs)) 33100 := by
  cases compact
  · apply Exec.thenKeep ((hb.zero hg).cost (by decide))
    intro k
    apply Exec.thenKeep (hg.state.store (d := 1) (Atom.num _ le_rfl).free le_rfl (by decide))
    intro t
    exact ((powers hg).one (by decide)).cost (by decide)
  · apply Exec.thenKeep ((hb.zero hg).cost (by decide))
    intro k
    apply Exec.thenKeep (hg.state.store (d := 1) (Atom.num _ le_rfl).free le_rfl (by decide))
    intro t
    apply Exec.thenKeep (Exec.fixed (Atom.num _ (by decide)))
    intro q
    exact ((compact_powers hg).one (by decide)).cost (by decide)

theorem finish (hg : Placement db) :
    Exec key boundary fs xs h (Optimized.Emit.finish db) (Keep xs) 32 := by
  apply Exec.block (after := Keep (("qo_r",rvalue db key h) :: xs))
  · apply Exec.thenExact (r_init hg (by decide))
    apply Exec.one _ (by decide)
    exact hg.dest.store (neg (n := 4) (v := rvalue db key h)
      (hg.state.load (by decide)).free rfl (by decide)) (by decide) (by decide)
  · rintro _ _ rfl
    simp [Keep,restore,show xs.length+1-xs.length = 1 by omega]

theorem declarations (hd : Tuned.Script.Declarations b) :
    Runs key boundary fs xs h b (Keep xs) (b.length + 2) := by
  induction b generalizing h with
  | nil => exact (Runs.nil rfl).cost (by decide)
  | cons s b ih =>
    obtain ⟨fn,ps,rs,code,rfl⟩ := hd _ List.mem_cons_self
    rw [List.length_cons]
    apply Exec.thenKeep (Exec.funDef (post := Keep xs) rfl (by omega))
    intro k
    exact ih fun _ hs => hd _ (List.mem_cons_of_mem _ hs)

#assert_axioms Book.setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms declarations [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
