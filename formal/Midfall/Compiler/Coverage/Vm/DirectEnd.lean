import Midfall.Compiler.Coverage.Vm.DirectSetup

/-! The final argument helper reuses the weighted family proof after constant substitution and renaming. -/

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

open Tuned.Script (Geometry)
open Optimized.Emit (argumentDecl)

theorem arguments (hg : Geometry l db B O family) (hv : boundary ≤ vkBase l)
    (ht : Writes.Suitable l B O)
    (he : family = (Callback.weighted db.layout O.terms.toList).map Write.emit)
    (hf : Located fs fs (argumentDecl db family)) :
    Exec key boundary fs xs h (.exprStmt (.call "qo_arguments" [])) (Keep xs) 35000 := by
  have hp := placement hg hv
  have hn := hg.supported.2.1
  have hc := hp.count
  rw [Tuned.arguments_body hg.bounds] at hf
  apply Located.effect (vs := []) (ys := [("qo_r",rvalue db key h)])
    (d := 34400) (n := 34500) hf _ .nil (by decide) (by decide) (by decide)
  apply Exec.thenExact (r_init hp (by decide))
  rw [he]
  exact (families hg.image hv ht hg.bounds.addresses (by omega)).cost (by omega)

theorem final_part (hg : Geometry l db B O family) (hv : boundary ≤ vkBase l)
    (ht : Writes.Suitable l B O)
    (he : family = (Callback.weighted db.layout O.terms.toList).map Write.emit)
    (hf : Located fs fs (argumentDecl db family)) :
    Runs key boundary fs xs h
      [.exprStmt (.call "qo_arguments" []),Optimized.Emit.finish db] (Keep xs) 35001 := by
  apply Exec.thenKeep (arguments hg hv ht he hf)
  intro k
  exact ((finish (placement hg hv)).one (by decide)).cost (by decide)

theorem gates_length (hg : Geometry l db B O family) (compact : Bool) :
    (Tuned.calls db compact).length ≤ 32768 := by
  rw [Tuned.calls,List.length_map,List.length_range]
  exact hg.supported.1.2.2.2.2.1.trans hg.bounds.powers

#assert_axioms arguments [propext, Classical.choice, Quot.sound] native []
#assert_axioms final_part [propext, Classical.choice, Quot.sound] native []
#assert_axioms gates_length [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
