import Midfall.Compiler.Coverage.Vm.DirectEnd

/-! Uniform memory permission coverage for the actual optimized Direct program, for ordinary and compact optimizer configurations. -/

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

theorem body (hg : Geometry l db B O family) (hv : boundary ≤ vkBase l)
    (ht : Writes.Suitable l B O)
    (he : family = (Callback.weighted db.layout O.terms.toList).map Write.emit)
    (hlen : es.length = db.gs.length)
    (hex : ∀ x ∈ es, Tuned.E db compact st 32768 x) :
    Runs key boundary (hoist evm (Tuned.body db family compact st es) :: fs)
      xs h (Tuned.body db family compact st es)
      (Keep (setupVars db compact xs)) 350000 := by
  let code := Tuned.body db family compact st es
  let decl := Tuned.Script.declarations db family compact st es
  let tail : Body := [.exprStmt (.call "qo_arguments" []),Optimized.Emit.finish db]
  have hp := placement hg hv
  have hc : Book db compact st (hoist evm code :: fs) (hoist evm code :: fs) :=
    Book.here Tuned.Script.helpers_here
  have hargs : Located (hoist evm code :: fs) (hoist evm code :: fs)
      (argumentDecl db family) := located Tuned.Script.arguments_named
  have h₁ : decl.length ≤ 32773 := Tuned.Script.decl_length hg compact st es
  have h₂ := Tuned.Script.setup_length db compact
  have h₃ := gates_length hg compact
  change Runs _ _ _ _ _ (decl ++ Tuned.setup db compact ++ Tuned.calls db compact ++ tail) _ _
  rw [List.append_assoc,List.append_assoc]
  apply Runs.keeping (declarations (b := decl) Tuned.Script.decl) _
    (n := 310000) (by omega) (by omega)
  intro k
  apply Runs.keeping (hc.setup hp) _ (n := 300000) (by omega) (by omega)
  intro t
  apply Runs.keeping (gates hp hg.bounds.addresses hlen hex) _
    (n := 35001) (by omega) (by omega)
  intro z
  exact final_part hg hv ht he hargs

theorem program (hg : Geometry l db B O family) (hv : boundary ≤ vkBase l)
    (ht : Writes.Suitable l B O)
    (he : family = (Callback.weighted db.layout O.terms.toList).map Write.emit)
    (hshape : Tuned.Shape db family g) :
    Runs key boundary fs xs h (Optimized.program db g.body) (Keep xs) 350003 := by
  obtain ⟨compact,es,hb,hlen,hex⟩ := hshape
  rw [hb]
  have hp := placement hg hv
  apply Exec.thenKeep (hp.prime.store (d := 1) (Atom.num _ le_rfl).free le_rfl (by decide))
  intro k
  apply Exec.one _ (by decide)
  apply Exec.block (body hg hv ht he hlen hex)
  rintro _ _ rfl
  cases compact
  · simp [Keep,setupVars,restore]
  · simp [Keep,setupVars,restore,show xs.length+1-xs.length = 1 by omega]

theorem permissions (hi : Writes.Image l B db)
    (hs : Direct.Structured.Supported db B O) (ho : OptimizerInput db family)
    (ht : Writes.Suitable l B O)
    (he : family = (Callback.weighted db.layout O.terms.toList).map Write.emit)
    (hv : boundary ≤ vkBase l)
    (hshape : Tuned.Shape db family g) :
    Runs key boundary fs xs h (Optimized.program db g.body) (Same xs) 1600000 := by
  apply Runs.weaken (program ⟨hi,hs,ho⟩ hv ht he hshape) _ (by decide)
  rintro _ _ rfl
  rfl

#assert_axioms body [propext, Classical.choice, Quot.sound] native []
#assert_axioms program [propext, Classical.choice, Quot.sound] native []
#assert_axioms permissions [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
