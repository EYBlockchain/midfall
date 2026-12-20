import Midfall.Compiler.Coverage.Vm.DirectLiteralLength
import Midfall.Compiler.Coverage.Vm.DirectLiteralHigh

/-! After closing the actual contract constants, the literal numerator passes the permission check above the reserved prefix. -/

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

open Syntax.LiteralDirect (allWrites)
open Direct.Structured (closedFamilies)
variable {cs : Source.Table}

theorem all_valid (hg : Tuned.Script.Geometry l db B O family)
    (ht : Writes.Suitable l B O) :
    Writes.Valid 402 (allWrites db (Callback.weighted db.layout O.terms.toList)) := by
  have hp := hg.bounds.addresses
  have hn := hg.supported.2.1
  unfold Writes.Valid allWrites
  rw [List.forall_mem_append,List.forall_mem_append]
  exact ⟨⟨(hp.initial hg.bounds.y).mono (by decide),
    hp.middle hg.image.mem.inputs (by rw [Array.length_toList]; omega) ht.terms⟩,
    by simpa using (hp.last hg.bounds.output).mono (show 4 ≤ 402 by decide)⟩

theorem all_raised (hg : Tuned.Script.Geometry l db B O family)
    (ht : Writes.Suitable l B O) (hv : boundary ≤ vkBase l) :
    Raised (allWrites db (Callback.weighted db.layout O.terms.toList)) := by
  have hp := placement hg hv
  unfold Raised allWrites
  rw [List.forall_mem_append,List.forall_mem_append]
  refine ⟨⟨literal_prefix hg hv,weighted hg.image hv ht.terms⟩,?_⟩
  simp only [List.mem_singleton,forall_eq]
  exact ⟨hp.dest.1,hp.state.1⟩

theorem literal_code (hg : Tuned.Script.Geometry l db B O family)
    (ht : Writes.Suitable l B O)
    (he : family = (Callback.weighted db.layout O.terms.toList).map Write.emit)
    (hv : boundary ≤ vkBase l) :
    Runs key boundary fs xs h (Direct.Structured.code cs db family) (Keep xs) 70000 := by
  rw [Direct.Structured.code,Direct.Structured.terms_closed,Tuned.arguments_closed hg.bounds]
  apply Exec.one _ (by decide)
  apply Exec.block (after := Keep xs)
  · have hh := literal_length hg
    have hc := hg.bounds.powers
    have hn := hg.bounds.selectors
    rw [he]
    rw [show Direct.terms db ((Callback.weighted db.layout O.terms.toList).map Write.emit) =
          (allWrites db (Callback.weighted db.layout O.terms.toList)).map Write.emit by
        simp [Direct.terms,allWrites]]
    exact (writes (all_valid hg ht) (all_raised hg ht hv)).cost (by omega)
  · rintro _ _ rfl
    simp [Keep,restore]

theorem literal (hi : Writes.Image l B db)
    (hs : Direct.Structured.Supported db B O) (ho : OptimizerInput db family)
    (ht : Writes.Suitable l B O)
    (he : family = (Callback.weighted db.layout O.terms.toList).map Write.emit)
    (hv : boundary ≤ vkBase l) :
    Runs key boundary fs xs h (Direct.Structured.code cs db family) (Same xs) 1600000 := by
  apply Runs.weaken (literal_code ⟨hi,hs,ho⟩ ht he hv) _ (by decide)
  rintro _ _ rfl
  rfl

theorem literal_closed {o : Direct.Product} (hi : Writes.Image l B o.build)
    (hs : Direct.Structured.Supported o.build B O) (ho : OptimizerInput o.build family)
    (ht : Writes.Suitable l B O)
    (he : family = (Callback.weighted o.build.layout O.terms.toList).map Write.emit)
    (hv : boundary ≤ vkBase l) :
    Runs key boundary fs xs h
      (Solidity.closed (.direct o family) (Solidity.numerator (.direct o family)))
      (Same xs) 1600000 :=
  literal (cs := Midfall.LoweringV2.constTableOf o.result.out.model) hi hs ho ht he hv

#assert_axioms literal_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms all_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms all_raised [propext, Classical.choice, Quot.sound] native []
#assert_axioms literal_code [propext, Classical.choice, Quot.sound] native []
#assert_axioms literal [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
