import Midfall.Compiler.Coverage.Vm.DirectRoom

/-! Count the emitted literal slots exactly, including all selector clears, powers, and structured family rows. -/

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
open Direct (chain initializeAt gateWrites gatePrefix)

theorem chain_length (db : Build) (n : Nat) :
    (chain db.layout db.yp n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chain,ih]

theorem gate_length (db : Build) (d : Nat) (rows : Direct.Gates) :
    (gateWrites db.layout db.gs d rows).length = rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [gateWrites,ih]

theorem literal_length (hg : Tuned.Script.Geometry l db B O family) :
    (allWrites db (Callback.weighted db.layout O.terms.toList)).length =
      db.layout.columns.length + 2 * db.layout.count + 3 := by
  have hc := hg.supported.2.1
  simp only [allWrites,gatePrefix,initializeAt,List.length_append,Layout.buckets,
    List.length_map,List.length_cons,List.length_nil,chain_length,gate_length,
    Callback.weighted_length,Array.length_toList]
  omega

#assert_axioms chain_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms gate_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms literal_length [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
