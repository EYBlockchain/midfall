import Midfall.Compiler.Coverage.Vm.DirectFamilies
import Midfall.Compiler.Coverage.Vm.OptVerify
import Midfall.Compiler.Coverage.SyntaxResolve

/-! All optimized memory slots and existing contiguous views lie within the advertised memory floor and word bounds. -/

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

def Room (p : Nat) : Prop := boundary ≤ p ∧ p+32 ≤ 2^256

structure Placement (db : Build) : Prop where
  high : Tuned.High db
  y : Room db.yp
  dest : Room db.dest
  prime : Room db.layout.prime
  state : Room db.layout.state
  selector : ∀ i, i < db.layout.columns.length → Room (db.layout.selector + 32*i)
  power : ∀ i, i < db.layout.count → Room (db.layout.power i)
  bucket : ∀ label ∈ db.layout.buckets, Room (db.layout.bucket label)
  endPower : db.layout.power db.layout.count < 2^256
  selectors : db.layout.columns.length ≤ 128
  count : db.layout.count ≤ 32768

theorem placement (hg : Tuned.Script.Geometry l db B O family) (hv : boundary ≤ vkBase l) :
    Placement db := by
  have hi := hg.image
  have hp := hg.bounds.addresses
  have hs := state hi hv
  have hsel := selector hi hv
  have hy : boundary ≤ db.yp := by
    rw [hi.challenge]
    have := hi.mem.first
    omega
  have hd : boundary ≤ db.dest := by
    rw [hi.result]
    have := hi.mem.first
    have := hi.mem.second
    omega
  refine ⟨Tuned.high hi hg.supported hv,⟨hy,hg.bounds.y.2⟩,⟨hd,hg.bounds.output.2⟩,
    ⟨?_,hp.prime.2⟩,⟨hs,hp.main.2⟩,?_,?_,?_,hg.power_hi le_rfl,hg.bounds.selectors,hg.bounds.powers⟩
  · rw [Layout.prime]; omega
  · intro j hj
    have hu := hp.inside (a := db.layout.selector + 32*j) (.inl (by omega))
    exact ⟨by omega,hu.2⟩
  · intro j hj
    exact ⟨internal hi hv (Layout.power_internal hj),(hp.power hj).2⟩
  · intro a ha
    exact ⟨internal hi hv (Layout.bucket_internal ha),(hp.bucket ha).2⟩

theorem Placement.room (hg : Placement db) (hp : Writes.Word p) (he : Tuned.Existing db p) :
    Room p := ⟨hg.high _ he,hp.2⟩

theorem Room.load (hp : Room p) (hn : 3 ≤ n) :
    Atom key boundary fs xs h (load (num p)) (Permissions.read key h p) n :=
  Atom.wordLoad (n := 1) (.num p le_rfl) hp.1 hp.2 le_rfl hn

theorem Room.store (hp : Room p) (ha : Free key boundary fs xs h e d)
    (hd : 1 ≤ d) (hn : d+3 ≤ n) :
    Exec key boundary fs xs h (put (num p) e) (Keep xs) (n+1) :=
  Free.store (Atom.num p hd) ha hd (word_address hp.1 hp.2) hn

#assert_axioms placement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Placement.room [propext, Classical.choice, Quot.sound] native []
#assert_axioms Room.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Room.store [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
