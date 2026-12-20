import Midfall.Compiler.Coverage.Vm.DirectFamilies
import Midfall.Compiler.Coverage.Vm.OptVerify
import Midfall.Compiler.Coverage.SyntaxResolve

/-! The helper chosen by the arithmetic checker is the lexically scoped declaration seen by the permission interpreter. -/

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

def Located (fs parent : Funs) : S → Prop
  | .funDef n ps rs b => Resolves fs n ⟨ps,rs,b⟩ parent
  | _ => False

theorem located (hn : Tuned.Script.Named [whole] s) :
    Located (hoist evm whole :: fs) (hoist evm whole :: fs) s := by
  cases s <;> try contradiction
  rename_i fn ps rs block
  obtain ⟨inner,hf⟩ := hn
  rw [Optimized.find] at hf
  split at hf
  · rename_i d hd
    have := (Prod.mk.inj (Option.some.inj hf)).1
    subst d
    obtain ⟨⟨x,decl⟩,hr,he⟩ := Option.map_eq_some_iff.mp hd
    change decl = _ at he
    subst decl
    change lookupFun (hoist evm whole :: fs) fn = _
    rw [lookupFun,hr]
  · contradiction

theorem Located.push (hh : Located fs parent s) : Located ([]::fs) parent s := by
  cases s <;> try contradiction
  exact Resolves.push hh

structure Book (db : Build) (compact : Bool) (st : Stats) (fs parent : Funs) : Prop where
  clear : Located fs parent Optimized.Emit.zeroWords
  power : 0 < st.powers → Located fs parent (Optimized.Emit.powerHelper db.layout)
  dot : 0 < st.dots → Located fs parent (Optimized.Emit.sumHelper db.layout)
  matrix : compact = true → Located fs parent (CompactDirect.convolution db.layout)

theorem Book.here (hh : Tuned.Script.Helpers db compact st [whole]) :
    Book db compact st (hoist evm whole :: fs) (hoist evm whole :: fs) :=
  ⟨located hh.clear,fun hp => located (hh.power hp),fun hd => located (hh.dot hd),
    fun hc => located (hh.matrix hc)⟩

theorem Book.push (hb : Book db compact st fs parent) :
    Book db compact st ([]::fs) parent :=
  ⟨hb.clear.push,fun hp => (hb.power hp).push,fun hd => (hb.dot hd).push,
    fun hc => (hb.matrix hc).push⟩

#assert_axioms located [propext, Classical.choice, Quot.sound] native []
#assert_axioms Located.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.here [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.push [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
