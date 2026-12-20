import Midfall.Compiler.Coverage.Vm.DirectBook
import Midfall.Compiler.Coverage.Vm.DirectRoom

/-! Helper calls consume their exact argument list and lexical environment, with result and heap preservation for arithmetic calls. -/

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

def PureCall (key : Option (List UInt8)) (fs : Funs) (h : Heap)
    (fn : String) (vs : Values) (v : Value) (d : Nat) : Prop :=
  ∀ n, d ≤ n → Finishes (applyFun (engine key boundary n) fs fn vs h)
    (fun ws k => ws = [v] ∧ k = h)

theorem Located.pure (hr : Located fs parent (.funDef fn ps rs b))
    (hb : Runs key boundary (hoist evm b :: parent) (ps.zip vs ++ zeros rs) h b (Exact ys h) d)
    (ho : rs.map (fun x => (Permissions.get (restore (ps.zip vs ++ zeros rs) ys) x).getD
      (.number 0)) = [v]) : PureCall key fs h fn vs v (d+1) := by
  intro n hn
  change Resolves fs fn ⟨ps,rs,b⟩ parent at hr
  apply hr.run (Exec.exactBlock hb) _ hn
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨ho,rfl⟩

theorem PureCall.invoke (hc : PureCall key fs h fn vs v d)
    (ha : List.Forall₂ (fun e u => Atom key boundary fs xs h e u n) args vs)
    (hn : 1 ≤ n) (hd : d ≤ n + args.length) (hm : n + args.length + 1 ≤ m) :
    Atom key boundary fs xs h (.call fn args) v m := by
  refine Eval.cost (Eval.call (Args.exact hn ha) ?_) hm
  rintro j hj _ _ ⟨rfl,rfl⟩
  exact hc j (hd.trans hj)

theorem Located.effect (hr : Located fs parent (.funDef fn ps [] b))
    (hb : Runs key boundary (hoist evm b :: parent) (ps.zip vs ++ zeros []) h b (Keep ys) d)
    (ha : List.Forall₂ (fun e u => Atom key boundary fs xs h e u n) args vs)
    (hn : 1 ≤ n) (hd : d + 1 ≤ n + args.length) (hm : n + args.length + 2 ≤ m) :
    Exec key boundary fs xs h (.exprStmt (.call fn args)) (Keep xs) m := by
  change Resolves fs fn ⟨ps,[],b⟩ parent at hr
  refine Exec.cost (Exec.keep (Eval.call (p := fun _ _ => True) (Args.exact hn ha) ?_)) hm
  rintro j hj _ _ ⟨rfl,rfl⟩
  exact hr.run (Exec.scopedBlock hb) (fun _ _ _ => trivial) (hd.trans hj)

def rvalue (db : Build) (key : Option (List UInt8)) (h : Heap) :=
  Permissions.read key h db.layout.prime

theorem r_init (hg : Placement db) (hn : 3 ≤ n) :
    Exec key boundary fs xs h (modulusAt db.layout)
      (Exact (("qo_r",rvalue db key h) :: xs) h) (n+1) :=
  Exec.introOne (hg.prime.load hn)

theorem addmod (ha : Free key boundary fs xs h a n) (hc : Free key boundary fs xs h c n)
    (hr : Permissions.get xs "qo_r" = some v) (hn : 1 ≤ n) (hd : n+4 ≤ d) :
    Atom key boundary fs xs h (plus a c) .unknown d :=
  Free.modular (.inr rfl) ha hc (Atom.var hr hn).free hn hd

theorem mulmod (ha : Free key boundary fs xs h a n) (hc : Free key boundary fs xs h c n)
    (hr : Permissions.get xs "qo_r" = some v) (hn : 1 ≤ n) (hd : n+4 ≤ d) :
    Atom key boundary fs xs h (mul a c) .unknown d :=
  Free.modular (.inl rfl) ha hc (Atom.var hr hn).free hn hd

#assert_axioms Located.pure [propext, Classical.choice, Quot.sound] native []
#assert_axioms PureCall.invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Located.effect [propext, Classical.choice, Quot.sound] native []
#assert_axioms r_init [propext, Classical.choice, Quot.sound] native []
#assert_axioms addmod [propext, Classical.choice, Quot.sound] native []
#assert_axioms mulmod [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
