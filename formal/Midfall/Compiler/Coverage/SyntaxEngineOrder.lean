import Midfall.Compiler.Coverage.SyntaxSteps

/-! Increasing the analysis budget can only extend a successful abstract run. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

def Improves (s t : Result α) := ∀ r, s = some r → t = some r

structure Extends (fromE toE : Engine) : Prop where
  expr : ∀ fs xs h e, Improves (fromE.expr fs xs h e) (toE.expr fs xs h e)
  args : ∀ fs xs h es, Improves (fromE.args fs xs h es) (toE.args fs xs h es)
  stmt : ∀ fs xs h s, Improves (fromE.stmt fs xs h s) (toE.stmt fs xs h s)
  stmts : ∀ fs xs h b, Improves (fromE.stmts fs xs h b) (toE.stmts fs xs h b)
  loop : ∀ fs xs h c p b, Improves (fromE.loop fs xs h c p b) (toE.loop fs xs h c p b)

variable {r t : Result α} {a z : Engine}

theorem Improves.refl (r : Result α) : Improves r r := fun _ h => h

theorem Improves.empty (t : Result α) : Improves none t := fun _ h => nomatch h

theorem Improves.finish {post : α → Heap → Prop} (ht : Improves r t)
    (h : Finishes r post) : Finishes t post := by
  rcases h with e|⟨v,k,e,p⟩
  · exact .inl (ht _ e)
  · exact .inr ⟨v,k,ht _ e,p⟩

theorem Improves.next {f g : α → Heap → Result β} (ht : Improves r t)
    (hw : ∀ v h, Improves (f v h) (g v h)) :
    Improves (Permissions.next r f) (Permissions.next t g) := by
  cases r with
  | none => exact .empty _
  | some x =>
    rw [ht x rfl]
    obtain ⟨_|⟨v,h⟩,ret⟩ := x
    · exact .refl _
    · simp only [Permissions.next,Option.bind_eq_bind,Option.bind_some]
      cases he : f v h with
      | none => exact .empty _
      | some x => rw [hw v h x he]; exact .refl _

theorem Improves.trim {r t : Result Vars} (h : Improves r t) (xs : Vars) :
    Improves (Permissions.trim xs r) (Permissions.trim xs t) := h.next fun _ _ => .refl _

theorem Improves.on_true {f g : Unit → Result Vars} (hw : Improves (f ()) (g ())) :
    Improves (onTrue v xs h f) (onTrue v xs h g) := by
  rw [onTrue,onTrue]
  cases Permissions.test v with
  | some b => cases b <;> first | exact hw | exact .refl _
  | none =>
    cases he : f () with
    | none => exact .empty _
    | some z => rw [hw z he]; exact .refl _

theorem Extends.apply (hz : Extends a z) (fs : Funs) (x : String) (vs : Values) (h : Heap) :
    Improves (applyFun a fs x vs h) (applyFun z fs x vs h) := by
  rw [applyFun,applyFun]
  cases YulSemantics.lookupFun fs x with
  | none => exact .empty _
  | some pair =>
    rcases pair with ⟨fd,env⟩
    dsimp only
    cases he : a.stmt env (fd.params.zip vs ++ zeros fd.rets) h (.block fd.body) with
    | none => exact .empty _
    | some w => rw [hz.stmt _ _ _ _ w he]; exact .refl _

#assert_axioms Improves.finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms Improves.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Improves.trim [propext, Classical.choice, Quot.sound] native []
#assert_axioms Improves.on_true [propext, Classical.choice, Quot.sound] native []
#assert_axioms Extends.apply [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
