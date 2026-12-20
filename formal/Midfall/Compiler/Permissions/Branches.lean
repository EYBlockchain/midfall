import Midfall.Compiler.Permissions.Transfer

/-! Both branches are covered when a proof-dependent condition is unknown. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM


variable {key : Option (List UInt8)} {address : U256} {s t : EvmState}
  {heap a b : Heap} {p n : Nat}

variable {xs ys : Vars} {V W : List (Ident × U256)} {vs : Values} {ws : List U256}
  {v : Value} {w : U256} {ns : List Ident} {x : Ident}
variable {α β : Type} {r : Flow Values} {u t' : Flow Vars} {o : Outcome}

/-- Each retained binding represents either input to the join. -/
theorem joinVars_ok {zs : Vars} (e : joinVars xs ys = some zs) :
    (Binds address xs V ∨ Binds address ys V) → Binds address zs V := by
  induction xs generalizing ys V zs with
  | nil =>
    cases ys with
    | nil => cases e; exact fun h => h.elim id id
    | cons => contradiction
  | cons p xs ih =>
    cases ys with
    | nil => contradiction
    | cons q ys =>
      rcases p with ⟨x,a⟩
      rcases q with ⟨y,b⟩
      by_cases name : x = y
      · subst y
        cases he : joinVars xs ys with
        | none => simp [joinVars,he] at e
        | some rest =>
          simp [joinVars,he] at e
          subst zs
          intro h
          rcases h with h | h
          · cases h with
            | cons hv ht =>
              refine .cons ⟨hv.1,?_⟩ (ih he (.inl ht))
              split
              · exact hv.2
              · trivial
          · cases h with
            | cons hv ht =>
              refine .cons ⟨hv.1,?_⟩ (ih he (.inr ht))
              split
              · rename_i eq
                subst a
                exact hv.2
              · trivial
      · simp [joinVars,name] at e

abbrev Edge (key : Option (List UInt8)) (address : U256) (z : Option (Vars × Heap))
    (V : RealVars) (s : EvmState) : Prop :=
  ∃ xs h, z = some (xs,h) ∧ Binds address xs V ∧ Valid key address h s

theorem merge_ok {l r out : Option (Vars × Heap)} (ok : merge l r = some out)
    (h : Edge key address l V s ∨ Edge key address r V s) :
    Edge key address out V s := by
  rcases h with ⟨xs,a,rfl,hx,ha⟩ | ⟨ys,b,rfl,hy,hb⟩
  · cases r with
    | none => cases ok; exact ⟨_,_,rfl,hx,ha⟩
    | some pair =>
      obtain ⟨ys,b⟩ := pair
      cases e : joinVars xs ys with
      | none => simp [merge,e] at ok
      | some zs =>
        simp [merge,e] at ok
        subst out
        exact ⟨_,_,rfl,joinVars_ok e (.inl hx),ha.meet_left b⟩
  · cases l with
    | none => cases ok; exact ⟨_,_,rfl,hy,hb⟩
    | some pair =>
      obtain ⟨xs,a⟩ := pair
      cases e : joinVars xs ys with
      | none => simp [merge,e] at ok
      | some zs =>
        simp [merge,e] at ok
        subst out
        exact ⟨_,_,rfl,joinVars_ok e (.inr hy),hb.meet_right a⟩

theorem join_ok {l r : Result Vars} (ok : join l r = some u) :
    ∃ a b, l = some a ∧ r = some b ∧
    ∀ {key address V s o}, (Covers key address a V s o ∨ Covers key address b V s o) →
        Covers key address u V s o := by
  cases l with
  | none => contradiction
  | some a =>
    cases r with
    | none => contradiction
    | some b =>
      cases e : merge a.more b.more with
      | none => simp [join,e] at ok
      | some z =>
        simp [join,e] at ok
        subst u
        refine ⟨a,b,rfl,rfl,?_⟩
        intro key address V s o h
        cases o with
        | normal => exact merge_ok e h
        | «leave» => exact h.elim (Within.left _ _) (Within.right _ _)
        | _ => exact h.elim id id

theorem onTrue_pos {f : Unit → Result Vars} (ok : onTrue v xs heap f = some u)
    (h : Fits address v w) (hw : w ≠ 0) :
    ∃ y, f () = some y ∧ ∀ {key address V s o}, Covers key address y V s o →
      Covers key address u V s o := by
  have unknown (e : test v = none) :
      ∃ y, f () = some y ∧ ∀ {key address V s o}, Covers key address y V s o →
        Covers key address u V s o := by
    rw [onTrue,e] at ok
    obtain ⟨_,y,_,hy,hc⟩ := join_ok ok
    exact ⟨y,hy,fun h => hc (.inr h)⟩
  cases v with
  | key | unknown => exact unknown rfl
  | number x =>
    change x = w at h
    subst x
    exact ⟨u,by simpa only [onTrue,test,decide_eq_true hw] using ok,fun h => h⟩

theorem onTrue_neg {f : Unit → Result Vars} (ok : onTrue v xs heap f = some u)
    (h : Fits address v 0) (hx : Binds address xs V) (hs : Valid key address heap s) :
    Covers key address u V s .normal := by
  have unknown (e : test v = none) : Covers key address u V s .normal := by
    rw [onTrue,e] at ok
    obtain ⟨_,_,hpre,_,hc⟩ := join_ok ok
    cases hpre
    exact hc (.inl ⟨_,_,rfl,hx,hs⟩)
  cases v with
  | key | unknown => exact unknown rfl
  | number x =>
    change x = 0 at h
    subst x
    cases ok
    exact ⟨_,_,rfl,hx,hs⟩


#assert_axioms joinVars_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms merge_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms join_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms onTrue_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms onTrue_neg [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
