import Midfall.Compiler.Coverage.SyntaxEngineOrder

/-! A successful permission check keeps exactly the same result at every larger fuel. -/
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

variable {a z : Engine}

theorem Extends.stage (hz : Extends a z) (key : Option (List UInt8)) (lim : Nat) :
    Extends (Permissions.stage key lim a) (Permissions.stage key lim z) := by
  constructor
  · intro fs xs h e
    cases e with
    | lit | var => exact .refl _
    | builtin => exact (hz.args _ _ _ _).next fun _ _ => .refl _
    | call => exact (hz.args _ _ _ _).next (hz.apply _ _)
  · intro fs xs h es
    cases es with
    | nil => exact .refl _
    | cons => exact (hz.args _ _ _ _).next fun _ _ =>
        (hz.expr _ _ _ _).next fun _ _ => .refl _
  · intro fs xs h s
    cases s with
    | funDef | «leave» | «continue» | «break» => exact .refl _
    | block => exact (hz.stmts _ _ _ _).trim _
    | letDecl ns e =>
      cases e with
      | none => exact .refl _
      | some => exact (hz.expr _ _ _ _).next fun _ _ => .refl _
    | assign | exprStmt => exact (hz.expr _ _ _ _).next fun _ _ => .refl _
    | cond =>
      apply (hz.expr _ _ _ _).next
      intro vs m
      match vs with
      | [v] => exact Improves.on_true (hz.stmt _ _ _ _)
      | [] | _::_::_ => exact .refl _
    | «switch» =>
      apply (hz.expr _ _ _ _).next
      intro vs m
      match vs with
      | [.number _] => exact hz.stmt _ _ _ _
      | [] | .number _::_::_ | .key::_::_ | .unknown::_::_ | [.key] | [.unknown] => exact .refl _
    | forLoop => exact ((hz.stmts _ _ _ _).next (fun _ _ => hz.loop _ _ _ _ _ _)).trim _
  · intro fs xs h b
    cases b with
    | nil => exact .refl _
    | cons => exact (hz.stmt _ _ _ _).next fun _ _ => hz.stmts _ _ _ _
  · intro fs xs h c p b
    apply (hz.expr _ _ _ _).next
    intro vs m
    match vs with
    | [.number v] =>
      dsimp only
      split
      · exact .refl _
      · exact (hz.stmt _ _ _ _).next fun _ _ =>
          (hz.stmt _ _ _ _).next fun _ _ => hz.loop _ _ _ _ _ _
    | [] | .number _::_::_ | .key::_::_ | .unknown::_::_ | [.key] | [.unknown] => exact .refl _

theorem monotone (h : n ≤ m) : Extends (engine key lim n) (engine key lim m) := by
  induction n generalizing m with
  | zero =>
    exact ⟨fun _ _ _ _ => .empty _,fun _ _ _ _ => .empty _,fun _ _ _ _ => .empty _,
      fun _ _ _ _ => .empty _,fun _ _ _ _ _ _ => .empty _⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [stage_succ,stage_succ]
      exact (ih (Nat.le_of_succ_le_succ h)).stage key lim

theorem by_run {post : Vars → Heap → Prop}
    (h₁ : Finishes ((engine key lim n).stmts fs xs h b) post) :
    Runs key lim fs xs h b post n :=
  fun _ hn => ((monotone hn).stmts _ _ _ _).finish h₁

#assert_axioms Extends.stage [propext, Classical.choice, Quot.sound] native []
#assert_axioms monotone [propext, Classical.choice, Quot.sound] native []
#assert_axioms by_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
