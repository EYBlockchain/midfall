import Midfall.Compiler.Permissions.Bindings

/-! Control-flow transfer for sequencing, scope exit and function return. -/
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

def Active (key : Option (List UInt8)) (address : U256)
    (r : Flow Values) (ws : List U256) (s : EvmState) : Prop :=
  ∃ vs h, r.more = some (vs,h) ∧ Represents address vs ws ∧ Valid key address h s

def Returned (key : Option (List UInt8)) (address : U256) (ret : Option Heap)
    (s : EvmState) : Prop :=
  ∃ h, ret = some h ∧ Valid key address h s

def Covers (key : Option (List UInt8)) (address : U256) (r : Flow Vars)
    (V : RealVars) (s : EvmState) : Outcome → Prop
  | .normal => ∃ xs h, r.more = some (xs,h) ∧ Binds address xs V ∧ Valid key address h s
  | .leave => Returned key address r.returns s
  | .halt => True
  | .«break» | .«continue» => False

def Within (a b : Option Heap) : Prop :=
  ∀ {key address s}, Returned key address a s → Returned key address b s

def Extends (a b : Flow α) : Prop := a.more = b.more ∧ Within a.returns b.returns

theorem Within.refl (a : Option Heap) : Within a a := fun h => h

theorem Within.left (a b : Option Heap) : Within a (joinReturns a b) := by
  rintro _ _ _ ⟨x,rfl,h⟩
  cases b with
  | none => exact ⟨_,rfl,h⟩
  | some b => exact ⟨_,rfl,h.meet_left b⟩

theorem Within.right (a b : Option Heap) : Within b (joinReturns a b) := by
  rintro _ _ _ ⟨x,rfl,h⟩
  cases a with
  | none => exact ⟨_,rfl,h⟩
  | some a => exact ⟨_,rfl,h.meet_right a⟩

theorem next_ok {x : Result α} {f : α → Heap → Result β} {out : Flow β}
    (ok : next x f = some out) :
    ∃ pre, x = some pre ∧ Within pre.returns out.returns ∧
      ∀ v h, pre.more = some (v,h) → ∃ post, f v h = some post ∧ Extends post out := by
  cases x with
  | none => contradiction
  | some pre =>
    refine ⟨pre,rfl,?_⟩
    cases hp : pre.more with
    | none =>
      simp only [next,Option.bind_eq_bind,Option.bind_some,hp,Option.pure_def,Option.some.injEq] at ok
      subst out
      exact ⟨Within.refl _,fun _ _ eq => by contradiction⟩
    | some pair =>
      obtain ⟨a,h⟩ := pair
      cases hf : f a h with
      | none => simp [next,hp,hf] at ok
      | some y =>
        simp [next,hp,hf] at ok
        subst out
        refine ⟨Within.left _ _,?_⟩
        intro b k eq
        cases eq
        exact ⟨y,hf,rfl,Within.right _ _⟩

theorem Active.step {x : Result Values} {f : Values → Heap → Result β} {out : Flow β}
    (ok : next x f = some out) {pre : Flow Values} (hx : x = some pre)
    (h : Active key address pre ws s) :
    ∃ vs m post, Represents address vs ws ∧ Valid key address m s ∧
      f vs m = some post ∧ Extends post out := by
  obtain ⟨_,hp,_,step⟩ := next_ok ok
  cases Option.some.inj (hp.symm.trans hx)
  obtain ⟨vs,m,hm,hv,hs⟩ := h
  obtain ⟨post,hpost,he⟩ := step vs m hm
  exact ⟨vs,m,post,hv,hs,hpost,he⟩

theorem Active.lift {a b : Flow Values} (h : Active key address a ws s) (e : Extends a b) :
    Active key address b ws s := by
  obtain ⟨vs,h,hp,hv,hm⟩ := h
  exact ⟨_,_,e.1.symm.trans hp,hv,hm⟩

theorem Covers.lift (h : Covers key address u V s o) (e : Extends u t') :
    Covers key address t' V s o := by
  cases o with
  | normal =>
    obtain ⟨xs,m,hp,hv,hm⟩ := h
    exact ⟨_,_,e.1.symm.trans hp,hv,hm⟩
  | «leave» => exact e.2 h
  | _ => exact h

theorem Covers.stops {y : Flow Vars} (h : Covers key address u V s o) (ho : o ≠ .normal)
    (e : Within u.returns y.returns) : Covers key address y V s o := by
  cases o with
  | normal => contradiction
  | «leave» => exact e h
  | _ => exact h

theorem Covers.trim {x : Result Vars} (e : trim xs x = some t') (hx : x = some u)
    (h : Covers key address u W s o) (hv : Binds address xs V) :
    Covers key address t' (YulSemantics.restore (D := evm) V W) s o := by
  obtain ⟨_,hp,within,step⟩ := next_ok e
  cases Option.some.inj (hp.symm.trans hx)
  cases o with
  | normal =>
    obtain ⟨ys,m,hp,hy,hm⟩ := h
    obtain ⟨post,hpost,he⟩ := step ys m hp
    cases hpost
    exact ⟨_,_,he.1.symm,hv.restore hy,hm⟩
  | «leave» => exact within h
  | _ => exact h

theorem Covers.recover (rs : List Ident) (h : Covers key address u V s o)
    (ho : o = .normal ∨ o = .leave) :
    Active key address (recover rs u) (rs.map fun x => (VEnv.get (D := evm) V x).getD evm.zero) s := by
  have unknown := Represents.any address (rs.map fun x => (VEnv.get (D := evm) V x).getD evm.zero)
  rw [List.length_map] at unknown
  rcases ho with rfl | rfl
  · obtain ⟨xs,m,hp,hv,hm⟩ := h
    unfold Permissions.recover
    rw [hp]
    cases u.returns with
    | none => exact ⟨_,_,rfl,hv.outputs rs,hm⟩
    | some b => exact ⟨_,_,rfl,unknown,hm.meet_left b⟩
  · obtain ⟨m,hp,hm⟩ := h
    unfold Permissions.recover
    rw [hp]
    cases u.more with
    | none => exact ⟨_,_,rfl,unknown,hm⟩
    | some p => exact ⟨_,_,rfl,unknown,hm.meet_right p.2⟩


#assert_axioms next_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Active.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Covers.stops [propext, Classical.choice, Quot.sound] native []
#assert_axioms Covers.trim [propext, Classical.choice, Quot.sound] native []
#assert_axioms Covers.recover [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
