import Midfall.Compiler.Permissions.Eval

/-! Preservation of concrete bindings by the abstract interpreter. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM


abbrev RealVars := List (Ident × U256)

def Binding (address : U256) (l : Ident × Value) (r : Ident × U256) : Prop :=
  l.1 = r.1 ∧ Fits address l.2 r.2

abbrev Binds (address : U256) := List.Forall₂ (Binding address)
abbrev Represents (address : U256) := List.Forall₂ (Fits address)

variable {key : Option (List UInt8)} {address : U256} {s t : EvmState}
  {heap a b : Heap} {p n : Nat}

variable {xs ys : Vars} {V W : List (Ident × U256)} {vs : Values} {ws : List U256}
  {v : Value} {w : U256} {ns : List Ident} {x : Ident}

theorem Represents.one (h : Represents address vs [w]) :
    ∃ v, vs = [v] ∧ Fits address v w := by
  cases h with
  | cons h tail => cases tail; exact ⟨_,rfl,h⟩

theorem Represents.zip (h : Represents address vs ws) (ns : List Ident) :
    Binds address (ns.zip vs) (ns.zip ws) := by
  induction h generalizing ns with
  | nil => simp
  | cons hv _ ih =>
    cases ns with
    | nil => exact .nil
    | cons _ ns => exact .cons ⟨rfl,hv⟩ (ih ns)

theorem Represents.any (address : U256) (ws : List U256) :
    Represents address (List.replicate ws.length .unknown) ws := by
  induction ws with
  | nil => exact .nil
  | cons _ _ ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .cons True.intro ih

theorem Binds.append (h : Binds address xs V) (i : Binds address ys W) :
    Binds address (xs ++ ys) (V ++ W) := by
  induction h with
  | nil => exact i
  | cons hv _ ih => exact .cons hv ih

theorem Binds.restore (h : Binds address xs V) (i : Binds address ys W) :
    Binds address (restore xs ys) (YulSemantics.restore (D := evm) V W) := by
  unfold Permissions.restore YulSemantics.restore
  rw [h.length_eq,i.length_eq]
  generalize W.length - V.length = n
  induction i generalizing n with
  | nil => simp only [List.drop_nil]; exact .nil
  | cons hv hr ih =>
    cases n with
    | zero => exact .cons hv hr
    | succ n => exact ih n

theorem Binds.zeros (address : U256) (ns : List Ident) :
    Binds address (zeros ns) (YulSemantics.bindZeros evm ns) := by
  induction ns with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ⟨rfl,rfl⟩ ih

theorem Binds.set (h : Binds address xs V) (x : Ident) (hw : Fits address v w) :
    Binds address (set xs x v) (VEnv.set (D := evm) V x w) := by
  induction h with
  | nil => exact .nil
  | @cons a b xs V hab h ih =>
    rcases a with ⟨y,u⟩
    rcases b with ⟨z,r⟩
    change y = z ∧ Fits address u r at hab
    obtain ⟨rfl,hu⟩ := hab
    rw [Permissions.set,VEnv.set]
    split
    · exact .cons ⟨rfl,hw⟩ h
    · exact .cons ⟨rfl,hu⟩ ih

theorem Binds.setMany (h : Binds address xs V) (ns : List Ident) (hw : Represents address vs ws) :
    Binds address (setMany xs ns vs) (VEnv.setMany (D := evm) V ns ws) := by
  unfold Permissions.setMany VEnv.setMany
  have hp := Represents.zip hw ns
  generalize ns.zip vs = l at hp ⊢
  generalize ns.zip ws = r at hp ⊢
  induction hp generalizing xs V with
  | nil => exact h
  | @cons a b _ _ hab _ ih =>
    rcases a with ⟨y,u⟩
    rcases b with ⟨z,r⟩
    change y = z ∧ Fits address u r at hab
    obtain ⟨rfl,hu⟩ := hab
    exact ih (h.set y hu)

theorem Binds.lookup (h : Binds address xs V) (x : Ident) :
    Option.Rel (Fits address) (get xs x) (VEnv.get (D := evm) V x) := by
  induction h with
  | nil => exact .none
  | @cons a b _ _ hab _ ih =>
    rcases a with ⟨y,u⟩
    rcases b with ⟨z,r⟩
    change y = z ∧ Fits address u r at hab
    obtain ⟨rfl,hu⟩ := hab
    by_cases e : y = x
    · simp only [get,VEnv.get,List.find?_cons,e,decide_true,Option.map_some]
      exact .some hu
    · simp only [get,VEnv.get,List.find?_cons,e,decide_false]
      exact ih

theorem Binds.lookup_value (h : Binds address xs V) (hx : VEnv.get (D := evm) V x = some w) :
    ∃ v, get xs x = some v ∧ Fits address v w := by
  have hv := Binds.lookup h x
  rw [hx] at hv
  generalize get xs x = u at hv ⊢
  cases hv with | some hv => exact ⟨_,rfl,hv⟩

theorem Binds.outputs (h : Binds address xs V) (rs : List Ident) :
    Represents address (rs.map fun x => (get xs x).getD (.number 0))
      (rs.map fun x => (VEnv.get (D := evm) V x).getD evm.zero) := by
  induction rs with
  | nil => exact .nil
  | cons r _ ih =>
    refine .cons ?_ ih
    change Fits address ((get xs r).getD (.number 0)) ((VEnv.get (D := evm) V r).getD evm.zero)
    have hp := h.lookup r
    generalize get xs r = u at hp ⊢
    generalize VEnv.get (D := evm) V r = w at hp ⊢
    cases hp with
    | none => rfl
    | some hv => exact hv


#assert_axioms Represents.zip [propext, Classical.choice, Quot.sound] native []
#assert_axioms Binds.restore [propext, Classical.choice, Quot.sound] native []
#assert_axioms Binds.setMany [propext, Classical.choice, Quot.sound] native []
#assert_axioms Binds.outputs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
