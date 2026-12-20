import Midfall.Compiler.Coverage.SyntaxShape

/-! Preservation of the lexical checks under literal replacement. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {u x : String} {a sh xs ys : Names} {γ δ : Ctx} {cs : Table} {b : Body} {s : S}

variable {d : Nat}

theorem shape_alt (d : Nat) (v : Option Body) :
    (v.map (shape d)).getD [] = shape d (v.getD []) := by
  cases v with
  | none => exact (shape_nil d).symm
  | some => rfl

theorem line_shape (ih : ∀ γ b, region d a γ (shape d b) = region d a γ b) :
    line (region d a) a γ (shapeStmt (shape d) s) = line (region d a) a γ s := by
  cases s with
  | letDecl xs v =>
    cases v <;> simp only [shapeStmt,Option.map_none,Option.map_some,line,reduce_expr]
  | _ =>
    simp only [shapeStmt,line,reduce_expr,ih,proto_shape,afterAll_shape,labels_shape,shape_alt,
      List.all_map,Function.comp_def]

theorem seq_shape (ih : ∀ γ b, region d a γ (shape d b) = region d a γ b) :
    seq d a γ (shape (d+1) b) = seq d a γ b := by
  induction b generalizing γ with
  | nil => rfl
  | cons s b ind =>
    rw [shape_cons,seq,seq,spine,spine,line_shape ih,after_shape]
    exact congrArg (_ && ·) (ind (γ := γ.after s))

theorem region_shape (d : Nat) (a : Names) (γ : Ctx) (b : Body) :
    region d a γ (shape d b) = region d a γ b := by
  induction d generalizing γ b with
  | zero => rfl
  | succ d ih =>
    rw [region,region,proto_shape,enter_shape]
    exact congrArg (_ && ·) (seq_shape (γ := γ.enter b) (b := b) ih)

theorem region_of_shape {c : Body} (he : shape d b = shape d c)
    (hc : region d a γ c = true) : region d a γ b = true := by
  rw [← region_shape,he,region_shape,hc]

theorem seq_of_shape {c : Body} (he : shape (d+1) b = shape (d+1) c)
    (hc : seq d a γ c = true) : seq d a γ b = true := by
  rw [← seq_shape (region_shape d a),he,seq_shape (region_shape d a),hc]

theorem lit_num {x : Nat} (hx : x < 2^256) : lit (.number x) = .number 0 := by
  simp only [lit,LiteralOK,hx,ite_true]

#assert_axioms line_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms region_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms region_of_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms seq_of_shape [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
