import Midfall.Compiler.Coverage.SyntaxSupply

/-! Template shape replaces valid literal expressions by one fixed literal. Switch labels stay unchanged. -/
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

open YulSemantics (Literal)
variable {d : Nat} {e : E}

def lit (l : Literal) : Literal := if LiteralOK l then .number 0 else .string ""

theorem lit_ok (l : Literal) : LiteralOK (lit l) ↔ LiteralOK l := by
  rw [lit]
  split
  · exact iff_of_true (by decide) ‹_›
  · exact iff_of_false (by decide) ‹_›

def reduced : Nat → E → E
  | 0,e => e
  | _+1,.lit l => .lit (lit l)
  | _+1,.var x => .var x
  | d+1,.builtin op es => .builtin op (es.map (reduced d))
  | d+1,.call f es => .call f (es.map (reduced d))

theorem reduce_expr (d : Nat) (n : Nat) (a : Names) (γ : Ctx) (e : E) :
    expr d a γ n (reduced d e) = expr d a γ n e := by
  induction d generalizing n e with
  | zero => rfl
  | succ d ih =>
    cases e <;> simp only [reduced,expr,lit_ok,List.length_map,List.all_map,
      Function.comp_def,ih]

def shapeStmt (rec : Body → Body) : S → S
  | .block b => .block (rec b)
  | .funDef f xs ys b => .funDef f xs ys (rec b)
  | .letDecl xs v => .letDecl xs (v.map (reduced expressionAllowance))
  | .assign xs e => .assign xs (reduced expressionAllowance e)
  | .exprStmt e => .exprStmt (reduced expressionAllowance e)
  | .cond e b => .cond (reduced expressionAllowance e) (rec b)
  | .forLoop i e p b => .forLoop (rec i) (reduced expressionAllowance e) (rec p) (rec b)
  | .switch e cs v =>
    .switch (reduced expressionAllowance e) (cs.map fun p => (p.1,rec p.2)) (v.map rec)
  | .break => .break
  | .continue => .continue
  | .leave => .leave

def shape : Nat → Body → Body
  | 0,b => b
  | d+1,b => b.map (shapeStmt (shape d))

theorem shape_nil (d : Nat) : shape d [] = [] := by cases d <;> rfl

theorem shape_append (d : Nat) (a b : Body) : shape d (a ++ b) = shape d a ++ shape d b := by
  cases d with
  | zero => rfl
  | succ => exact List.map_append

theorem shape_cons (d : Nat) (s : S) (b : Body) :
    shape (d+1) (s::b) = shapeStmt (shape d) s :: shape (d+1) b := rfl

theorem after_shape (γ : Ctx) (rec : Body → Body) (s : S) :
    γ.after (shapeStmt rec s) = γ.after s := by cases s <;> rfl

theorem afterAll_shape (γ : Ctx) (d : Nat) (b : Body) :
    γ.afterAll (shape d b) = γ.afterAll b := by
  cases d with
  | zero => rfl
  | succ d =>
    induction b generalizing γ with
    | nil => rfl
    | cons s b ih =>
      rw [shape_cons]
      change (γ.after _).afterAll _ = (γ.after s).afterAll b
      rw [after_shape,ih]

theorem proto_shape (d : Nat) (b : Body) : prototypes (shape d b) = prototypes b := by
  cases d with
  | zero => rfl
  | succ d =>
    induction b with
    | nil => rfl
    | cons s b ih =>
      rw [shape_cons]
      cases s <;> first | exact ih | exact congrArg (_ :: ·) ih

theorem enter_shape (γ : Ctx) (d : Nat) (b : Body) :
    γ.enter (shape d b) = γ.enter b := by rw [Ctx.enter,proto_shape]; rfl

theorem labels_shape (rec : Body → Body) (cs : Cases) (v : Option Body) :
    Labels (cs.map fun p => (p.1,rec p.2)) (v.map rec) ↔ Labels cs v := by
  simp only [Labels,Ne,Option.isSome_map,List.map_eq_nil_iff,List.map_map,Function.comp_def,
    List.forall_mem_map]

#assert_axioms reduce_expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms afterAll_shape [propext] native []
#assert_axioms proto_shape [propext] native []
#assert_axioms labels_shape [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
