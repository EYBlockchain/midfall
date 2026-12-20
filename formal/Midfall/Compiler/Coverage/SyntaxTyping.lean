import Midfall.Compiler.Backend.Spine
import Midfall.Compiler.Coverage.Flow.Table

/-!
Sufficient binding and arity checks for a template region. The table
contains guaranteed name declarations only. The concrete constant
values and the additional optional functions need not be known here.
-/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

def atom (x : String) := Flow.lower x || x == "Q_EVAL_CPTR"

def Local (xs : Names) : Prop := xs.all atom = true

instance (xs : Names) : Decidable (Local xs) := by unfold Local; infer_instance

def Name (x : String) : Prop :=
  Text.identTok x = true ∧
    (∀ a ∈ x.toList, a.toNat < 128 ∧ (a.isAlphanum = true ∨ a = '_')) ∧
    x ∉ forbidden ∧ YulSemantics.EVM.parse x = none

instance (x : String) : Decidable (Name x) := by unfold Name; infer_instance

theorem name_iff (x : String) : Name x ↔ SafeName x := by
  rw [Name,SafeName,Text.ident_eq]

def Free (γ : Ctx) (xs : Names) : Prop :=
  Local xs ∧ xs.Nodup ∧ ∀ x ∈ xs, Name x ∧ x ∉ γ.used

instance (γ : Ctx) (xs : Names) : Decidable (Free γ xs) := by unfold Free; infer_instance

def inlinerGap := expressionAllowance - Inline.exprFuel

/-- The inliner and the subsequent scope check have separate depth
limits. Deep expressions can still use locals, calls and literals. -/
def expr : Nat → Names → Ctx → Nat → E → Bool
  | 0,_,_,_,_ => false
  | _+1,_,_,k,.lit l => decide (k = 1 ∧ LiteralOK l)
  | d+1,allowed,γ,k,.var x =>
    decide (k = 1 ∧ (x ∈ γ.vars ∨ (inlinerGap ≤ d ∧ x ∈ allowed)))
  | d+1,allowed,γ,k,.builtin op es =>
    decide (Scope.builtin op = some (es.length,k)) &&
      es.all (expr d allowed γ 1)
  | d+1,allowed,γ,k,.call f es =>
    decide (Name f ∧ γ.functions.lookup f = some (es.length,k)) &&
      es.all (expr d allowed γ 1)

def line (rec : Ctx → Body → Bool) (allowed : Names) (γ : Ctx) : S → Bool
  | .block a => rec γ a
  | .funDef f ps rs a =>
      decide (γ.inInit = false ∧ γ.functions.lookup f = some (ps.length,rs.length) ∧
        Free γ (ps ++ rs)) && rec (γ.fn ps rs) a
  | .letDecl xs none => decide (xs ≠ [] ∧ Free γ xs)
  | .letDecl xs (some e) => decide (xs ≠ [] ∧ Free γ xs) && expr expressionAllowance allowed γ xs.length e
  | .assign xs e => decide (γ.Targets xs) && expr expressionAllowance allowed γ xs.length e
  | .cond e a => expr expressionAllowance allowed γ 1 e && rec γ a
  | .switch e cs d =>
      expr expressionAllowance allowed γ 1 e && decide (Labels cs d) &&
        cs.all (fun p => rec γ p.2) && rec γ (d.getD [])
  | .forLoop i e p a =>
      let outer := γ.afterAll i
      decide (prototypes i = []) && rec (γ.loop false true) i &&
        expr expressionAllowance allowed outer 1 e && rec (outer.loop false) p && rec (outer.loop true) a
  | .exprStmt e => expr expressionAllowance allowed γ 0 e
  | .break | .continue => γ.inLoop
  | .leave => γ.inFun

def spine (rec : Ctx → Body → Bool) (allowed : Names) : Ctx → Body → Bool
  | _,[] => true
  | γ,s::a => line rec allowed γ s && spine rec allowed (γ.after s) a

def region : Nat → Names → Ctx → Body → Bool
  | 0,_,_,_ => false
  | d+1,allowed,γ,b => decide (Free γ ((prototypes b).map Prod.fst)) &&
    spine (region d allowed) allowed (γ.enter b) b

def seq (d : Nat) (allowed : Names) (γ : Ctx) (b : Body) :=
  spine (region d allowed) allowed γ b

theorem seq_append (d : Nat) (allowed : Names) (γ : Ctx) (a b : Body) :
    seq d allowed γ (a ++ b) =
      (seq d allowed γ a && seq d allowed (γ.afterAll a) b) := by
  unfold seq
  induction a generalizing γ with
  | nil => rfl
  | cons s a ih => simp only [List.cons_append,spine,ih,Bool.and_assoc]; rfl

theorem region_eq (d : Nat) (allowed : Names) (γ : Ctx) (b : Body) :
    region (d+1) allowed γ b = true ↔
      Free γ ((prototypes b).map Prod.fst) ∧ seq d allowed (γ.enter b) b = true := by
  rw [region,Bool.and_eq_true,decide_eq_true_eq]
  rfl

#assert_axioms name_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms seq_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms region_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
