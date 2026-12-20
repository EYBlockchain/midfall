import Midfall.Compiler.Scope.Proof
import Midfall.Yul.Bridge

/-!
Two interpretations of source constants. Inline Yul admits only
numbers and booleans as literal syntax in this fragment. Use the
disjoint string-literal constructor as a tag carrying the identifier
of a resolved contract constant. Its value is looked up in the header
at evaluation time. Functions retain their own ordinary Yul variable
scope and cannot capture their caller's values.

No evaluation rules are changed. Both interpretations use the vendored
big-step relation, identical EVM operations and external-call relations.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

open YulSemantics (Dialect FDecl FScope FunEnv VEnv EResult Code Res Step
  EvalExpr EvalArgs ExecStmt ExecStmts ExecLoop Outcome hoist lookupFun selectSwitch bindZeros restore)
open Midfall.Yul

structure Interpretation where
  value : Literal → U256
  allowed : Literal → Prop
  zero : value (.number 0) = 0

def numeric : Interpretation := ⟨litValue,litWF,rfl⟩

def named (cs : Table) : Interpretation where
  value
    | .string x => BitVec.ofNat 256 ((cs.lookup x).getD 0)
    | l => litValue l
  allowed
    | .string x => ∃ n, cs.lookup x = some n ∧ n < 2^256
    | l => litWF l
  zero := rfl

@[reducible] def machine (L : Interpretation) (c : ExternalCalls) (gas : ExternalGas) :
    Dialect := { Bridge.Dialect c gas with litValue := L.value, litWF := L.allowed }

theorem ordinary (c : ExternalCalls) (gas : ExternalGas) :
    machine numeric c gas = Bridge.Dialect c gas := rfl

theorem machine_zero (L : Interpretation) (c : ExternalCalls) (gas : ExternalGas) :
    (machine L c gas).zero = 0 := L.zero

/- Tag a constant by *name*. Keep the variable namespace separate.
The grammar's identifier resolution for the two call constructors is
replayed at their original spellings. -/
mutual
def tagExpr (cs : Table) : E → E
  | .lit l => .lit l
  | .var x =>
    if (cs.lookup x).isSome then .lit (.string x) else .var x
  | .call f es => mkCall f (tagArgs cs es)
  | .builtin op es => mkCall (opName op) (tagArgs cs es)

def tagArgs (cs : Table) : List E → List E
  | [] => []
  | e::es => tagExpr cs e :: tagArgs cs es
end

mutual
def tagStmt (cs : Table) : S → S
  | .block a => .block (tagBody cs a)
  | .funDef f ps rs b => .funDef f ps rs (tagBody cs b)
  | .letDecl xs val => .letDecl xs (val.map (tagExpr cs))
  | .assign xs e => .assign xs (tagExpr cs e)
  | .cond e b => .cond (tagExpr cs e) (tagBody cs b)
  | .switch e arms other =>
      .switch (tagExpr cs e) (tagCases cs arms) (tagOption cs other)
  | .forLoop i e p b =>
      .forLoop (tagBody cs i) (tagExpr cs e) (tagBody cs p) (tagBody cs b)
  | .exprStmt e => .exprStmt (tagExpr cs e)
  | .break => .break
  | .continue => .continue
  | .leave => .leave

def tagBody (cs : Table) : Body → Body
  | [] => []
  | s::ss => tagStmt cs s :: tagBody cs ss

def tagCases (cs : Table) : Cases → Cases
  | [] => []
  | (l,b)::xs => (l,tagBody cs b)::tagCases cs xs

def tagOption (cs : Table) : Option Body → Option Body
  | none => none
  | some b => some (tagBody cs b)
end

variable {L R : Interpretation} {c : ExternalCalls} {gas : ExternalGas}
  {cs : Table} {γ : Ctx} {k : Nat} {e t : E} {s u : S} {a b : Body}

theorem constant_read {x : String} {n : Nat} (he : cs.lookup x = some n) (hn : n < 2^256) :
    (named cs).allowed (.string x) ∧
    (named cs).value (.string x) = numeric.value (.number n) := by
  refine ⟨⟨n,he,hn⟩,?_⟩
  change BitVec.ofNat 256 ((cs.lookup x).getD 0) = BitVec.ofNat 256 n
  rw [he];rfl

theorem literal_read (cs : Table) {l : Literal} (hl : LiteralOK l) :
    (named cs).allowed l ∧ (named cs).value l = numeric.value l := by
  cases l with
  | number n => exact ⟨hl,rfl⟩
  | bool b => exact ⟨hl,rfl⟩
  | string _ => exact False.elim hl


#assert_axioms ordinary [propext, Quot.sound] native []
#assert_axioms constant_read [propext] native []
#assert_axioms literal_read [propext] native []

end Midfall.CheckedGenerator.Scope

