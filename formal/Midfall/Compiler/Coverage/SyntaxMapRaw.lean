import Midfall.Compiler.Coverage.SyntaxProof

/-! Constant substitution without threading shadow lists. Applicability is proved from lexical typing. -/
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

variable {d n : Nat}

def mapExpr (cs : Table) (e : E) := inExpr Inline.exprFuel e cs []

def mapStmt (rec : Body → Body) (cs : Table) : S → S
  | .block b => .block (rec b)
  | .funDef f ps rs b => .funDef f ps rs (rec b)
  | .letDecl xs v => .letDecl xs (v.map (mapExpr cs))
  | .assign xs e => .assign xs (mapExpr cs e)
  | .exprStmt e => .exprStmt (mapExpr cs e)
  | .cond e b => .cond (mapExpr cs e) (rec b)
  | .switch e bs v => .switch (mapExpr cs e) (bs.map fun p => (p.1, rec p.2)) (v.map rec)
  | .forLoop i e p b => .forLoop (rec i) (mapExpr cs e) (rec p) (rec b)
  | .break => .break
  | .continue => .continue
  | .leave => .leave

def mapRaw : Nat → Table → Body → Body
  | 0,_,b => b
  | d+1,cs,b => b.map (mapStmt (mapRaw d cs) cs)

theorem raw_expr (h : Supply a cs) (hl : Local sh) (e : E) (n : Nat) :
    inExpr n e cs sh = inExpr n e cs [] := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    cases e with
    | lit => rfl
    | var x =>
      cases he : Inline.shadowed sh x with
      | false => simp [inExpr,he,Inline.shadowed]
      | true =>
        have h0 := h.none (hl.mem ((Inline.shadowed_true_iff_mem _ _).mp he))
        simp [inExpr,he,Inline.shadowed,h0]
    | builtin op es => simp only [inExpr,ih]
    | call f es => simp only [inExpr,ih]

theorem raw_nil (d : Nat) (cs : Table) : mapRaw d cs [] = [] := by cases d <;> rfl

theorem raw_append (d : Nat) (cs : Table) (x y : Body) :
    mapRaw d cs (x ++ y) = mapRaw d cs x ++ mapRaw d cs y := by
  cases d with
  | zero => rfl
  | succ d => exact List.map_append

theorem raw_cons (d : Nat) (cs : Table) (s : S) (b : Body) :
    mapRaw (d+1) cs (s::b) = mapStmt (mapRaw d cs) cs s :: mapRaw (d+1) cs b := rfl

def MapScan (d : Nat) (a : Names) : Prop :=
  ∀ {γ δ : Ctx} {sh : Names} {b : Body} (n : Nat),
    Bridge a γ δ → Local sh → region d a γ b = true →
      (inlineScan n δ.constants sh b).blks = mapRaw n δ.constants b

#assert_axioms raw_expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_cons [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
