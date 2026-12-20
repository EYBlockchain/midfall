import Midfall.Compiler.Coverage.SyntaxRead

/-! Thread the inliner exhaustion flag and its shadow list across statement boundaries. -/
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

open Inline (inlineStmtStep inlineStep initAcc stepAcc resetAcc SRes Acc)
variable {d : Nat}

theorem exhausted (rec : Names → Body → SRes) (cs : Table) (b : Body) (z : Acc) :
    (b.foldl (stepAcc rec cs) z).exhausted =
      (z.exhausted || (b.foldl (stepAcc rec cs) (resetAcc z)).exhausted) := by
  induction b generalizing z with
  | nil => simp [resetAcc]
  | cons s b ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,ih (stepAcc rec cs (resetAcc z) s)]
    rw [Inline.stepAcc_exhausted,Inline.stepAcc_exhausted,
      Inline.resetAcc_exhausted,Inline.resetAcc_sh,Inline.resetAcc_stepAcc]
    simp [Bool.or_assoc]

def step (d : Nat) (cs : Table) (sh : Names) (s : S) :=
  inlineStmtStep (inlineScan d cs) cs sh s

theorem scan_cons (d : Nat) (cs : Table) (sh : Names) (s : S) (b : Body) :
    inlineScan (d+1) cs sh (s::b) =
      ⟨(step d cs sh s).1 :: (inlineScan (d+1) cs (sh ++ boundOf s) b).blks,
        (step d cs sh s).2 || (inlineScan (d+1) cs (sh ++ boundOf s) b).exhausted⟩ := by
  rw [inlineScan,inlineScan,Inline.inlineStep_eq_foldl,Inline.inlineStep_eq_foldl,List.foldl_cons]
  rw [Inline.foldl_stepAcc_blks_split,exhausted]
  rfl

theorem bound_step (d : Nat) (cs : Table) (sh : Names) (s : S) :
    boundOf (step d cs sh s).1 = boundOf s := by cases s <;> rfl

theorem bound_scan (d : Nat) (cs : Table) (sh : Names) (b : Body) :
    (inlineScan d cs sh b).blks.flatMap boundOf = b.flatMap boundOf := by
  cases d with
  | zero => rfl
  | succ d =>
    induction b generalizing sh with
    | nil => rfl
    | cons s b ih =>
      rw [scan_cons]
      simp only [List.flatMap_cons,bound_step,ih]

structure Check (d : Nat) (δ : Ctx) (sh : Names) (b : Body) : Prop where
  safe : Local (b.flatMap boundOf)
  done : (inlineScan d δ.constants sh b).exhausted = false
  ok : regionCheck d δ b (inlineScan d δ.constants sh b).blks = true

def Nested (d : Nat) (a : Names) : Prop :=
  ∀ {γ δ : Ctx} {sh : Names} {b : Body},
    Bridge a γ δ → Local sh → region d a γ b = true → Check d δ sh b

structure LineCheck (d : Nat) (δ : Ctx) (sh : Names) (s : S) : Prop where
  safe : Local (boundOf s)
  done : (step d δ.constants sh s).2 = false
  ok : lineCheck (regionCheck d) δ s (step d δ.constants sh s).1 = true

structure SeqCheck (d : Nat) (δ : Ctx) (sh : Names) (b : Body) : Prop where
  safe : Local (b.flatMap boundOf)
  done : (inlineScan (d+1) δ.constants sh b).exhausted = false
  ok : spineCheck (regionCheck d) δ b (inlineScan (d+1) δ.constants sh b).blks = true

#assert_axioms scan_cons [propext] native []
#assert_axioms bound_scan [propext] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
