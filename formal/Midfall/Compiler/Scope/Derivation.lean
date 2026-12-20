import Midfall.Compiler.Scope.Relation

/-! Every validated region has the same code relation, from identifiers
interpreted by the source header to the inliner's actual tree. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

open YulSemantics (Dialect FDecl FScope FunEnv VEnv EResult Code Res Step
  EvalExpr EvalArgs ExecStmt ExecStmts ExecLoop Outcome hoist lookupFun selectSwitch bindZeros restore)
open Midfall.Yul

variable {L R : Interpretation} {c : ExternalCalls} {gas : ExternalGas}
  {cs : Table} {γ : Ctx} {k : Nat} {e t : E} {s u : S} {a b : Body}

private theorem arguments {es ts : List E} (hn : es.length = ts.length)
    (h : ∀ p ∈ es.zip ts, Similar (named cs) numeric (.expr (tagExpr cs p.1)) (.expr p.2)) :
    Similar (named cs) numeric (.args (tagArgs cs es)) (.args ts) := by
  induction es generalizing ts with
  | nil =>
    cases ts <;> simp only [List.length_cons,List.length_nil] at hn
    · rw [tagArgs]; exact .nil
    · contradiction
  | cons e es ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [List.zip_cons_cons] at h
      rw [tagArgs]
      exact .more (h (e,t) List.mem_cons_self)
        (ih (Nat.succ.inj hn) (fun p hp => h p (List.mem_cons_of_mem _ hp)))

theorem Read.similar (h : Read γ k e t) :
    Similar (named γ.constants) numeric (.expr (tagExpr γ.constants e)) (.expr t) := by
  induction h with
  | literal ok =>
    rw [tagExpr]
    have hv := literal_read γ.constants ok
    exact .literal hv.1 (literal_ok ok) hv.2
  | «variable» _ hn =>
    simp only [tagExpr,hn,Option.isSome_none,Bool.false_eq_true,ite_false]
    exact .variable
  | constant _ he hn =>
    simp only [tagExpr,he,Option.isSome_some,ite_true]
    have hv := constant_read he hn
    exact .literal hv.1 hn hv.2
  | builtin _ hl _ ih =>
    rw [tagExpr,builtin_call]
    exact .builtin (arguments hl ih)
  | call hs _ hl _ ih =>
    rw [tagExpr,no_builtin hs]
    exact .call (arguments hl ih)

theorem Ctx.after_constants (γ : Ctx) (s : S) :
    (γ.after s).constants = γ.constants := by cases s <;> rfl

theorem Ctx.afterAll_constants (γ : Ctx) (b : Body) :
    (γ.afterAll b).constants = γ.constants := by
  induction b generalizing γ with
  | nil => rfl
  | cons s b ih => exact (ih (γ.after s)).trans (γ.after_constants s)

private theorem tagDefault (cs : Table) (d : Option Body) :
    (tagOption cs d).getD [] = tagBody cs (d.getD []) := by
  cases d <;> simp only [tagOption,Option.getD_none,Option.getD_some,tagBody]

private theorem select_arms {xs ys : Cases} {d f : Option Body}
    (safe : ∀ a ∈ xs, LiteralOK a.1)
    (size : xs.length = ys.length)
    (labels : ∀ p ∈ xs.zip ys, p.1.1 = p.2.1)
    (arms : ∀ p ∈ xs.zip ys, Similar (named cs) numeric
      (.stmts (tagBody cs p.1.2)) (.stmts p.2.2))
    (alt : Similar (named cs) numeric (.stmts (tagBody cs (d.getD []))) (.stmts (f.getD [])))
    (v : U256) : Similar (named cs) numeric
      (.stmts ((named cs).select v (tagCases cs xs) (tagOption cs d)))
      (.stmts (numeric.select v ys f)) := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp size.symm
    rw [hy,tagCases]
    simp only [Interpretation.select,List.find?_nil,tagDefault]
    exact alt
  | cons p xs ih =>
    cases ys with
    | nil => contradiction
    | cons q ys =>
      obtain ⟨l,a⟩ := p
      obtain ⟨m,b⟩ := q
      rw [List.zip_cons_cons] at labels arms
      have he : l = m := labels _ List.mem_cons_self
      subst m
      have hl : (named cs).value l = numeric.value l :=
        (literal_read cs (safe _ List.mem_cons_self)).2
      have step := ih (fun z hz => safe z (List.mem_cons_of_mem _ hz)) (Nat.succ.inj size)
        (fun z hz => labels z (List.mem_cons_of_mem _ hz))
        (fun z hz => arms z (List.mem_cons_of_mem _ hz))
      rw [tagCases]
      unfold Interpretation.select at step ⊢
      simp only [List.find?_cons,hl]
      cases decide (v = numeric.value l)
      · exact step
      · exact arms _ List.mem_cons_self

set_option maxHeartbeats 700000 in
theorem Region.similar (h : Region γ a b) :
    Similar (named γ.constants) numeric (.stmts (tagBody γ.constants a)) (.stmts b) := by
  induction h using Region.rec
      (motive_1 := fun δ s t _ => Similar (named δ.constants) numeric
        (.stmt (tagStmt δ.constants s)) (.stmt t))
      (motive_2 := fun δ x y _ => Similar (named δ.constants) numeric
        (.stmts (tagBody δ.constants x)) (.stmts y)) with
  | block _ ih => rw [tagStmt];exact .block ih
  | «function» _ _ _ _ ih => rw [tagStmt];exact .function ih
  | zero _ _ => rw [tagStmt];exact .zero
  | init _ _ hr =>
    rw [tagStmt,Option.map_some]
    exact .init hr.similar
  | assign _ hr => rw [tagStmt];exact .assign hr.similar
  | cond hr _ ih => rw [tagStmt];exact .cond hr.similar ih
  | «switch» hr hs hn hl _ _ _ ih it =>
    rw [tagStmt]
    exact .switch hr.similar (select_arms hs.2.2 hn hl ih it)
  | loop _ _ hr _ _ ih ip ib =>
    rw [tagStmt]
    have hc := hr.similar
    simp only [Ctx.loop,Ctx.afterAll_constants] at ip ib hc
    exact .loopStart ih (.loop hc ip ib)
  | effect hr => rw [tagStmt];exact .effect hr.similar
  | exit _ => rw [tagStmt];exact .exit
  | «next» _ => rw [tagStmt];exact .next
  | «leave» _ => rw [tagStmt];exact .leave
  | nil => rw [tagBody];exact .empty
  | cons _ _ ih it =>
    rw [tagBody]
    rw [Ctx.after_constants] at it
    exact .cons ih it
  | _ => exact fun ih => ih

#assert_axioms Read.similar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Region.similar [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Scope

