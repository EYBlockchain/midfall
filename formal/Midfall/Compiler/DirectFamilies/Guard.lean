import Midfall.Compiler.DirectFamilies.Bindings
import Midfall.Compiler.VmExecution.Memory
import Midfall.Compiler.Shell
import Midfall.Compiler.Sequences

/-! Read-only zero-denominator checks inserted immediately before either
quotient evaluator. Every operand is a literal or an absolute load. Each
check can only grow the active-memory watermark or halt with empty
revert data. No temporary memory or local binder is introduced. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv VEnv ExecStmt ExecStmts Stmt)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV3.LagrangeRows

def asTree : Term → Tree
  | .lit a => .lit (frWord a)
  | .load (_, p) => .load p
  | .add x y => .plus (asTree x) (asTree y)
  | .mul x y => .times (asTree x) (asTree y)
  | .neg x => .neg (asTree x)

/-- Check address domain, word bounds and membership for each read.
    A token or a cell outside this plan is rejected at compilation. -/
def covered (B : Bindings) : Term → Bool
  | .lit _ => true
  | .load (d, p) => decide (d = 0 ∧ p < 2^256 ∧ p ∈ B.addresses)
  | .add x y | .mul x y => covered B x && covered B y
  | .neg x => covered B x

def guardValid (B : Bindings) (O : Output) : Bool := O.guards.all (covered B)

def guardText (O : Output) : List String :=
  ["{"] ++ (O.guards.map fun x =>
    "if iszero(" ++ (asTree x).text ++ ") { revert(0, 0) }") ++ ["}"]

def reject : Source.Body := [.exprStmt (.builtin .revert [num 0, num 0])]

def test (x : Term) : Stmt YulSemantics.EVM.Op := .cond (.builtin .iszero [(asTree x).emit]) reject

def guardBody (O : Output) : Source.Body := [.block (O.guards.map test)]

def Reads (B : Bindings) (m : Memory) (s : EvmState) : Prop :=
  ∀ p ∈ B.addresses, heap s p = frWord (m 0 p)

variable {B : Bindings} {m : Memory} {s : EvmState} {O : Output}

theorem Reads.ready (h : Reads B m s) : Vm.Execution.Ready m s B.fields [] := by
  refine ⟨?_, by simp⟩
  intro p x hx
  obtain ⟨q, hq, he⟩ := List.mem_map.mp hx
  cases he
  exact h p hq

theorem tree_correct (h : Reads B m s) (x : Term) (ok : covered B x = true) :
    (asTree x).eval (heap s) = frWord (x.eval m) := by
  induction x with
  | lit => rfl
  | load k =>
    obtain ⟨d, p⟩ := k
    obtain ⟨rfl, hp, hm⟩ := of_decide_eq_true (show decide (d = 0 ∧ p < 2^256 ∧ p ∈ B.addresses) = _ from ok)
    rw [asTree, Tree.eval, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]
    exact h p hm
  | add a b ha hb =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp ok
    rw [asTree, Tree.eval, ha h₁, hb h₂]
    exact (frWord_add (p := r) (by decide) _ _).symm
  | mul a b ha hb =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp ok
    rw [asTree, Tree.eval, ha h₁, hb h₂]
    exact (frWord_mul (p := r) (by decide) _ _).symm
  | neg a ha => rw [asTree, Tree.eval, ha ok, Term.eval, neg_word]

theorem tree_after (t : Tree) (s : EvmState) :
    t.after s = {s with activeWords := (t.after s).activeWords} := by
  induction t generalizing s with
  | lit => rfl
  | load => rfl
  | neg x ih => exact ih s
  | plus x y ix iy | times x y ix iy =>
    exact (ix (y.after s)).trans
      (congrArg (fun u : EvmState => {u with activeWords := (x.after (y.after s)).activeWords}) (iy s))

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Dialect c g)) (V : VEnv (Dialect c g))

theorem zero_test (h : Reads B m s) (x : Term) (ok : covered B x = true) :
    EvalExpr (Dialect c g) funs V s (.builtin .iszero [(asTree x).emit])
      (.vals [b2w (x.eval m = 0)] ((asTree x).after s)) := by
  have hx := Tree.run funs V (asTree x) s
  rw [tree_correct h x ok] at hx
  refine Step.builtinOk (Step.argsCons Step.argsNil hx) ?_
  have hz : frWord (x.eval m) = 0 ↔ x.eval m = 0 := by
    rw [← show frWord (0 : FrR) = 0 by rfl]
    exact (frWord_inj (p := r) (by decide)).eq_iff
  simp only [← hz]
  rfl

def reverted (s : EvmState) : EvmState :=
  { touchMemory s 0 0 with halted := some (.revert, []) }

theorem reject_run (s : EvmState) :
    ExecStmt (Dialect c g) funs V s (.block reject) V (reverted s) .halt := by
  refine Sequence.scope (W := V) ?_ (by simp [YulSemantics.restore])
  exact Step.seqStop (Step.exprStmtHalt (Step.builtinHalt
    (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ 0))
      (number_eval _ _ _ 0)) rfl)) (by decide)

private theorem tests_pass (h : Reads B m s) (xs : List Term)
    (ok : xs.all (covered B) = true) (hn : nonzero m xs) :
    ∃ t, ExecStmts (Dialect c g) funs V s (xs.map test) V t .normal ∧
      t = {s with activeWords := t.activeWords} := by
  induction xs generalizing s with
  | nil => exact ⟨s, Step.seqNil, rfl⟩
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := (nonzero_cons _ _ _).mp hn
    obtain ⟨ho, hs⟩ := Bool.and_eq_true_iff.mp ok
    have he := zero_test funs V h x ho
    simp only [b2w, hx] at he
    obtain ⟨t, run, same⟩ := ih (s := (asTree x).after s) (by
      simpa only [Reads, Tree.after_heap] using h) hs ht
    exact ⟨t, Step.seqCons (Step.ifFalse he rfl) run, same.trans
      (congrArg (fun u : EvmState => {u with activeWords := t.activeWords}) (tree_after _ _))⟩

private theorem tests_fail (h : Reads B m s) (xs : List Term)
    (ok : xs.all (covered B) = true) (hn : ¬ nonzero m xs) :
    ∃ t, ExecStmts (Dialect c g) funs V s (xs.map test) V t .halt ∧
      t = {s with activeWords := t.activeWords, halted := some (.revert, [])} := by
  induction xs generalizing s with
  | nil => exact (hn (nonzero_nil _)).elim
  | cons x xs ih =>
    obtain ⟨ho, hs⟩ := Bool.and_eq_true_iff.mp ok
    have he := zero_test funs V h x ho
    by_cases hx : x.eval m = 0
    · simp only [b2w, hx] at he
      let t := reverted ((asTree x).after s)
      refine ⟨t, Step.seqStop (Step.ifTrue he (by change (1 : U256) ≠ 0; decide) (reject_run _ _ _)) (by decide), ?_⟩
      exact congrArg (fun u : EvmState =>
        {u with activeWords := t.activeWords, halted := some (.revert, [])}) (tree_after _ _)
    · simp only [b2w, hx] at he
      obtain ⟨t, run, same⟩ := ih (s := (asTree x).after s) (by
        simpa only [Reads, Tree.after_heap] using h) hs
        (fun h' => hn ((nonzero_cons _ _ _).mpr ⟨hx, h'⟩))
      exact ⟨t, Step.seqCons (Step.ifFalse he rfl) run, same.trans
        (congrArg (fun u : EvmState =>
          {u with activeWords := t.activeWords, halted := some (.revert, [])}) (tree_after _ _))⟩

theorem guard_pass (h : Reads B m s) (ok : guardValid B O = true) (hn : O.good m) :
    ∃ t, ExecStmts (Dialect c g) funs V s (guardBody O) V t .normal ∧
      t = {s with activeWords := t.activeWords} := by
  obtain ⟨t, run, same⟩ := tests_pass
    (YulSemantics.hoist _ (O.guards.map test) :: funs) V h _ ok hn
  exact ⟨t, Sequence.cons (Sequence.scope run (by simp [YulSemantics.restore])), same⟩

theorem guard_fail (h : Reads B m s) (ok : guardValid B O = true) (hn : ¬ O.good m) :
    ∃ t, ExecStmts (Dialect c g) funs V s (guardBody O) V t .halt ∧
      t = {s with activeWords := t.activeWords, halted := some (.revert, [])} := by
  obtain ⟨t, run, same⟩ := tests_fail
    (YulSemantics.hoist _ (O.guards.map test) :: funs) V h _ ok hn
  exact ⟨t, Sequence.cons (Sequence.scope run (by simp [YulSemantics.restore])), same⟩

#assert_axioms tree_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms guard_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms guard_fail [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

