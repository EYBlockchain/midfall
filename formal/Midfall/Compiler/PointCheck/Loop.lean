import Midfall.Compiler.PointCheck.Execution

/-!
Execute the prefix loop by induction on the number of G1 slots. The
cursor increments as an EVM word. Source bounds prove it cannot wrap.
Normal and exceptional exits both discard the loop-local binding.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.PointCheck

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.Yul (PairingProduct bytesAppend g1Of? g1PointMsmValid g1MsmPairs? g1MsmValidInput
  g1MsmOutput g1MsmRelation)
open Midfall.LoweringV2 (callsOf)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)

variable {product : PairingProduct} {gas : ExternalGas}
  {funs : FunEnv (Dialect (callsOf product) gas)}
  {V : VEnv (Dialect (callsOf product) gas)}
  {s t : EvmState} {dst p : Nat} {cd : Bytes}

theorem lt_eval {src : Expr} {x y : Nat}
    (h : EvalExpr (Dialect (callsOf product) gas) funs V s src (.vals [word x] s))
    (hx : x < 2^256) (hy : y < 2^256) :
    EvalExpr (Dialect (callsOf product) gas) funs V s (.builtin .lt [src,num y])
      (.vals [b2w (decide (x < y))] s) := by
  refine Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ y)) h) ?_
  have ult : (word x).ult (word y) = decide (x < y) := by
    rw [BitVec.ult_eq_decide, word_nat hx, word_nat hy]
  rw [←ult]
  rfl

abbrev atCursor (V : VEnv (Dialect (callsOf product) gas)) (x : Nat) :
    VEnv (Dialect (callsOf product) gas) := (cursor,word x) :: V

variable (funs V)

theorem cursor_eval (s : EvmState) (x : Nat) :
    EvalExpr (Dialect (callsOf product) gas) funs (atCursor V x) s (.var cursor)
      (.vals [word x] s) := Step.var rfl

theorem run_init (s : EvmState) (x : Nat) :
    ExecStmts (Dialect (callsOf product) gas) funs V s (init x) (atCursor V x) s .normal :=
  Step.seqCons (Step.letVal (vars := [cursor]) (number_eval funs V s x) rfl) Step.seqNil

theorem run_post (s : EvmState) (x : Nat) :
    ExecStmt (Dialect (callsOf product) gas) funs (atCursor V x) s (.block post)
      (atCursor V (x+128)) s .normal := by
  let f := YulSemantics.hoist (Dialect (callsOf product) gas) post :: funs
  have inc : EvalExpr (Dialect (callsOf product) gas) f (atCursor V x) s
      (.builtin .add [.var cursor,num 128]) (.vals [word (x+128)] s) := by
    rw [show word (x+128) = word x + word 128 from BitVec.ofNat_add _ _]
    exact Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ _))
      (cursor_eval f V s x)) rfl
  refine Sequence.scope (W := atCursor V (x+128)) ?_ (by simp [YulSemantics.restore,atCursor])
  exact Step.seqCons (Step.assignVal (vars := [cursor]) inc rfl) Step.seqNil

theorem iterations {last x n : Nat} (hd : dst+160 ≤ 2^256)
    (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256)
    (hl : last ≤ cd.size) (hx : x+n*128 = last) :
    Checked dst s (All cd (consecutive n x)) (fun t o =>
      ∃ i, ExecLoop (Dialect (callsOf product) gas) funs (atCursor V x) s
        (cond last) post (point dst (.var cursor)) (atCursor V i) t o) := by
  induction n generalizing s x with
  | zero =>
    have testEval := lt_eval (cursor_eval funs V s x) (by omega) (y := last) (by omega)
    rw [decide_eq_false (by omega : ¬ x < last)] at testEval
    exact .pass (by simp [All,consecutive]) ⟨x,Step.loopDone testEval rfl⟩ (Frame.refl _ _)
  | succ n ih =>
    rw [consecutive, all_cons]
    have testEval := lt_eval (cursor_eval funs V s x) (by omega) (y := last) (by omega)
    rw [decide_eq_true (by omega : x < last)] at testEval
    have nonzero : b2w true ≠ (Dialect (callsOf product) gas).zero := by
      change (1 : U256) ≠ 0
      decide
    let f := YulSemantics.hoist (Dialect (callsOf product) gas)
      (point dst (.var cursor)) :: funs
    have checkOne := run_point (cursor_eval f V s x) hd hc (by omega) hn
    cases Checks.scope checkOne with
    | fail bad run frame =>
      exact .fail (fun z => bad z.1) ⟨x,Step.loopBodyHalt testEval nonzero run⟩ frame
    | @pass u good run frame =>
      have rest := ih (s := u) (x := x+128) (by rw [frame.env,hc]) (by omega)
      cases rest with
      | pass hg run' frame' =>
        obtain ⟨i,hi⟩ := run'
        exact .pass ⟨good,hg⟩ ⟨i,Step.loopStep testEval nonzero run (Or.inl rfl)
          (run_post funs V u x) hi⟩ (frame.trans frame')
      | fail hb run' frame' =>
        obtain ⟨i,hi⟩ := run'
        exact .fail (fun z => hb z.2) ⟨i,Step.loopStep testEval nonzero run (Or.inl rfl)
          (run_post funs V u x) hi⟩ (frame.trans frame')

theorem run_loop {first last n : Nat} (hd : dst+160 ≤ 2^256)
    (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256)
    (hl : last ≤ cd.size) (hx : first+n*128 = last) :
    Checks funs V s dst [loop dst first last] (All cd (consecutive n first)) := by
  let f := YulSemantics.hoist (Dialect (callsOf product) gas) (init first) :: funs
  have finish {i : Nat} {t : EvmState} {o : YulSemantics.Outcome}
      (run : ExecLoop (Dialect (callsOf product) gas) f (atCursor V first) s
        (cond last) post (point dst (.var cursor)) (atCursor V i) t o) :
      ExecStmts (Dialect (callsOf product) gas) funs V s [loop dst first last] V t o := by
    have it := Step.forLoop (funs := funs) (run_init f V s first) run
    rw [show YulSemantics.restore V (atCursor V i) = V by
      simp [YulSemantics.restore,atCursor]] at it
    exact Sequence.cons it
  cases iterations f V hd hc hn hl hx with
  | pass good run h =>
    obtain ⟨_,hi⟩ := run
    exact .pass good (finish hi) h
  | fail bad run h =>
    obtain ⟨_,hi⟩ := run
    exact .fail bad (finish hi) h

#assert_axioms run_post [propext, Quot.sound] native []
#assert_axioms run_loop [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck
