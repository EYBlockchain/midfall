import Midfall.Compiler.Constructor.Memory

/-!
Inductive execution of both clearing loops, including the MSM region
whose length depends on the generator input. The live scratch variable
and the loop-local byte offset have distinct names.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Constructor

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop Outcome)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord
  bytesOfWords bytesNatBE katG1GenWords katG1DoubleWords katG1NegWords katG2GenWords
  katOffSubgroupWords)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Source (Body Verifier)
open Midfall.CheckedGenerator.Opening (Frame Outside bytesAt_add bytesAt_take bytesAt_size)

variable {c : ExternalCalls} {g : ExternalGas} {l : Layout}
  {f : FunEnv (Dialect c g)} {V : VEnv (Dialect c g)}
  {s t u : EvmState} {p q n : Nat}


theorem lt_eval {src : Expr} {x y : Nat}
    (h : EvalExpr (Dialect c g) f V s src (.vals [word x] s))
    (hx : x < 2^256) (hy : y < 2^256) :
    EvalExpr (Dialect c g) f V s (.builtin .lt [src,num y])
      (.vals [b2w (decide (x < y))] s) := by
  refine Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ y)) h) ?_
  rw [← show (word x).ult (word y) = decide (x < y) by
    rw [BitVec.ult_eq_decide, word_nat hx, word_nat hy]]
  rfl

namespace Clear

abbrev atOffset (V : VEnv (Dialect c g)) (x : Nat) :
    VEnv (Dialect c g) := ("off",word x) :: V

def start : Body := [.letDecl ["off"] (some (num 0))]

def post : Body := [.assign ["off"] (.builtin .add [.var "off",num 32])]

def test (y : Nat) : Expr := .builtin .lt [.var "off",num y]

def body (name : String) : Body :=
  [.exprStmt (.builtin .mstore [.builtin .add [.var name,.var "off"],num 0])]

variable (f V)

theorem offset_eval (s : EvmState) (x : Nat) :
    EvalExpr (Dialect c g) f (atOffset V x) s (.var "off") (.vals [word x] s) :=
  Step.var rfl

theorem run_start (s : EvmState) :
    ExecStmts (Dialect c g) f V s start (atOffset V 0) s .normal :=
  Sequence.cons (Step.letVal (vars := ["off"]) (number_eval f V s 0) rfl)

theorem run_post (s : EvmState) (x : Nat) :
    ExecStmt (Dialect c g) f (atOffset V x) s (.block post) (atOffset V (x+32)) s .normal := by
  let F := YulSemantics.hoist (Dialect c g) post :: f
  refine Sequence.scope (W := atOffset V (x+32)) ?_ (by simp [YulSemantics.restore,atOffset])
  exact Sequence.cons (Step.assignVal (vars := ["off"])
    (add_eval (offset_eval F V s x) (number_eval F _ _ 32)) rfl)

variable {name : String}

theorem run_body (s : EvmState) (x : Nat) (hne : name ≠ "off")
    (hb : VEnv.get V name = some (word p)) (hp : p+x < 2^256) :
    ExecStmt (Dialect c g) f (atOffset V x) s (.block (body name)) (atOffset V x)
      (store s (p+x) 0) .normal := by
  let F := YulSemantics.hoist (Dialect c g) (body name) :: f
  have hv : VEnv.get (atOffset V x) name = some (word p) := by
    simpa [atOffset,VEnv.get,Ne.symm hne] using hb
  refine Sequence.scope (W := atOffset V x) ?_ (by simp [YulSemantics.restore])
  exact Sequence.cons (run_store (add_eval (Step.var hv) (offset_eval F V s x))
    (number_eval _ _ _ 0) hp)

theorem iterations (s : EvmState) {x y : Nat} (hne : name ≠ "off")
    (hb : VEnv.get V name = some (word p))
    (hy : y < 2^256) (hp : p+y ≤ 2^256) (hx : x+32*n = y) :
    ∃ t, ExecLoop (Dialect c g) f (atOffset V x) s (test y) post (body name)
      (atOffset V y) t .normal ∧ Wrote s t (p+x) (List.replicate n 0) := by
  induction n generalizing x s with
  | zero =>
    have he : x = y := by omega
    subst x
    have ht := lt_eval (offset_eval f V s y) hy hy
    rw [decide_eq_false (Nat.lt_irrefl y)] at ht
    exact ⟨s,Step.loopDone ht rfl,Wrote.empty _ _⟩
  | succ n ih =>
    have ht := lt_eval (offset_eval f V s x) (by omega) hy
    rw [decide_eq_true (by omega : x < y)] at ht
    have hs := run_body f V s x hne hb (by omega)
    obtain ⟨t,hr,hw⟩ := ih (store s (p+x) 0) (x := x+32) (by omega)
    refine ⟨t, Step.loopStep ht (by change (1:U256) ≠ 0; decide)
      hs (Or.inl rfl) (run_post f V _ x) hr,?_⟩
    rw [List.replicate_succ]
    refine Wrote.append (store_wrote s (p+x) (n := 0) (by decide)) ?_
    simpa [Nat.add_assoc] using hw

end Clear

open Clear in
theorem run_clear {name : String} (hne : name ≠ "off")
    (hb : VEnv.get V name = some (word p)) (hp : 0 < p)
    (fit : p+32*n ≤ 2^256) :
    Writes c g f V s [clear name n] p (List.replicate n 0) := by
  let F := YulSemantics.hoist (Dialect c g) start :: f
  obtain ⟨t,hr,hw⟩ := iterations F V s (n := n) hne hb (by omega) fit (Nat.zero_add _)
  have he := Step.forLoop (funs := f) (run_start F V s) hr
  rw [show YulSemantics.restore V (atOffset V (32*n)) = V by
    simp [YulSemantics.restore,atOffset]] at he
  exact ⟨t,Sequence.cons he,hw⟩

#assert_axioms run_clear [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
