import Midfall.Compiler.Evaluator.Pointers

/-!
The two generated selector loops are instances of one indexed copy
rule. It covers all lengths, including the omitted zero-count loop.
Each iteration consumes a 32-byte word and preserves every surrounding
byte. Neither the loop counter nor a block-local binding escapes.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl FScope VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun selectSwitch bindZeros restore)
open YulSemantics.EVM
open Permissions (Permit Oracle machine)

open Midfall.CheckedGenerator.Source (Table Body)

open Midfall.Generator (QuotientExternal)
open Midfall.Generator.Certified (CertOut)
open Midfall.CheckedGenerator.Direct (num word)

variable {d : Ports} {a : Window} {s t u : EvmState}
  {floor p q n i : Nat} {w v : U256}
  {impl : Oracle} {f : FunEnv (machine impl)} {V W : VEnv (machine impl)}


variable {x y : Expr Op}

theorem test_eval (support : Supports floor impl) (f : FunEnv (machine impl))
    (V : VEnv (machine impl)) (s : EvmState) (i n : Nat) :
    EvalExpr (machine impl) f (counter V i) s (test n)
      (.vals [b2w ((word i).ult (word n))] s) :=
  .builtinOk (.argsCons (.argsCons .argsNil .lit) (.var rfl)) (support ⟨True.intro,rfl⟩)

theorem next_eval (support : Supports floor impl) (f : FunEnv (machine impl))
    (V : VEnv (machine impl)) (s : EvmState) (i : Nat) :
    ExecStmt (machine impl) f (counter V i) s (.block next) (counter V (i+1)) s .normal := by
  have e : Plain (counter V i) (.builtin .add [.var "q_i",num 1]) (i+1) :=
    Plain.add support (.var rfl) (.num _ _)
  refine Sequence.scope (W := counter V (i+1)) ?_ (by simp [restore,counter])
  exact .seqCons (.assignVal (e _ _) rfl) .seqNil

theorem copies {m : Nat} (support : Supports floor impl) (f : FunEnv (machine impl))
    (hx : Pointer V x p) (hy : Pointer V y q) (fit : Between floor p q n)
    (h : Copy p q i s t) (hi : i+m = n) :
    ∃ u, ExecLoop (machine impl) f (counter V i) t (test n) next [copyOne x y]
      (counter V n) u .normal ∧ Copy p q n s u := by
  induction m generalizing t i with
  | zero =>
    simp only [Nat.add_zero] at hi
    subst i
    have ev := test_eval support f V t n n
    have e : b2w ((word n).ult (word n)) = 0 := by simp [BitVec.ult,b2w]
    rw [e] at ev
    exact ⟨_,.loopDone ev rfl,h⟩
  | succ m ih =>
    have hi' : i < n := by omega
    have ht := test_eval support f V t i n
    have bounds := fit
    unfold Between at bounds
    have hn : b2w ((word i).ult (word n)) ≠ 0 := by
      simp [BitVec.ult,b2w,word_nat (n := i) (by omega),word_nat (n := n) (by omega),hi']
    let v := moved t (p+32*i) (q+32*i)
    have run : ExecStmt (machine impl) f (counter V i) t (.block [copyOne x y])
        (counter V i) v .normal := by
      refine Sequence.scope (W := counter V i) ?_ (by simp [restore])
      exact Sequence.cons (one support (hx i) (hy i) (by omega) (by omega) _ _)
    obtain ⟨u,rest,hc⟩ := ih (h.step fit hi') (by omega)
    exact ⟨u,.loopStep ht hn run (.inl rfl) (next_eval support f V v i) rest,hc⟩

theorem copy_words (support : Supports floor impl) (f : FunEnv (machine impl))
    (hx : Pointer V x p) (hy : Pointer V y q) (fit : Between floor p q n) (s : EvmState) :
    ∃ t, ExecStmts (machine impl) f V s (copyWords n x y) V t .normal ∧ Copy p q n s t := by
  unfold copyWords
  split
  · rename_i hz
    subst n
    exact ⟨_,.seqNil,.empty _ _ _⟩
  · let inner := hoist (machine impl) init :: f
    have start : ExecStmts (machine impl) inner V s init (counter V 0) s .normal :=
      .seqCons (.letVal .lit rfl) .seqNil
    obtain ⟨t,run,h⟩ := copies support inner hx hy fit (.empty _ _ s) (Nat.zero_add n)
    have loop := Step.forLoop start run
    have hr : restore V (counter V n) = V := by simp [restore,counter]
    rw [hr] at loop
    exact ⟨_,Sequence.cons loop,h⟩

theorem Ports.Fits.compact (h : d.Fits) : Between d.output (d.output+64) d.selectors d.count :=
  by unfold Ports.Fits at h; unfold Between; omega

theorem Ports.Fits.expand (h : d.Fits) (hf : floor ≤ d.output) :
    Between floor d.selectors (d.output+64) d.count :=
  by unfold Ports.Fits at h; unfold Between; omega

#assert_axioms test_eval [propext, Quot.sound] native []
#assert_axioms next_eval [propext, Quot.sound] native []
#assert_axioms copies [propext, Classical.choice, Quot.sound] native []
#assert_axioms copy_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ports.Fits.compact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ports.Fits.expand [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

