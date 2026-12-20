import Midfall.LoweringV3.QuotientRows
import Midfall.LoweringV3.LagrangeRows

/-! Construct an execution of the split loop in the same dialect
as the universal theorem, and interpret both output words. -/
set_option autoImplicit false
set_option maxRecDepth 4000

namespace Midfall.CheckedGenerator.Splitting

open YulSemantics YulSemantics.EVM Midfall.Yul
open Midfall.LoweringV3.QuotientRows Midfall.LoweringV3.QuotientRows.Split
open Midfall.Halo2

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Bridge.Dialect c g)) (s : EvmState) (V : VEnv (Bridge.Dialect c g))

theorem mul {a b d : Expr EVM.Op} {x y rw : U256}
    (ha : EvalExpr (Bridge.Dialect c g) funs V s a (.vals [x] s))
    (hb : EvalExpr (Bridge.Dialect c g) funs V s b (.vals [y] s))
    (hd : EvalExpr (Bridge.Dialect c g) funs V s d (.vals [rw] s)) :
    EvalExpr (Bridge.Dialect c g) funs V s (.builtin .mulmod [a,b,d])
      (.vals [wMulmodAt x y rw] s) :=
  Step.builtinOk (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil hd) hb) ha) rfl

theorem update {e : Expr EVM.Op} {x : U256} {key : String} {W : VEnv (Bridge.Dialect c g)}
    (he : EvalExpr (Bridge.Dialect c g) funs V s e (.vals [x] s)) (hw : V.set key x = W) :
    ExecStmt (Bridge.Dialect c g) funs V s (.assign [key] e) W s .normal := by
  subst W
  exact Step.assignVal (vars := [key]) he rfl

theorem block {W : VEnv (Bridge.Dialect c g)} {b : Block EVM.Op}
    (h : ExecStmts (Bridge.Dialect c g) (hoist _ b :: funs) V s b W s .normal)
    (hr : restore V W = W) :
    ExecStmt (Bridge.Dialect c g) funs V s (.block b) W s .normal := by
  have := Step.block h
  rwa [hr] at this

theorem iteration (j : Nat) {x rw : U256}
    (ha : V.get "x_pow_2i_minus1" = some 1)
    (hb : V.get "x_pow_2i" = some x)
    (hx : V.get "x" = some x) (hr : V.get "r" = some rw) :
    ExecStmt (Bridge.Dialect c g) funs (current V rw x j) s (.block body)
      (frame V j (wSplit rw x (j+1)).1 (wSplit rw x (j+1)).2) s .normal := by
  let a := (wSplit rw x j).1
  let b := (wSplit rw x j).2
  let a' := wMulmodAt (wMulmodAt a a rw) x rw
  let b' := wMulmodAt b b rw
  have ag := getFirst V j a b ha
  have xg := (getOther V j a b "x" (by decide) (by decide) (by decide)).trans hx
  have rg := (getOther V j a b "r" (by decide) (by decide) (by decide)).trans hr
  have bg := getSecond V j a' b hb
  have rg' := (getOther V j a' b "r" (by decide) (by decide) (by decide)).trans hr
  refine block funs s _ ?_ (restoreFrame ..)
  refine Step.seqCons (V1 := frame V j a' b) (st1 := s) ?_ (Step.seqCons ?_ Step.seqNil)
  · exact update _ _ _ (mul _ _ _ (mul _ _ _ (Step.var ag) (Step.var ag) (Step.var rg))
      (Step.var xg) (Step.var rg)) (setFirst V j a b a')
  · exact update _ _ _ (mul _ _ _ (Step.var bg) (Step.var bg) (Step.var rg'))
      (setSecond V j a' b b')

theorem advance (j : Nat) (a b : U256) :
    ExecStmt (Bridge.Dialect c g) funs (frame V j a b) s (.block post)
      (frame V (j+1) a b) s .normal := by
  refine block funs s _ (Step.seqCons ?_ Step.seqNil) (restoreFrame ..)
  refine update _ _ _ ?_ (setIdx V j a b)
  exact Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil Step.lit)
    (Step.var (getIdx ..))) rfl

theorem guardEval {k : Nat} (j : Nat) (a b : U256) (hk : k < 2^256) (hj : j ≤ k)
    (hget : V.get "k" = some (BitVec.ofNat 256 k)) :
    EvalExpr (Bridge.Dialect c g) funs (frame V j a b) s Split.cond
      (.vals [b2w (decide (j < k))] s) := by
  have kg := (getOther V j a b "k" (by decide) (by decide) (by decide)).trans hget
  rw [← LoopRule.ult_ofNat (by omega : j < 2^256) hk]
  exact Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (Step.var kg))
    (Step.var (getIdx ..))) rfl

theorem walk {x rw : U256} {k : Nat} (hk : k < 2^256)
    (hkg : V.get "k" = some (BitVec.ofNat 256 k))
    (ha : V.get "x_pow_2i_minus1" = some 1) (hb : V.get "x_pow_2i" = some x)
    (hx : V.get "x" = some x) (hr : V.get "r" = some rw)
    (j n : Nat) (h : j + n = k) :
    ExecLoop (Bridge.Dialect c g) funs (current V rw x j) s Split.cond post body
      (current V rw x k) s .normal := by
  induction n generalizing j with
  | zero =>
    have eq : j = k := by omega
    subst j
    refine Step.loopDone (guardEval funs s V k _ _ hk le_rfl hkg) ?_
    rw [decide_eq_false (Nat.lt_irrefl k)]
    rfl
  | succ n ih =>
    have hj : j < k := by omega
    refine Step.loopStep (guardEval funs s V j _ _ hk hj.le hkg) ?_
      (iteration funs s V j ha hb hx hr) (Or.inl rfl)
      (advance funs s V j _ _) (ih (j+1) (by omega))
    rw [decide_eq_true hj]
    exact (by decide : (1 : U256) ≠ 0)

theorem start {x rw : U256} {k : Nat} (hk : k < 2^256)
    (hkg : V.get "k" = some (BitVec.ofNat 256 k))
    (ha : V.get "x_pow_2i_minus1" = some 1) (hb : V.get "x_pow_2i" = some x)
    (hx : V.get "x" = some x) (hr : V.get "r" = some rw) :
    ExecStmts (Bridge.Dialect c g) funs V s [loop]
      (assign V (wSplit rw x k).1 (wSplit rw x k).2) s .normal := by
  have w := walk (hoist _ Split.init :: funs) s V hk hkg ha hb hx hr 0 k (by omega)
  have eq : current V rw x 0 = ("idx", (0 : U256)) :: V := by
    change ("idx", (0 : U256)) :: (V.set "x_pow_2i_minus1" 1).set "x_pow_2i" x =
      ("idx", (0 : U256)) :: V
    rw [venv_set_eq_self ha, venv_set_eq_self hb]
  rw [eq] at w
  have seed : ExecStmts (Bridge.Dialect c g) (hoist _ Split.init :: funs) V s Split.init
      (("idx", (0 : U256)) :: V) s .normal :=
    Step.seqCons (Step.letVal (vars := ["idx"]) Step.lit rfl) Step.seqNil
  have h := Step.forLoop seed w
  rw [current, Split.exit] at h
  exact Step.seqCons h Step.seqNil

open Midfall.LoweringV3.LagrangeRows (frWord_mul frWord_one)
open Midfall.Lowering Midfall.LoweringV2

theorem powers {p : Nat} [Fact (Nat.Prime p)] (hp : p < 2^256) (x : Fr p) (k : Nat) :
    wSplit (BitVec.ofNat 256 p) (frWord x) k =
      (frWord (x ^ (2^k - 1)), frWord (x ^ (2^k))) := by
  induction k with
  | zero => simp [wSplit, frWord_one]
  | succ k ih =>
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    have e : (2 : Nat) ^ (k+1) - 1 = ((2^k - 1) + (2^k - 1)) + 1 := by
      rw [pow_succ]
      omega
    have e' : (2 : Nat)^(k+1) = 2^k + 2^k := by rw [pow_succ]; omega
    rw [wSplit, ih, e, e', pow_add, pow_add, pow_add, pow_one]
    simp only [frWord_mul hp]

theorem segment (consts : Inline.Consts) (hc : consts.lookup "r" = none) (k : Nat) :
    seg (qlinInner consts k) 4 1 = [loop] := by
  rw [qlin_loop_form]
  simp only [Blocks.VkLoading.vkSite, hc]
  rfl

theorem segment_run {p : Nat} [Fact (Nat.Prime p)] (hp : p < 2^256)
    (consts : Inline.Consts) (hc : consts.lookup "r" = none)
    {k : Nat} (hk : k < 2^256) (x : Fr p)
    (hkg : V.get "k" = some (BitVec.ofNat 256 k))
    (ha : V.get "x_pow_2i_minus1" = some 1)
    (hb : V.get "x_pow_2i" = some (frWord x))
    (hx : V.get "x" = some (frWord x))
    (hr : V.get "r" = some (BitVec.ofNat 256 p)) :
    ExecStmts (Bridge.Dialect c g) funs V s (seg (qlinInner consts k) 4 1)
      (assign V (frWord (x^(2^k - 1))) (frWord (x^(2^k)))) s .normal := by
  rw [segment consts hc]
  have h := start funs s V hk hkg ha hb hx hr
  rw [powers hp] at h
  exact h

#assert_axioms start [propext, Classical.choice, Quot.sound] native []
#assert_axioms powers [propext, Classical.choice, Quot.sound] native []
#assert_axioms segment_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Splitting
