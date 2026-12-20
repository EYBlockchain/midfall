import Midfall.LoweringV3.PcsRows

/-! Both quotient modes use this two-register loop. Give the two
live bindings their exact word values at every iteration. No assumption
on the incoming tail, external calls or gas is required. -/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

namespace Midfall.LoweringV3.QuotientRows

open YulSemantics YulSemantics.EVM Midfall.Yul
open Midfall.Yul.Wp Midfall.Yul.WpBridge Midfall.Yul.WpTac Midfall.Yul.LoopRule
open Midfall.LoweringV3.PcsRows

def wMulmodAt (a b n : U256) : U256 :=
  if n = 0 then 0 else BitVec.ofNat 256 ((a.toNat * b.toNat) % n.toNat)

def wSplit (r x : U256) : Nat → U256 × U256
  | 0 => (1, x)
  | i + 1 => (wMulmodAt (wMulmodAt (wSplit r x i).1 (wSplit r x i).1 r) x r,
              wMulmodAt (wSplit r x i).2 (wSplit r x i).2 r)

namespace Split

def cond : Expr EVM.Op := .builtin .lt [.var "idx", .var "k"]
def post : Block EVM.Op :=
  [.assign ["idx"] (.builtin .add [.var "idx", .lit (.number 1)])]
def body : Block EVM.Op :=
  [.assign ["x_pow_2i_minus1"] (.builtin .mulmod [
    .builtin .mulmod [.var "x_pow_2i_minus1", .var "x_pow_2i_minus1", .var "r"],
    .var "x", .var "r"]),
   .assign ["x_pow_2i"] (.builtin .mulmod [.var "x_pow_2i", .var "x_pow_2i", .var "r"])]
def init : Block EVM.Op := [.letDecl ["idx"] (some (.lit (.number 0)))]
def loop : Stmt EVM.Op := .forLoop init cond post body

variable {c : ExternalCalls} {g : ExternalGas}

def assign (V : VEnv (Bridge.Dialect c g)) (a b : U256) : VEnv (Bridge.Dialect c g) :=
  (V.set "x_pow_2i_minus1" a).set "x_pow_2i" b

def frame (V : VEnv (Bridge.Dialect c g)) (j : Nat) (a b : U256) : VEnv (Bridge.Dialect c g) :=
  ("idx", BitVec.ofNat 256 j) :: assign V a b

section
variable (V : VEnv (Bridge.Dialect c g)) (j : Nat) (a b : U256)

theorem getIdx : (frame V j a b).get "idx" = some (BitVec.ofNat 256 j) := rfl

theorem getFirst {u : U256} (h : V.get "x_pow_2i_minus1" = some u) :
    (frame V j a b).get "x_pow_2i_minus1" = some a := by
  unfold frame assign
  rw [venv_get_cons_ne (D := Bridge.Dialect c g) (by decide : "x_pow_2i_minus1" ≠ "idx"),
    venv_get_set_ne (D := Bridge.Dialect c g) (by decide : "x_pow_2i_minus1" ≠ "x_pow_2i")]
  exact venv_get_set_same (D := Bridge.Dialect c g) h

theorem getSecond {v : U256} (h : V.get "x_pow_2i" = some v) :
    (frame V j a b).get "x_pow_2i" = some b := by
  unfold frame assign
  rw [venv_get_cons_ne (D := Bridge.Dialect c g) (by decide : "x_pow_2i" ≠ "idx")]
  apply venv_get_set_same (D := Bridge.Dialect c g) (v := v)
  rwa [venv_get_set_ne (D := Bridge.Dialect c g) (by decide : "x_pow_2i" ≠ "x_pow_2i_minus1")]

theorem getOther (s : String) (hi : s ≠ "idx") (ha : s ≠ "x_pow_2i_minus1")
    (hb : s ≠ "x_pow_2i") : (frame V j a b).get s = V.get s := by
  unfold frame assign
  rw [venv_get_cons_ne (D := Bridge.Dialect c g) hi, venv_get_set_ne (D := Bridge.Dialect c g) hb, venv_get_set_ne (D := Bridge.Dialect c g) ha]

theorem setFirst (a' : U256) :
    (frame V j a b).set "x_pow_2i_minus1" a' = frame V j a' b := by
  unfold frame assign
  rw [venv_set_cons_ne (D := Bridge.Dialect c g) (by decide : "idx" ≠ "x_pow_2i_minus1"),
    venv_set_comm (D := Bridge.Dialect c g) (by decide : "x_pow_2i" ≠ "x_pow_2i_minus1"), venv_set_set (D := Bridge.Dialect c g)]

theorem setSecond (b' : U256) : (frame V j a b).set "x_pow_2i" b' = frame V j a b' := by
  unfold frame assign
  rw [venv_set_cons_ne (D := Bridge.Dialect c g) (by decide : "idx" ≠ "x_pow_2i"), venv_set_set (D := Bridge.Dialect c g)]

theorem setIdx : (frame V j a b).set "idx"
    (BitVec.ofNat 256 j + litValue (.number 1)) = frame V (j+1) a b := by
  unfold frame
  rw [venv_set_cons_same (D := Bridge.Dialect c g), BitVec.ofNat_add]
  rfl

theorem exit : restore V (frame V j a b) = assign V a b :=
  restore_cons_length (by simp [assign, venv_set_length (D := Bridge.Dialect c g)])

theorem restoreFrame (i : Nat) (a' b' : U256) :
    restore (frame V j a b) (frame V i a' b') = frame V i a' b' :=
  restore_eq_self (by simp [frame, assign, venv_set_length (D := Bridge.Dialect c g)])

end

def current (V : VEnv (Bridge.Dialect c g)) (rw x : U256) (j : Nat) :=
  frame V j (wSplit rw x j).1 (wSplit rw x j).2

theorem all (funs : FunEnv (Bridge.Dialect c g)) (k : Nat) (hk : k < 2^256)
    (V : VEnv (Bridge.Dialect c g)) (s : EvmState) (x rw : U256)
    (hkg : V.get "k" = some (BitVec.ofNat 256 k))
    (ha : V.get "x_pow_2i_minus1" = some 1)
    (hb : V.get "x_pow_2i" = some x)
    (hx : V.get "x" = some x) (hr : V.get "r" = some rw) :
    AllRuns funs V s [loop] (fun W t o =>
      o = .normal ∧ t = s ∧ W = assign V (wSplit rw x k).1 (wSplit rw x k).2) := by
  unfold loop
  refine allRuns_for_cons_wp (Bridge.Dialect c g) (Bopen c g) (Cnone _)
    (Bopen_sound c g) (Cnone_sound _) (n := 20)
    (fun W t => ∃ j, j ≤ k ∧ t = s ∧ W = current V rw x j) ?_ ?_
  · refine ⟨rfl, ⟨0, Nat.zero_le _, rfl, ?_⟩⟩
    change ("idx", (0 : U256)) :: V = ("idx", (0 : U256)) ::
      (V.set "x_pow_2i_minus1" 1).set "x_pow_2i" x
    rw [venv_set_eq_self ha, venv_set_eq_self hb]
  · rintro Vi t ⟨j, hj, rfl, rfl⟩
    have kg := (getOther V j (wSplit rw x j).1 (wSplit rw x j).2 "k" (by decide) (by decide) (by decide)).trans hkg
    have xg := (getOther V j (wSplit rw x j).1 (wSplit rw x j).2 "x" (by decide) (by decide) (by decide)).trans hx
    have rg := (getOther V j (wSplit rw x j).1 (wSplit rw x j).2 "r" (by decide) (by decide) (by decide)).trans hr
    have ag := getFirst V j (wSplit rw x j).1 (wSplit rw x j).2 ha
    simp only [current, cond, post, body, wpIter, wpE, wpA, wpS, wpSS, kg, getIdx,
      ag, xg, rg]
    simp only [Bopen, stepOp, bin]
    refine ⟨?_, ?_⟩
    · intro h
      have eq : j = k := Nat.le_antisymm hj (lt_guard_false (by omega) hk h)
      refine ⟨?_⟩
      intro W t' o run
      cases run with
      | seqNil =>
        subst j
        exact ⟨rfl, rfl, exit ..⟩
    · intro h
      have hlt : j < k := lt_guard_true (by omega) hk h
      simp only [ter, VEnv.setMany, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
        List.foldl_nil, setFirst, getSecond V j _ _ hb,
        getOther V j _ _ "r" (by decide) (by decide) (by decide), hr,
        setSecond, restoreFrame, getIdx, setIdx]
      exact ⟨rfl, ⟨rfl, ⟨rfl, j + 1, hlt, trivial, rfl⟩⟩⟩

#assert_axioms all [propext, Classical.choice, Quot.sound] native []

end Split
end Midfall.LoweringV3.QuotientRows
