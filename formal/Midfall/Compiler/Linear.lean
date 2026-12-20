import Midfall.Compiler.SplitProgress
import Midfall.Compiler.Sequences
import Midfall.Compiler.Writes

/-! The full common quotient linearization scope. The only free local is
the scalar modulus. Both addresses come from the Solidity constant table. -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 500000

namespace Midfall.CheckedGenerator.Linear

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.LoweringV2 Midfall.Lowering.GenAst
open Midfall.LoweringV3.QuotientRows Midfall.LoweringV3.LagrangeRows
open YulSemantics YulSemantics.EVM Midfall.Yul
open Midfall.CheckedGenerator.Direct (word num number_eval heap)

abbrev E := Expr EVM.Op
abbrev B := Block EVM.Op

def front (src : E) (k : Nat) : B :=
  [ylet "x" (yop .mload [src]), ylet "k" (ylit k), ylet "x_pow_2i" (yvar "x"),
    ylet "x_pow_2i_minus1" (ylit 1)]

def back (dst modulus : E) : B :=
  [ylet "x_split" (yvar "x_pow_2i_minus1"),
   ylet "one_minus_x_n" (yop .addmod [ylit 1, yop .sub [modulus, yvar "x_pow_2i"], modulus]),
   yexpr (yop .mstore [dst, yvar "x_split"]),
   yexpr (yop .mstore [yop .add [dst, ylit 32], yvar "one_minus_x_n"])]

def rawLoop (modulus : E) : Stmt EVM.Op :=
  .forLoop Split.init Split.cond Split.post
    [.assign ["x_pow_2i_minus1"] (.builtin .mulmod [
      .builtin .mulmod [.var "x_pow_2i_minus1", .var "x_pow_2i_minus1", modulus],
      .var "x", modulus]),
     .assign ["x_pow_2i"] (.builtin .mulmod [.var "x_pow_2i", .var "x_pow_2i", modulus])]

def code (src dst modulus : E) (k : Nat) : B :=
  front src k ++ [rawLoop modulus] ++ back dst modulus

theorem shape (cs : Inline.Consts) (k : Nat) :
    Inline.inlineContractConstants cs (emitQuotientLinAt k) =
      [.block (code (Blocks.VkLoading.vkSite "X_MPTR" cs)
        (Blocks.VkLoading.vkSite "QUOTIENT_MPTR" cs)
        (Blocks.VkLoading.vkSite "r" cs) k)] := by
  kernel_rfl

theorem specialize (cs : Inline.Consts) (k src dst : Nat)
    (hs : cs.lookup "X_MPTR" = some src) (hd : cs.lookup "QUOTIENT_MPTR" = some dst)
    (hr : cs.lookup "r" = none) :
    Inline.inlineContractConstants cs (emitQuotientLinAt k) =
      [.block (code (num src) (num dst) (.var "r") k)] := by
  rw [shape]
  simp only [Blocks.VkLoading.vkSite, hs, hd, hr]
  rfl

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Bridge.Dialect c g)) (s : EvmState) (V : VEnv (Bridge.Dialect c g))
  {p : Nat} [Fact (Nat.Prime p)]

def regs (V : VEnv (Bridge.Dialect c g)) (k : Nat) (x a b : U256) :
    VEnv (Bridge.Dialect c g) :=
  ("x_pow_2i_minus1", a) :: ("x_pow_2i", b) :: ("k", word k) :: ("x", x) :: V

def live (V : VEnv (Bridge.Dialect c g)) (k : Nat) (x : Fr p) : VEnv (Bridge.Dialect c g) :=
  regs V k (frWord x) (frWord (x ^ (2^k - 1))) (frWord (x ^ (2^k)))

theorem init_ok (k src : Nat) (hs : src < 2^256) (x : U256) (h : heap s src = x) :
    ExecStmts (Bridge.Dialect c g) funs V s (front (num src) k)
      (regs V k x 1 x) (touchMemory s src 32) .normal := by
  have get : EvalExpr (Bridge.Dialect c g) funs V s (.builtin .mload [num src])
      (.vals [x] (touchMemory s src 32)) := by
    have he : (word src).toNat = src := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hs)
    subst x
    refine Step.builtinOk (Step.argsCons Step.argsNil (number_eval funs V _ _)) ?_
    exact (show (Bridge.Dialect c g).Builtin .mload [word src] s
      (.ok [heap s src] (touchMemory s src 32)) from by
      conv => rhs; rw [← he]
      rfl)
  refine Step.seqCons (Step.letVal get rfl) ?_
  refine Step.seqCons (Step.letVal (number_eval funs _ _ k) rfl) ?_
  refine Step.seqCons (Step.letVal (Step.var (v := x) rfl) rfl) ?_
  exact Step.seqCons (Step.letVal (number_eval funs _ _ 1) rfl) Step.seqNil

theorem regs_modulus (k : Nat) (x a b : U256) :
    (regs V k x a b).get "r" = V.get "r" := by
  unfold regs
  repeat' rw [Midfall.LoweringV3.PcsRows.venv_get_cons_ne (D := Bridge.Dialect c g) (by decide)]

theorem core (k : Nat) (hk : k < 2^256) (x : Fr p)
    (hp : p < 2^256) (hr : V.get "r" = some (word p)) :
    ExecStmts (Bridge.Dialect c g) funs (regs V k (frWord x) 1 (frWord x)) s
      [Split.loop] (live V k x) s .normal := by
  have h := Splitting.start funs s (regs V k (frWord x) 1 (frWord x))
    hk rfl rfl rfl (x := frWord x) rfl ((regs_modulus V _ _ _ _).trans hr)
  unfold word at h
  rw [Splitting.powers hp] at h
  exact h

def push (V : VEnv (Bridge.Dialect c g)) (k : Nat) (x : Fr p) : VEnv (Bridge.Dialect c g) :=
  ("x_split", frWord (x ^ (2^k - 1))) :: live V k x

def out (V : VEnv (Bridge.Dialect c g)) (k : Nat) (x : Fr p) : VEnv (Bridge.Dialect c g) :=
  ("one_minus_x_n", frWord (1 - x ^ (2^k))) :: push V k x

theorem complement (hp : p < 2^256) (hr : V.get "r" = some (word p))
    (k : Nat) (x : Fr p) :
    EvalExpr (Bridge.Dialect c g) funs (push V k x) s
      (.builtin .addmod [num 1, .builtin .sub [.var "r", .var "x_pow_2i"], .var "r"])
      (.vals [frWord (1 - x^(2^k))] s) := by
  have rg : (push V k x).get "r" = some (word p) := by
    unfold push live
    rw [Midfall.LoweringV3.PcsRows.venv_get_cons_ne (D := Bridge.Dialect c g)
      (by decide : "r" ≠ "x_split"), regs_modulus, hr]
  have xg : (push V k x).get "x_pow_2i" = some (frWord (x^(2^k))) := rfl
  have sub : EvalExpr (Bridge.Dialect c g) funs (push V k x) s
      (.builtin .sub [.var "r", .var "x_pow_2i"]) (.vals [word p - frWord (x^(2^k))] s) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (Step.var xg)) (Step.var rg)) rfl
  rw [frWord_sub hp, frWord_one]
  exact Step.builtinOk (Step.argsCons
    (Step.argsCons (Step.argsCons Step.argsNil (Step.var rg)) sub)
    (number_eval funs _ s 1)) rfl

def store (s : EvmState) (dst : Nat) (w : Word256) : EvmState :=
  { touchMemory s dst 32 with memory := storeWord s.memory dst w }

def result (s : EvmState) (k dst : Nat) (x : Fr p) : EvmState :=
  store (store s dst (frWord (x ^ (2^k - 1)))) (dst + 32) (frWord (1 - x ^ (2^k)))

theorem save {dst : Nat} {name : String} {w : Word256} {address : E}
    (hd : dst < 2^256) (hv : V.get name = some w)
    (he : EvalExpr (Bridge.Dialect c g) funs V s address (.vals [word dst] s)) :
    ExecStmt (Bridge.Dialect c g) funs V s
      (.exprStmt (.builtin .mstore [address, .var name])) V (store s dst w) .normal := by
  have eq : (word dst).toNat = dst := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hd)
  refine Step.exprStmt (Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (Step.var hv))
    he) ?_)
  rw [show store s dst w = store s (word dst).toNat w by rw [eq]]
  rfl

theorem plus32 (dst : Nat) :
    EvalExpr (Bridge.Dialect c g) funs V s (.builtin .add [num dst, num 32])
      (.vals [word (dst + 32)] s) := by
  rw [word, BitVec.ofNat_add]
  exact Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval funs V s 32))
    (number_eval funs V s dst)) rfl

theorem back_ok (hp : p < 2^256) (hr : V.get "r" = some (word p))
    (k dst : Nat) (hd : dst + 32 < 2^256) (x : Fr p) :
    ExecStmts (Bridge.Dialect c g) funs (live V k x) s (back (num dst) (.var "r"))
      (out V k x) (result s k dst x) .normal := by
  refine Step.seqCons (V1 := push V k x) (st1 := s)
    (Step.letVal (D := Bridge.Dialect c g) (vars := ["x_split"])
      (Step.var (v := frWord (x^(2^k-1))) (x := "x_pow_2i_minus1") rfl) rfl) ?_
  refine Step.seqCons (V1 := out V k x) (st1 := s)
    (Step.letVal (complement funs s V hp hr k x) rfl) ?_
  exact Step.seqCons (save funs s _ (by omega : dst < 2^256)
      (name := "x_split") (w := frWord (x^(2^k-1))) rfl (number_eval funs _ s dst))
    (Step.seqCons (save funs _ _ hd (name := "one_minus_x_n")
      (w := frWord (1 - x^(2^k))) rfl (plus32 funs _ _ dst)) Step.seqNil)

theorem restore_out (k : Nat) (x : Fr p) : restore V (out V k x) = V := by
  simp only [restore, out, push, live, regs, List.length_cons]
  rw [show V.length + 1 + 1 + 1 + 1 + 1 + 1 - V.length = 6 by omega]
  rfl

theorem code_run (hp : p < 2^256) (hr : V.get "r" = some (word p))
    (k src dst : Nat) (hk : k < 2^256) (hs : src < 2^256) (hd : dst+32 < 2^256)
    (x : Fr p) (h : heap s src = frWord x) :
    ExecStmts (Bridge.Dialect c g) funs V s (code (num src) (num dst) (.var "r") k)
      (out V k x) (result (touchMemory s src 32) k dst x) .normal :=
  Sequence.append (Sequence.append (init_ok funs s V k src hs _ h)
    (core funs _ V k hk x hp hr)) (back_ok funs _ V hp hr k dst hd x)

open Midfall.Yul.Word (loadWord_storeWord_same loadWord_storeWord_disjoint)

def Effects (s t : EvmState) (k dst : Nat) (x : Fr p) : Prop :=
  heap t dst = frWord (x ^ (2^k - 1)) ∧
  heap t (dst+32) = frWord (1 - x ^ (2^k)) ∧
  (∀ q, q+32 ≤ dst ∨ dst+64 ≤ q → heap t q = heap s q) ∧
  t.env = s.env ∧ t.halted = s.halted

theorem effects (k src dst : Nat) (x : Fr p) :
    Effects s (result (touchMemory s src 32) k dst x) k dst x := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · simp only [heap, result, store]
    rw [loadWord_storeWord_disjoint _ _ _ _ (Or.inl (le_refl _)), loadWord_storeWord_same]
  · exact loadWord_storeWord_same ..
  · intro q h
    simp only [heap, result, store]
    rw [loadWord_storeWord_disjoint _ _ _ _ (by omega),
        loadWord_storeWord_disjoint _ _ _ _ (by omega)]
    rfl

theorem emitted (cs : Inline.Consts) (k src dst : Nat)
    (hs : cs.lookup "X_MPTR" = some src) (hd : cs.lookup "QUOTIENT_MPTR" = some dst)
    (hn : cs.lookup "r" = none) (hp : p < 2^256) (hr : V.get "r" = some (word p))
    (hk : k < 2^256) (hsb : src < 2^256) (hdb : dst+32 < 2^256)
    (x : Fr p) (h : heap s src = frWord x) :
    ExecStmts (Bridge.Dialect c g) funs V s (Inline.inlineContractConstants cs
      (emitQuotientLinAt k)) V (result (touchMemory s src 32) k dst x) .normal := by
  rw [specialize cs k src dst hs hd hn]
  exact Sequence.cons (Sequence.scope (code_run _ s V hp hr k src dst hk hsb hdb x h)
    (restore_out V k x))

theorem emitted_iff (cs : Inline.Consts) (k src dst : Nat)
    (hs : cs.lookup "X_MPTR" = some src) (hd : cs.lookup "QUOTIENT_MPTR" = some dst)
    (hn : cs.lookup "r" = none) (hp : p < 2^256) (hr : V.get "r" = some (word p))
    (hk : k < 2^256) (hsb : src < 2^256) (hdb : dst+32 < 2^256)
    (x : Fr p) (h : heap s src = frWord x) (hc : c.Functional) (hg : g.Functional)
    (W : VEnv (Bridge.Dialect c g)) (t : EvmState) (o : Outcome) :
    ExecStmts (Bridge.Dialect c g) funs V s
      (Inline.inlineContractConstants cs (emitQuotientLinAt k)) W t o ↔
      W = V ∧ t = result (touchMemory s src 32) k dst x ∧ o = .normal ∧ Effects s t k dst x := by
  have run := emitted funs s V cs k src dst hs hd hn hp hr hk hsb hdb x h
  constructor
  · intro step
    obtain ⟨hv, ht, ho⟩ := ExecStmts.det (Bridge.dialect_deterministic hc hg) step run
    exact ⟨hv, ht, ho, by rw [ht]; exact effects ..⟩
  · rintro ⟨rfl, rfl, rfl, _⟩
    exact run

#assert_axioms shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms emitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms emitted_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Linear
