import Midfall.Compiler.KeyImage

/-! Execute the actual constructor from start to RETURN in the open
EVM dialect. Only the deposit and deployment context sit outside the
assembly. Both modes use this same constructor. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Source.Key

open Midfall Midfall.Generator
open YulSemantics YulSemantics.EVM
open Midfall.LoweringV3
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.CheckedGenerator.Direct (word num number_eval)

def addr (i : Nat) : Expr Op := .builtin .add [.var "payload", num i]
def store (i : Nat) (w : Word256) : Stmt Op :=
  .exprStmt (.builtin .mstore [addr i, num w.toNat])

def stores : List Word256 → Nat → Body
  | [], _ => []
  | w :: ws, i => store i w :: stores ws (i+32)

def close (len : Nat) : Stmt Op := .exprStmt (.builtin .ret [.var "runtime", num len])

def ast (vk : Halo2VerifyingKey) : Body :=
  .letDecl ["runtime"] (some (num 128)) ::
  .letDecl ["payload"] (some (.builtin .add [.var "runtime", num 1])) ::
  .exprStmt (.builtin .mstore8 [.var "runtime", num 254]) ::
  (stores (words vk) 0 ++ [close vk.runtimeLen])

def halt (s : EvmState) (n : Nat) : EvmState :=
  { touchMemory s 128 n with halted := some (.ret, readBytes s.memory 128 n) }

def finalState (vk : Halo2VerifyingKey) (s : EvmState) : EvmState :=
  halt (fill (words vk) 129 (mark s 128)) vk.runtimeLen

theorem deposited (vk : Halo2VerifyingKey) (s : EvmState) :
    (finalState vk s).halted = some (.ret, vk.runtimeBytes.data.toList) := by
  change some (HaltKind.ret, readBytes (fill (words vk) (128+1) (mark s 128)).memory 128 vk.runtimeLen) = _
  rw [returned vk 128]

variable {c : ExternalCalls} {gas : ExternalGas}
  (funs : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))

def locals (V : VEnv (Dialect c gas)) : VEnv (Dialect c gas) :=
  ("payload", word 129) :: ("runtime", word 128) :: V

theorem addr_ok (i : Nat) (s : EvmState) :
    EvalExpr (Dialect c gas) funs (locals V) s (addr i) (.vals [word (129+i)] s) := by
  rw [show word (129+i) = word 129 + word i from BitVec.ofNat_add ..]
  refine Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval funs _ _ i))
    (Step.var (v := word 129) rfl)) ?_
  rfl

theorem store_ok (i : Nat) (w : Word256) (s : EvmState) (hi : 129 + i < 2^256) :
    ExecStmt (Dialect c gas) funs (locals V) s (store i w) (locals V)
      (put s (129+i) w) .normal := by
  have hw : word w.toNat = w := by simp [word]
  have hp : (word (129+i)).toNat = 129+i :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hi)
  apply Step.exprStmt
  refine Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil
    (number_eval funs _ _ w.toNat)) (addr_ok funs V i _)) ?_
  rw [hw]
  rw [show put s (129+i) w = put s (word (129+i)).toNat w by rw [hp]]
  rfl

theorem close_ok (n : Nat) (s : EvmState) (hn : n < 2^256) :
    ExecStmt (Dialect c gas) funs (locals V) s (close n) (locals V) (halt s n) .halt := by
  apply Step.exprStmtHalt
  refine Step.builtinHalt (Step.argsCons (Step.argsCons Step.argsNil
    (number_eval funs _ _ n)) (Step.var (v := word 128) rfl)) ?_
  have eq : halt s n = halt s (word n).toNat := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [eq]
  rfl

theorem stores_ok (ws : List Word256) (i n : Nat) (s : EvmState)
    (hi : 129 + i + 32 * ws.length < 2^256) (hn : n < 2^256) :
    ExecStmts (Dialect c gas) funs (locals V) s (stores ws i ++ [close n]) (locals V)
      (halt (fill ws (129+i) s) n) .halt := by
  induction ws generalizing i s with
  | nil => exact Step.seqStop (close_ok funs V n s hn) (by decide)
  | cons w ws ih =>
    simp only [List.length_cons, Nat.mul_succ] at hi
    rw [stores, List.cons_append, fill, Nat.add_assoc]
    exact Step.seqCons (store_ok funs V i w s (by omega)) (ih _ _ (by omega))

/-- A word-safe address range suffices for the source constructor. -/
theorem exec_source (vk : Halo2VerifyingKey) (s : EvmState) (h : vk.runtimeLen < 2^200) :
    ExecStmts (Dialect c gas) funs V s (ast vk) (locals V) (finalState vk s) .halt := by
  have hn : vk.runtimeLen < 2^256 := by omega
  have hi : 129 + 0 + 32 * (words vk).length < 2^256 := by
    rw [word_count]
    rw [Halo2VerifyingKey.runtimeLen] at h
    omega
  refine Step.seqCons (Step.letVal (number_eval funs V s 128) rfl) ?_
  refine Step.seqCons (Step.letVal (vals := [word 129]) (st1 := s) (Step.builtinOk
    (Step.argsCons (Step.argsCons Step.argsNil (number_eval funs _ _ 1))
    (Step.var (v := word 128) rfl)) ?_) rfl) ?_
  · rfl
  refine Step.seqCons (st1 := mark s 128) (Step.exprStmt (Step.builtinOk
    (Step.argsCons (Step.argsCons Step.argsNil (number_eval funs _ _ 254))
    (Step.var (v := word 128) rfl)) ?_)) ?_
  · rfl
  exact stores_ok funs V _ 0 _ _ hi hn

theorem exec (vk : Halo2VerifyingKey) (s : EvmState) (h : vk.runtimeLen ≤ 24576) :
    ExecStmts (Dialect c gas) funs V s (ast vk) (locals V) (finalState vk s) .halt :=
  exec_source _ _ _ _ (by omega)

/-- The source gate checks the parsed AST and a bound for word arithmetic.
The separate code-size test below concerns a possible code deposit. -/
def check (src : ByteArray) (vk : Halo2VerifyingKey) : Bool :=
  match key src with
  | some b => decide (vk.runtimeLen < 2^200) && SyntaxEq.stmtsBeq b (ast vk)
  | none => false

theorem checked {src : ByteArray} {vk : Halo2VerifyingKey} (h : check src vk = true) :
    vk.runtimeLen < 2^200 ∧ key src = some (ast vk) := by
  unfold check at h
  split at h
  · rename_i b eq
    rw [Bool.and_eq_true] at h
    obtain ⟨hn, he⟩ := h
    exact ⟨of_decide_eq_true hn, eq.trans (congrArg some (SyntaxEq.stmtsBeq_eq _ _ he))⟩
  · contradiction

/-- Strict legacy gate. The size includes the leading sentinel. -/
def deploymentCheck (src : ByteArray) (vk : Halo2VerifyingKey) : Bool :=
  check src vk && decide (vk.runtimeLen ≤ 24576)

theorem deployment_iff {src : ByteArray} {vk : Halo2VerifyingKey} :
    deploymentCheck src vk = true ↔
      (match key src with
       | some b => decide (vk.runtimeLen ≤ 24576) && SyntaxEq.stmtsBeq b (ast vk)
       | none => false) = true := by
  unfold deploymentCheck check
  cases key src <;> simp only [Bool.and_eq_true,decide_eq_true_eq]
  · simp
  · exact ⟨fun ⟨⟨_,h⟩,n⟩ => ⟨n,h⟩,fun ⟨n,h⟩ => ⟨⟨by omega,h⟩,n⟩⟩

theorem deployment_checked {src : ByteArray} {vk : Halo2VerifyingKey}
    (h : deploymentCheck src vk = true) :
    vk.runtimeLen ≤ 24576 ∧ key src = some (ast vk) := by
  obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true k,(checked h).2⟩

/-- This relation starts at the sole assembly block of the constructor.
There is no matching clause for a parse failure or an extra declaration. -/
def Runs (calls : ExternalCalls) (cost : ExternalGas) (src : ByteArray)
    (s : EvmState) (out : Outcome) (t : EvmState) : Prop :=
  ∃ b, key src = some b ∧ ExecStmt (Dialect calls cost) [] [] s (.block b) [] t out

theorem runs {src : ByteArray} {vk : Halo2VerifyingKey} (h : check src vk = true)
    (s : EvmState) : Runs c gas src s .halt (finalState vk s) := by
  obtain ⟨hn, he⟩ := checked h
  exact ⟨_, he, Step.block (exec_source _ [] vk s hn)⟩

theorem runs_iff {src : ByteArray} {vk : Halo2VerifyingKey} (h : check src vk = true)
    (hc : c.Functional) (hg : gas.Functional) (s t : EvmState) (out : Outcome) :
    Runs c gas src s out t ↔
      out = .halt ∧ t = finalState vk s ∧ t.halted = some (.ret, vk.runtimeBytes.data.toList) := by
  constructor
  · rintro ⟨b, hb, run⟩
    obtain ⟨b', hb', canon⟩ := runs (c := c) (gas := gas) h s
    rw [hb] at hb'
    cases hb'
    obtain ⟨_, ht, ho⟩ := ExecStmt.det (dialect_deterministic hc hg) run canon
    exact ⟨ho, ht, by rw [ht, deposited]⟩
  · rintro ⟨rfl, rfl, _⟩
    exact runs h s

#assert_axioms runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms runs_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms deposited [propext, Classical.choice, Quot.sound] native []
#assert_axioms exec_source [propext, Classical.choice, Quot.sound] native []
#assert_axioms deployment_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms deployment_checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms exec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Source.Key
