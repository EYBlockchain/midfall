import Midfall.Compiler.DirectYul

/-! Sequential memory writes in the actual Yul semantics. STORE is given
a byte address. The frame theorem requires disjoint 32-byte intervals. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv VEnv ExecStmt ExecStmts)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)

open Midfall.Yul.Word (loadWord_storeWord_same loadWord_storeWord_disjoint)

abbrev YStmt := YulSemantics.Stmt YulSemantics.EVM.Op

structure Write where
  dst : Nat
  rhs : Tree
  deriving Repr, DecidableEq

def Write.emit (w : Write) : YStmt :=
  .exprStmt (.builtin .mstore [num w.dst, w.rhs.emit])

def Write.apply (w : Write) (s : EvmState) : EvmState :=
  let p := (word w.dst).toNat
  let st := w.rhs.after s
  { touchMemory st p 32 with memory := storeWord st.memory p (w.rhs.eval (heap s)) }

def run : List Write → EvmState → EvmState
  | [], s => s
  | w :: ws, s => run ws (w.apply s)

@[simp] theorem run_append (ws xs : List Write) (s : EvmState) :
    run (ws ++ xs) s = run xs (run ws s) := by
  induction ws generalizing s <;> simp [run, *]

theorem Write.stored (w : Write) (s : EvmState) (hp : w.dst < 2^256) :
    heap (w.apply s) w.dst = w.rhs.eval (heap s) := by
  rw [heap, Write.apply]
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, loadWord_storeWord_same]

def Apart (p q : Nat) : Prop := q + 32 ≤ p ∨ p + 32 ≤ q

theorem Write.frame (w : Write) (s : EvmState) (hp : w.dst < 2^256)
    (q : Nat) (h : Apart w.dst q) : heap (w.apply s) q = heap s q := by
  simp only [heap, Write.apply, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
    Tree.after_memory, loadWord_storeWord_disjoint _ _ _ _ h]

theorem run_frame (ws : List Write) (s : EvmState) (q : Nat)
    (h : ∀ w ∈ ws, w.dst < 2^256 ∧ Apart w.dst q) : heap (run ws s) q = heap s q := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [List.forall_mem_cons] at h
    rw [run, ih _ h.2, w.frame s h.1.1 q h.1.2]

variable {c : ExternalCalls} {gas : ExternalGas}
  (funs : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))

theorem Write.exec (w : Write) (s : EvmState) :
    ExecStmt (Dialect c gas) funs V s w.emit V (w.apply s) .normal :=
  Step.exprStmt (Step.builtinOk
    (Step.argsCons (Step.argsCons Step.argsNil (Tree.run funs V w.rhs s))
      (number_eval funs V _ w.dst)) rfl)

theorem run_correct (ws : List Write) (s : EvmState) :
    ExecStmts (Dialect c gas) funs V s (ws.map Write.emit) V (run ws s) .normal := by
  induction ws generalizing s with
  | nil => exact Step.seqNil
  | cons w ws ih => exact Step.seqCons (w.exec funs V s) (ih _)

theorem run_iff (ws : List Write) (s : EvmState)
    (hc : c.Functional) (hgas : gas.Functional)
    {W : VEnv (Dialect c gas)} {t : EvmState} {o : YulSemantics.Outcome} :
    ExecStmts (Dialect c gas) funs V s (ws.map Write.emit) W t o ↔
      V = W ∧ run ws s = t ∧ o = .normal := by
  constructor
  · intro h
    obtain ⟨hv, ht, ho⟩ := ExecStmts.det (dialect_deterministic hc hgas)
      (run_correct funs V ws s) h
    exact ⟨hv, ht, ho.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact run_correct funs V ws s

#assert_axioms Write.stored [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
