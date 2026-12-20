import Midfall.Compiler.Evaluator.Schema

/-!
Memory footprints for compacting and expanding the ordered selector
array. The induction records all words, all untouched bytes and every
state field other than memory and its watermark.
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


structure Writes (p n : Nat) (s t : EvmState) : Prop where
  state : t = {s with memory := t.memory, activeWords := t.activeWords}
  outside : ∀ i, i < p ∨ p+n ≤ i → t.memory i = s.memory i

namespace Writes

theorem refl (p n : Nat) (s : EvmState) : Writes p n s s := ⟨rfl,fun _ _ => rfl⟩

theorem frame (h : Writes p n s t) (hp : floor ≤ p) : Frame floor s t :=
  ⟨h.state,fun i hi => h.outside i (.inl (hi.trans_le hp))⟩

theorem env (h : Writes p n s t) : t.env = s.env := by rw [h.state]

theorem load (h : Writes p n s t) (hq : q + 32 ≤ p ∨ p+n ≤ q) :
    loadWord t.memory q = loadWord s.memory q := by
  apply Midfall.Yul.Word.loadWord_congr
  intro j hj
  exact h.outside _ (by omega)

theorem trans (h : Writes p n s t) (k : Writes p n t u) : Writes p n s u :=
  ⟨((h.frame le_rfl).trans (k.frame le_rfl)).state,
    fun i hi => (k.outside i hi).trans (h.outside i hi)⟩

theorem widen (h : Writes p n s t) (hp : q ≤ p) (hn : p+n ≤ q+i) : Writes q i s t :=
  ⟨h.state,fun j hj => h.outside j (by omega)⟩

theorem append (h : Writes p n s t) (k : Writes (p+n) i t u) : Writes p (n+i) s u :=
  (h.widen le_rfl (by omega)).trans (k.widen (by omega) (by omega))

theorem touch (p n q m : Nat) (s : EvmState) : Writes p n s (touchMemory s q m) :=
  ⟨rfl,fun _ _ => rfl⟩

theorem store (p : Nat) (w : U256) (s : EvmState) :
    Writes p 32 s (Permissions.written s p w) := by
  refine ⟨rfl,?_⟩
  intro j hj
  change storeWord s.memory p w j = _
  rw [storeWord,ite_eq_right (by omega)]

end Writes

structure Copy (p q n : Nat) (s t : EvmState) : Prop where
  writes : Writes p (32*n) s t
  words : ∀ i < n, loadWord t.memory (p+32*i) = loadWord s.memory (q+32*i)

def moved (s : EvmState) (p q : Nat) : EvmState :=
  Permissions.written (touchMemory s q 32) p (loadWord s.memory q)

theorem moved_writes (s : EvmState) (p q : Nat) : Writes p 32 s (moved s p q) :=
  (Writes.touch _ _ _ _ _).trans (.store _ _ _)

theorem moved_load (s : EvmState) (p q : Nat) :
    loadWord (moved s p q).memory p = loadWord s.memory q :=
  Midfall.Yul.Word.loadWord_storeWord_same _ _ _

def Between (floor p q n : Nat) : Prop :=
  floor ≤ p ∧ floor ≤ q ∧ p+32*n ≤ 2^256 ∧ q+32*n ≤ 2^256 ∧
    (p+32*n ≤ q ∨ q+32*n ≤ p)

theorem Copy.empty (p q : Nat) (s : EvmState) : Copy p q 0 s s :=
  ⟨.refl _ _ _,by simp⟩

theorem Copy.step (h : Copy p q i s t) (fit : Between floor p q n) (hi : i < n) :
    Copy p q (i+1) s (moved t (p+32*i) (q+32*i)) := by
  unfold Between at fit
  have next := moved_writes t (p+32*i) (q+32*i)
  constructor
  · rw [Nat.mul_succ]
    exact h.writes.append next
  · intro j hj
    by_cases he : j = i
    · subst j
      rw [moved_load]
      exact h.writes.load (by omega)
    · rw [next.load (by omega)]
      exact h.words j (by omega)

#assert_axioms Writes.trans [] native []
#assert_axioms Writes.load [propext, Quot.sound] native []
#assert_axioms Writes.append [propext, Quot.sound] native []
#assert_axioms moved_writes [propext, Quot.sound] native []
#assert_axioms moved_load [propext, Quot.sound] native []
#assert_axioms Copy.step [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

