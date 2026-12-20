import Midfall.Compiler.Writes

/-! Separation of the mutable buckets and power table from one another,
the gate reads and the VK constants. All bounds are in bytes. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv VEnv ExecStmt ExecStmts)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)

def Layout.buckets (l : Layout) : List (Option Nat) := none :: l.columns.map some

def Layout.Valid (l : Layout) (gs : Gates) : Prop :=
  l.check gs = true ∧ l.selector + 32 * l.columns.length ≤ l.state ∧
  l.power l.count ≤ l.stack ∧ l.stack + 32 * l.stackWords ≤ 2^256 ∧
  gs.length ≤ l.count ∧ l.columns.Nodup ∧ ∀ g ∈ gs, g.1 ∈ l.buckets

instance (l : Layout) (gs : Gates) : Decidable (l.Valid gs) := by
  unfold Layout.Valid
  infer_instance

def Layout.internal (l : Layout) (p : Nat) : Prop :=
  (l.selector ≤ p ∧ p + 32 ≤ l.selector + 32 * l.columns.length) ∨
  (l.state ≤ p ∧ p + 32 ≤ l.power l.count)

variable {l : Layout} {gs : Gates}

theorem Layout.Valid.within (ok : l.Valid gs) {p : Nat} (h : l.internal p) :
    p < 2^256 := by
  obtain ⟨_, hs, hp, he, _⟩ := ok
  unfold Layout.internal at h
  unfold Layout.power at hp h
  omega

theorem Layout.internal.apart {p q : Nat} (hw : l.internal p) (hr : l.free q) :
    Apart p q := by
  unfold Layout.internal at hw
  unfold Layout.free at hr
  unfold Apart
  omega

theorem Layout.bucket_internal {b : Option Nat} (hb : b ∈ l.buckets) :
    l.internal (l.bucket b) := by
  cases b with
  | none =>
    right
    simp only [Layout.bucket, Layout.power]
    omega
  | some c =>
    left
    have hc : c ∈ l.columns := by simpa [Layout.buckets] using hb
    have hi := List.idxOf_lt_length_of_mem hc
    simp only [Layout.bucket]
    omega

theorem Layout.Valid.bucket_range (ok : l.Valid gs) {b : Option Nat} (hb : b ∈ l.buckets) :
    l.bucket b ≤ l.state := by
  have hs := ok.2.1
  cases b with
  | none => exact le_rfl
  | some c =>
    have hc : c ∈ l.columns := by simpa [Layout.buckets] using hb
    have hi := List.idxOf_lt_length_of_mem hc
    simp only [Layout.bucket]
    omega

theorem Layout.Valid.distinct (ok : l.Valid gs) {b d : Option Nat}
    (hb : b ∈ l.buckets) (hd : d ∈ l.buckets) (hne : b ≠ d) :
    Apart (l.bucket b) (l.bucket d) := by
  have hs := ok.2.1
  unfold Apart
  cases b <;> cases d
  · contradiction
  · rename_i d
    have hi := List.idxOf_lt_length_of_mem
      (show d ∈ l.columns by simpa [Layout.buckets] using hd)
    simp only [Layout.bucket]
    omega
  · rename_i b
    have hi := List.idxOf_lt_length_of_mem
      (show b ∈ l.columns by simpa [Layout.buckets] using hb)
    simp only [Layout.bucket]
    omega
  · rename_i b d
    have ib := List.getElem?_idxOf
      (show b ∈ l.columns by simpa [Layout.buckets] using hb)
    have id := List.getElem?_idxOf
      (show d ∈ l.columns by simpa [Layout.buckets] using hd)
    have diff : l.columns.idxOf b ≠ l.columns.idxOf d := by
      intro e
      rw [e, id] at ib
      exact hne ib.symm
    simp only [Layout.bucket]
    omega

theorem Layout.power_internal {i : Nat} (hi : i < l.count) :
    l.internal (l.power i) := by
  right
  simp only [Layout.power]
  omega

theorem Ready.write {read : Slot → FrR} {s : EvmState}
    (mem : Ready l gs (heap s) read) (ok : l.Valid gs) {w : Write}
    (hw : l.internal w.dst) : Ready l gs (heap (w.apply s)) read := by
  have bound := ok.within hw
  constructor
  · intro g hg slot hslot
    have free := (slot_bound ok.1 hg hslot).2
    rw [w.frame s bound _ (hw.apart free), mem.slots g hg slot hslot]
  · intro i e he
    have hi : i < (pool gs).length := by
      rw [← table_length]
      exact (List.getElem?_eq_some_iff.mp he).choose
    have free := of_decide_eq_true (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp ok.1).2 i (List.mem_range.mpr hi))
    rw [w.frame s bound _ (hw.apart free), mem.constants _ _ he]

#assert_axioms Layout.Valid.distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ready.write [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
