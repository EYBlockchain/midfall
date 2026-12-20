import Midfall.Compiler.DirectFamilies.Check

/-! The allowed write addresses are the planned output, selector and
accumulator registers, the power table and reserved family scratch.
Track all unmodified bytes, all disjoint words, and the entire EVM state
outside the memory and its active-word count. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics.EVM

structure Changes (allowed : Nat → Prop) (s t : EvmState) : Prop where
  state : t = {s with memory := t.memory, activeWords := t.activeWords}
  byte : ∀ i, (∀ p, allowed p → p + 32 ≤ i ∨ i < p) → t.memory i = s.memory i
  word : ∀ q, (∀ p, allowed p → Apart p q) → heap t q = heap s q

variable {s t u : EvmState} {allowed allowed' : Nat → Prop}

theorem Changes.refl (allowed : Nat → Prop) (s : EvmState) : Changes allowed s s :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Changes.trans (h : Changes allowed s t) (k : Changes allowed t u) :
    Changes allowed s u :=
  ⟨k.state.trans (congrArg (fun v : EvmState =>
    {v with memory := u.memory, activeWords := u.activeWords}) h.state),
    fun _ hi => (k.byte _ hi).trans (h.byte _ hi),
    fun _ hq => (k.word _ hq).trans (h.word _ hq)⟩

theorem Changes.mono (h : Changes allowed s t) (sub : ∀ p, allowed p → allowed' p) :
    Changes allowed' s t :=
  ⟨h.state, fun i hi => h.byte i (fun p hp => hi p (sub p hp)),
    fun q hq => h.word q (fun p hp => hq p (sub p hp))⟩

theorem Changes.after (h : t = {s with activeWords := t.activeWords}) : Changes allowed s t := by
  refine ⟨h.trans ?_, ?_, ?_⟩
  · exact congrArg (fun v : EvmState =>
      {s with activeWords := t.activeWords, memory := v.memory}) h.symm
  · intro i _; rw [h]
  · intro q _; rw [h]; rfl

theorem one_change (w : Write) (s : EvmState) (hw : allowed w.dst) (hp : w.dst < 2^256) :
    Changes allowed s (w.apply s) := by
  refine ⟨?_, ?_, fun q h => w.frame s hp q (h w.dst hw)⟩
  · exact congrArg (fun v : EvmState =>
      {v with activeWords := (w.apply s).activeWords, memory := (w.apply s).memory})
        (tree_after w.rhs s)
  · intro i outside
    have h := outside _ hw
    simp only [Write.apply, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
      Tree.after_memory, storeWord]
    split <;> first | rfl | omega

theorem many_changes (ws : List Write) (s : EvmState)
    (hw : ∀ w ∈ ws, allowed w.dst ∧ w.dst < 2^256) :
    Changes allowed s (run ws s) := by
  induction ws generalizing s with
  | nil => exact Changes.refl ..
  | cons w ws ih =>
    rw [List.forall_mem_cons] at hw
    exact (one_change w s hw.1.1 hw.1.2).trans (ih _ hw.2)

theorem family_changes {l : Layout} {ws : Vm.Execution.Cells} {m : Memory}
    (h : Vm.Execution.Effects m s t ws) (hw : Writes l ws) : Changes (writable l) s t := by
  refine ⟨h.state.trans ?_, ?_, ?_⟩
  · exact congrArg (fun a => {s with memory := a, activeWords := t.activeWords}) h.memory.symm
  · intro i hi
    exact h.frameByte fun p x hp => hi p (hw (p,x) hp)
  · intro q hq
    exact h.frame fun p x hp => (hq p (hw (p,x) hp)).symm

def modified (b : Build) (p : Nat) : Prop :=
  b.layout.internal p ∨ writable b.layout p ∨ p = b.dest

theorem free_apart {l : Layout} {p q : Nat} (hw : writable l p)
    (hf : l.free q) : Apart p q := by
  unfold writable at hw
  unfold Layout.free Layout.power at hf
  unfold Apart
  omega

theorem modified_apart {b : Build} {p q : Nat} (hw : modified b p)
    (hf : b.layout.free q) (hd : b.layout.free b.dest) (ne : q ≠ b.dest) : Apart p q := by
  rcases hw with h | h | rfl
  · exact h.apart hf
  · exact free_apart h hf
  · exact Vm.Execution.aligned_apart hf.1 hd.1 ne

variable {b : Build} {B : Bindings} {O : Output}

theorem Supported.preserve {p : Nat} (h : Supported b B O) (cf : Changes (modified b) s t)
    (hp : b.layout.free p) (hne : p ≠ b.dest) : heap t p = heap s p :=
  cf.word p fun _ hw => modified_apart hw hp h.free_dest hne

theorem Supported.preserve_inputs (h : Supported b B O) (cf : Changes (modified b) s t)
    {m : Memory} (hr : Reads B m s) : Reads B m t := by
  intro p hp
  have hd : b.dest ∉ B.addresses := by
    have hn := h.2.2.1
    simp only [liveCells, List.nodup_cons, List.mem_append, not_or] at hn
    exact hn.2.1.1
  rw [h.preserve cf (h.free_inputs p hp) (by rintro rfl; contradiction), hr p hp]

#assert_axioms one_change [propext, Quot.sound] native []
#assert_axioms many_changes [propext, Quot.sound] native []
#assert_axioms family_changes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Supported.preserve_inputs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

