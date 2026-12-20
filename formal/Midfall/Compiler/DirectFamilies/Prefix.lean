import Midfall.Compiler.DirectFamilies.Frame

/-! Strengthen the typed Direct prefix and final write with a byte frame.
Power initialisation and every gate contribution reuse the existing
Direct state invariant. The extra frame covers non-gate openings needed
by the three structured families too. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr FunEnv VEnv ExecStmt ExecStmts)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect)
open Midfall.CheckedGenerator.Fold

def Constants (b : Build) (s : EvmState) : Prop :=
  ∀ i w, (table b.gs)[i]? = some w → heap s (b.layout.constPtr i) = w.value

structure Setup (b : Build) (B : Bindings) (m : Memory) (y : FrR) (s : EvmState) : Prop where
  inputs : Reads B m s
  challenge : heap s b.yp = frWord y
  constants : Constants b s

variable {b : Build} {B : Bindings} {O : Output} {m : Memory} {y : FrR} {s t : EvmState}

theorem Setup.ready (h : Setup b B m y s) (ok : Supported b B O) :
    Ready b.layout b.gs (heap s) (B.input.readAt m) := by
  refine ⟨?_, h.constants⟩
  intro g hg slot hs
  obtain ⟨hp, he⟩ := ok.2.2.2.2.1 g hg slot hs
  rw [Inputs.readAt, he]
  exact h.inputs _ hp

theorem Setup.after (h : Setup b B m y s) (eq : t = {s with activeWords := t.activeWords}) :
    Setup b B m y t := by
  rw [eq]
  exact ⟨h.inputs, h.challenge, h.constants⟩

theorem Setup.preserved (h : Setup b B m y s) (ok : Supported b B O)
    (cf : Changes (modified b) s t) : Setup b B m y t := by
  have hd := ok.2.2.1
  simp only [liveCells, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hd
  refine ⟨ok.preserve_inputs cf h.inputs, ?_, ?_⟩
  · rw [ok.preserve cf ok.free_y hd.1.1, h.challenge]
  · intro i w hw
    have hi : i < (pool b.gs).length := by
      rw [← table_length]
      exact (List.getElem?_eq_some_iff.mp hw).choose
    have hm : b.layout.constPtr i ∈ (List.range (pool b.gs).length).map b.layout.constPtr :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have hf := ok.2.2.2.1 (b.layout.constPtr i) (by simp [liveCells, hm])
    rw [ok.preserve cf hf (fun he => hd.2.1.2 (he ▸ hm)), h.constants i w hw]

private theorem powers_internal (l : Layout) (yp n : Nat) (hn : n ≤ l.count) :
    ∀ w ∈ Direct.chain l yp n, l.internal w.dst := by
  induction n with
  | zero => simp [Direct.chain]
  | succ n ih =>
    rw [Direct.chain, List.forall_mem_append]
    refine ⟨ih (by omega), ?_⟩
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact Layout.power_internal hn

private theorem gates_internal (l : Layout) (gs : Gates) (k : Nat) (xs : Gates)
    (h : ∀ g ∈ xs, g.1 ∈ l.buckets) :
    ∀ w ∈ gateWrites l gs k xs, l.internal w.dst := by
  induction xs with
  | nil => simp [gateWrites]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [gateWrites, List.forall_mem_cons]
    exact ⟨Layout.bucket_internal h.1, ih h.2⟩

theorem prefix_internal (ok : Supported b B O) :
    ∀ w ∈ gatePrefix b.layout b.gs b.yp, b.layout.internal w.dst := by
  simp only [gatePrefix, initializeAt, List.forall_mem_append]
  refine ⟨⟨⟨?_, ?_⟩, powers_internal _ _ _ le_rfl⟩, gates_internal _ _ _ _ ok.layout.2.2.2.2.2.2⟩
  · intro w hw
    obtain ⟨bucket, hb, rfl⟩ := List.mem_map.mp hw
    exact Layout.bucket_internal hb
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact prime_internal _

theorem prefix_state (ok : Supported b B O) (h : Setup b B m y s) :
    StateOK b.layout b.gs (B.input.readAt m) y
      (contribution b.layout b.gs (B.input.readAt m) y)
      (run (gatePrefix b.layout b.gs b.yp) s) := by
  rw [gatePrefix, run_append]
  have initial := initialized ok.layout ok.free_y (h.ready ok) h.challenge
  have le := ok.layout.2.2.2.2.1
  have result := initial.gates ok.layout (b.layout.count - b.gs.length) b.gs
    (by omega) (fun _ hg => hg)
  have eq : contribution b.layout b.gs (B.input.readAt m) y =
      gateResult (fun _ => 0) (B.input.readAt m) y (b.layout.count - b.gs.length) b.gs := by
    funext c
    rw [contribution, gateResult, (reference _ _ _).1, zero_add]
  rwa [eq]

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Dialect c g)) (V : VEnv (Dialect c g))

theorem prefix_run (ok : Supported b B O) (h : Setup b B m y s) :
    ∃ t, ExecStmts (Dialect c g) funs V s ((gatePrefix b.layout b.gs b.yp).map Write.emit)
        V t .normal ∧
      StateOK b.layout b.gs (B.input.readAt m) y
        (contribution b.layout b.gs (B.input.readAt m) y) t ∧
      Changes (modified b) s t ∧ Reads B m t := by
  have cf : Changes b.layout.internal s (run (gatePrefix b.layout b.gs b.yp) s) :=
    many_changes _ _ fun w hw => ⟨prefix_internal ok w hw, ok.layout.within (prefix_internal ok w hw)⟩
  refine ⟨_, run_correct funs V _ _, prefix_state ok h,
    cf.mono (fun _ hw => Or.inl hw), ?_⟩
  intro p hp
  rw [cf.word p (fun _ hw => hw.apart (ok.free_inputs p hp)), h.inputs p hp]

theorem final_run (ok : Supported b B O) (acc : Acc)
    (h : ∀ i ∈ b.layout.buckets, heap s (b.layout.bucket i) = frWord (acc i)) :
    ∃ t, ExecStmt (Dialect c g) funs V s (finalWrite b.layout b.dest).emit V t .normal ∧
      heap t b.dest = frWord (-acc none) ∧
      (∀ i ∈ b.layout.buckets, heap t (b.layout.bucket i) = frWord (acc i)) ∧
      Changes (modified b) s t := by
  let w := finalWrite b.layout b.dest
  have hp : w.dst < 2^256 := by
    have := ok.free_dest.2.1
    change b.dest < _
    omega
  have cf : Changes (modified b) s (w.apply s) :=
    one_change w s (Or.inr (Or.inr rfl)) hp
  have hnone : none ∈ b.layout.buckets := by simp [Layout.buckets]
  have hs : heap s b.layout.state = frWord (acc none) := h none hnone
  have hn : (word b.layout.state).toNat = b.layout.state :=
    (BitVec.toNat_ofNat _ _).trans
      (Nat.mod_eq_of_lt (ok.layout.within (Layout.bucket_internal hnone)))
  refine ⟨_, w.exec funs V s, ?_, ?_, cf⟩
  · refine (w.stored s hp).trans ?_
    simp only [w, finalWrite, Tree.eval, hn, hs, neg_word]
  · intro i hi
    exact (w.frame s hp _ (Or.symm ((Layout.bucket_internal hi).apart ok.free_dest))).trans (h i hi)

#assert_axioms Setup.preserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms prefix_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms final_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

