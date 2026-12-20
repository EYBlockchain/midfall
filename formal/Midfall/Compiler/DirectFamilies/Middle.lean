import Midfall.Compiler.DirectFamilies.Prefix

/-! Execute the actual closed middle region. The symbolic machine sees
distinct variables for the initial accumulator and each power. Their
concrete interpretation comes from the typed gate-prefix postcondition.
Every selector is preserved across all loop iterations and stores. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Source (Body Table)
open YulSemantics (Step FunEnv VEnv ExecStmt ExecStmts)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect)
open Midfall.CheckedGenerator.Fold

variable {b : Build} {B : Bindings} {O : Output} {m : Memory} {y : FrR} {s t : EvmState}
variable {l : Layout} {gs : Gates} {acc : Acc} {read : Slot → FrR}
variable {ws : Vm.Execution.Cells}

theorem fields_ready (h : StateOK l gs read y acc s) (hr : Reads B m s) :
    Vm.Execution.Ready (extend m (acc none) y) s (fields l B) [] := by
  refine ⟨?_, by simp⟩
  intro p x hx
  rcases List.mem_cons.mp hx with head | tail
  · cases head
    exact h.buckets none (by simp [Layout.buckets])
  rcases List.mem_append.mp tail with pow | cell
  · obtain ⟨k, hk, eq⟩ := List.mem_map.mp pow
    cases eq
    exact h.powers k (List.mem_range.mp hk)
  · obtain ⟨q, hq, eq⟩ := List.mem_map.mp cell
    cases eq
    exact hr p hq

theorem current_correct (ok : l.Valid gs) (hw : Writes l ws)
    (h : Vm.Execution.Effects m s t ws) (h₀ : heap s l.state = frWord (start.eval m)) :
    heap t l.state = frWord ((current l ws).eval m) := by
  unfold current
  cases hs : ws.lookup l.state with
  | some x => exact h.written hs
  | none =>
    refine Eq.trans (h.frame ?_) h₀
    intro p x hp
    have hn : l.state ≠ p := by simpa using List.lookup_eq_none_iff.mp hs (p,x) hp
    have wr : writable l p := hw _ hp
    have lt := ok.2.2.1
    unfold writable at wr
    unfold Layout.power at lt
    omega

theorem selector_apart (ok : l.Valid gs) {c : Nat} (hc : some c ∈ l.buckets)
    {p : Nat} (hw : writable l p) : Apart p (l.bucket (some c)) := by
  have hi := List.idxOf_lt_length_of_mem (show c ∈ l.columns by simpa [Layout.buckets] using hc)
  have hs := ok.2.1
  have hp := ok.2.2.1
  unfold Layout.power at hp
  unfold writable at hw
  simp only [Apart, Layout.bucket]
  omega

variable {fuel : Nat} {cs : Table} {fs : Body}
variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Dialect c g)) (V : VEnv (Dialect c g))

theorem family_run (cert : Certificate fuel cs b fs B O ws)
    (hmod : V.get "r" = some (word r))
    (h : StateOK b.layout b.gs (B.input.readAt m) y
      (contribution b.layout b.gs (B.input.readAt m) y) s)
    (hr : Reads B m s) :
    ∃ t, ExecStmts (Dialect c g) funs V s (closedFamilies cs fs) V t .normal ∧
      (∀ i ∈ b.layout.buckets,
        heap t (b.layout.bucket i) = frWord (totals b.gs B O m y i)) ∧
      Changes (modified b) s t := by
  let v := contribution b.layout b.gs (B.input.readAt m) y none
  let ext := extend m v y
  have ok := cert.accepted
  obtain ⟨t, he, effects⟩ := Vm.Execution.run_plain cert.executed funs V ext s hmod
    (fields_ready h hr)
  have cf := family_changes effects cert.writes
  refine ⟨t, he, ?_, cf.mono (fun _ hw => Or.inr (Or.inl hw))⟩
  intro i hi
  cases i with
  | none =>
    have h₀ : heap s b.layout.state = frWord (start.eval ext) := h.buckets none hi
    have h₁ := current_correct ok.layout cert.writes effects h₀
    rw [equivalent_sound cert.same ext] at h₁
    exact h₁.trans (congrArg frWord (expected_eval m y ok.count ok.covers))
  | some col =>
    rw [cf.word _ (fun _ hw => selector_apart ok.layout hi hw), h.buckets _ hi,
      selector_total m y ok.count]

#assert_axioms fields_ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms current_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms family_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

