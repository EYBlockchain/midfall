import Midfall.Compiler.VmExecution.Data

/-!
Byte-accurate execution of memory operations. Symbolic stores are kept
in reverse order. An unaligned MLOAD of a program window is legal only
when all earlier stores in this execution miss all 32 of its bytes.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)

open Midfall.Yul.Word (loadWord_storeWord_same loadWord_storeWord_disjoint)

def Ready (m : Memory) (s : EvmState) (fields : Cells) (fixed : Constants) : Prop :=
  (∀ p t, (p,t) ∈ fields → loadWord s.memory p = frWord (t.eval m)) ∧
  (∀ p w, (p,w) ∈ fixed → loadWord s.memory p = w)

def overlay (m : Memory) (mem : Nat → UInt8) : Cells → Nat → UInt8
  | [] => mem
  | (p,t) :: ws => storeWord (overlay m mem ws) p (frWord (t.eval m))

/-- The watermark may grow. The memory consists precisely of the recorded
    writes, and every other state field is unchanged. -/
structure Effects (m : Memory) (s t : EvmState) (ws : Cells) : Prop where
  state : t = { s with memory := overlay m s.memory ws, activeWords := t.activeWords }
  aligned : ∀ p v, (p,v) ∈ ws → p % 32 = 0 ∧ p+32 ≤ 2^256

variable {m : Memory} {s t : EvmState} {ws : Cells} {p : Nat} {u : Term}

theorem Effects.initial (m : Memory) (s : EvmState) : Effects m s s [] :=
  ⟨rfl, by simp⟩

theorem Effects.memory (h : Effects m s t ws) : t.memory = overlay m s.memory ws :=
  congrArg EvmState.memory h.state

theorem Effects.halted (h : Effects m s t ws) : t.halted = s.halted :=
  by rw [h.state]

theorem Effects.env (h : Effects m s t ws) : t.env = s.env :=
  by rw [h.state]

theorem Effects.touch (h : Effects m s t ws) (p : Nat) :
    Effects m s (touchMemory t p 32) ws := by
  refine ⟨?_, h.aligned⟩
  exact congrArg (fun a : EvmState => {a with activeWords := (touchMemory t p 32).activeWords}) h.state

theorem Effects.store (h : Effects m s t ws) (p : Nat) (u : Term)
    (aligned : p % 32 = 0 ∧ p+32 ≤ 2^256) :
    Effects m s {touchMemory t p 32 with memory := storeWord t.memory p (frWord (u.eval m))}
      ((p,u) :: ws) := by
  refine ⟨?_, ?_⟩
  · exact congrArg (fun a : EvmState => {a with
        activeWords := (touchMemory t p 32).activeWords
        memory := storeWord a.memory p (frWord (u.eval m))}) h.state
  · intro q v hv
    rcases List.mem_cons.mp hv with hd | tl
    · cases hd
      exact aligned
    · exact h.aligned q v tl

theorem lookup_mem {α : Type} {xs : List (Nat × α)} {a : α}
    (h : xs.lookup p = some a) : (p,a) ∈ xs := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem aligned_apart {p q : Nat} (hp : p % 32 = 0) (hq : q % 32 = 0) (hne : p ≠ q) :
    p+32 ≤ q ∨ q+32 ≤ p := by
  have := Nat.mod_add_div p 32
  have := Nat.mod_add_div q 32
  omega

theorem Effects.written (h : Effects m s t ws) (hw : ws.lookup p = some u) :
    loadWord t.memory p = frWord (u.eval m) := by
  have hp := (h.aligned p u (lookup_mem hw)).1
  rw [h.memory]
  obtain ⟨_, ha⟩ := h
  clear * - hp ha hw
  induction ws with
  | nil => contradiction
  | cons kv ws ih =>
    obtain ⟨q,v⟩ := kv
    by_cases he : p = q
    · subst q
      rw [List.lookup_cons_self] at hw
      cases hw
      rw [overlay, loadWord_storeWord_same]
    · have hq := (ha q v (by simp)).1
      rw [overlay, loadWord_storeWord_disjoint _ _ _ _ (aligned_apart hp hq he)]
      simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr he] at hw
      exact ih hw (fun p v hv => ha p v (List.mem_cons_of_mem _ hv))

theorem Effects.frame (h : Effects m s t ws) {p : Nat}
    (apart : ∀ q v, (q,v) ∈ ws → q+32 ≤ p ∨ p+32 ≤ q) :
    loadWord t.memory p = loadWord s.memory p := by
  rw [h.memory]
  clear h
  induction ws with
  | nil => rfl
  | cons kv ws ih =>
    obtain ⟨q,v⟩ := kv
    rw [overlay, loadWord_storeWord_disjoint _ _ _ _ (apart q v (by simp)).symm]
    exact ih (fun a b hb => apart a b (List.mem_cons_of_mem _ hb))

theorem Effects.frameByte (h : Effects m s t ws) {p : Nat}
    (apart : ∀ q v, (q,v) ∈ ws → q+32 ≤ p ∨ p < q) :
    t.memory p = s.memory p := by
  rw [h.memory]
  clear h
  induction ws with
  | nil => rfl
  | cons kv ws ih =>
    obtain ⟨q,v⟩ := kv
    have := apart q v (by simp)
    rw [overlay, storeWord, ite_eq_right (by omega)]
    exact ih (fun a b hb => apart a b (List.mem_cons_of_mem _ hb))

def read (fields : Cells) (fixed : Constants) (ws : Cells) (p : Nat) : Option Value :=
  match ws.lookup p with
  | some u => some (.field u)
  | none =>
    if p % 32 = 0 ∨ ∀ a ∈ ws, a.1+32 ≤ p ∨ p+32 ≤ a.1 then
      match fixed.lookup p with
      | some w => some (.lit w)
      | none => (fields.lookup p).map Value.field
    else none

theorem read_sound {fields : Cells} {fixed : Constants} {v : Value}
    (ready : Ready m s fields fixed) (h : Effects m s t ws)
    (hr : read fields fixed ws p = some v) : loadWord t.memory p = v.eval m := by
  unfold read at hr
  split at hr
  · rename_i u hu
    cases hr
    exact h.written hu
  · rename_i hn
    split at hr
    · rename_i ha
      have apart : ∀ q u, (q,u) ∈ ws → q+32 ≤ p ∨ p+32 ≤ q := by
        intro q u hu
        rcases ha with hp | ha
        · have neq : p ≠ q := by simpa using List.lookup_eq_none_iff.mp hn _ hu
          exact (aligned_apart hp (h.aligned q u hu).1 neq).symm
        · exact ha (q,u) hu
      rw [h.frame apart]
      split at hr
      · rename_i w hw
        cases hr
        exact ready.2 p w (lookup_mem hw)
      · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hr
        exact ready.1 p u (lookup_mem hu)
    · contradiction

#assert_axioms Effects.written [propext, Classical.choice, Quot.sound] native []
#assert_axioms Effects.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Effects.frameByte [propext, Classical.choice, Quot.sound] native []
#assert_axioms read_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
