import Midfall.Compiler.VmExecution.Native
import Midfall.Compiler.VmExecution.Windows
import Midfall.Compiler.DirectFamilies.Compare

/-!
Validate the physical output words and the byte frame for a full QVM
execution. Every write is confined to the quotient scalar or its scratch
area. Every query, the batching challenge and the full deployed VK image
remain live. A selector absent from the generated table has weight zero.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.CheckedGenerator.Direct.Structured (Inputs Bindings Output)
open Midfall.CheckedGenerator.Fold (Bucket Row bucket weighted linearizationFold)
open Midfall.Generator.PlanNew (pn)

def resultSlot (l : Plan) := pn l.memory.quotientEvalMptr
def mainSlot (l : Plan) := l.memory.quotientTmpMptr
def selectorSlot (l : Plan) (k : Nat) := l.memory.selectorAccMptr + 32 * l.sortedSimple.idxOf k

def Free (l : Plan) (p : Nat) : Prop :=
  (p + 32 ≤ resultSlot l ∨ resultSlot l + 32 ≤ p) ∧
  (p + 32 ≤ l.memory.selectorAccMptr ∨ l.memory.quotientStackHi ≤ p)

instance (l : Plan) (p : Nat) : Decidable (Free l p) := by
  unfold Free
  infer_instance

def Safe (l : Plan) (B : Bindings) (ws : Cells) : Prop :=
  vkBase l + l.vk.len ≤ resultSlot l ∧
  resultSlot l + 32 ≤ l.memory.selectorAccMptr ∧
  l.memory.selectorAccMptr + 32 * l.sortedSimple.length ≤ mainSlot l ∧
  mainSlot l + 32 ≤ l.memory.quotientStackMptr ∧
  l.memory.quotientStackMptr ≤ l.memory.quotientStackHi ∧
  l.memory.quotientStackHi ≤ 2^256 ∧
  Free l (ySlot l) ∧ (∀ p ∈ B.addresses, Free l p) ∧
  ∀ w ∈ ws, w.1 = resultSlot l ∨
    l.memory.selectorAccMptr ≤ w.1 ∧ w.1 + 32 ≤ l.memory.quotientStackHi

instance (l : Plan) (B : Bindings) (ws : Cells) : Decidable (Safe l B ws) := by
  unfold Safe
  infer_instance

def Covered (l : Plan) (xs : Stream) : Prop :=
  ∀ e ∈ xs, ∀ k ∈ e.1.toList, k ∈ l.sortedSimple

instance (l : Plan) (xs : Stream) : Decidable (Covered l xs) := by
  unfold Covered
  infer_instance

def matchesAt (ws : Cells) (p : Nat) (v : Term) : Bool :=
  match ws.lookup p with
  | some actual => Direct.Structured.equivalent actual v
  | none => false

def checkResults (l : Plan) (xs : Stream) (ws : Cells) : Bool :=
  let y := witnessY l
  let main := horner none y xs
  matchesAt ws (mainSlot l) main &&
  matchesAt ws (resultSlot l) (.neg main) &&
  l.sortedSimple.all fun k => matchesAt ws (selectorSlot l k) (horner (some k) y xs)

/-- The row list is the actual native identity vector. The memory result
    includes the expected scalar, its unnegated accumulator, and all
    selector coefficients in fixed-column order. -/
structure Delivered (l : Plan) (B : Bindings) (m : Memory) (s t : EvmState)
    (es : List (Row FrR)) : Prop where
  live : Live l B m t
  main : loadWord t.memory (mainSlot l) =
    frWord (bucket none (linearizationFold (m 0 (ySlot l)) es).1)
  expected : loadWord t.memory (resultSlot l) =
    frWord (-bucket none (linearizationFold (m 0 (ySlot l)) es).1)
  selectors : ∀ k ∈ l.sortedSimple, loadWord t.memory (selectorSlot l k) =
    frWord (bucket (some k) (linearizationFold (m 0 (ySlot l)) es).1)
  absent : ∀ k, k ∉ l.sortedSimple →
    bucket (some k) (linearizationFold (m 0 (ySlot l)) es).1 = 0
  frame : ∀ p, Free l p → loadWord t.memory p = loadWord s.memory p
  state : t = {s with memory := t.memory, activeWords := t.activeWords}

variable {l : Plan} {B : Bindings} {m : Memory} {s t : EvmState} {ws : Cells}

theorem Safe.frame (safe : Safe l B ws) (eff : Effects m s t ws) {p : Nat}
    (hp : Free l p) : loadWord t.memory p = loadWord s.memory p := by
  apply eff.frame
  intro q v hq
  have bound := safe.2.2.2.2.2.2.2.2 (q,v) hq
  dsimp only at bound
  unfold Free at hp
  omega

theorem Safe.live (safe : Safe l B ws) (eff : Effects m s t ws) (h : Live l B m s) :
    Live l B m t := by
  constructor
  · intro p hp
    exact (safe.frame eff (safe.2.2.2.2.2.2.2.1 p hp)).trans (h.reads p hp)
  · exact (safe.frame eff safe.2.2.2.2.2.2.1).trans h.y
  · have same : readBytes t.memory (vkBase l) l.vk.len =
        readBytes s.memory (vkBase l) l.vk.len := by
      apply List.map_congr_left
      intro i hi
      have hi' := List.mem_range.mp hi
      apply eff.frameByte
      intro q v hq
      have bound := safe.2.2.2.2.2.2.2.2 (q,v) hq
      dsimp only at bound
      have h1 := safe.1
      have h2 := safe.2.1
      omega
    unfold bytesAt
    rw [same]
    exact h.key

theorem matchesAt_sound (eff : Effects m s t ws) {p : Nat} {v : Term}
    (ok : matchesAt ws p v = true) : loadWord t.memory p = frWord (v.eval m) := by
  unfold matchesAt at ok
  split at ok
  · rename_i actual h
    rw [eff.written h, Direct.Structured.equivalent_sound ok m]
  · contradiction

theorem deliver {xs : Stream} (h : Live l B m s) (safe : Safe l B ws)
    (coverage : Covered l xs) (out : checkResults l xs ws = true) (eff : Effects m s t ws) :
    Delivered l B m s t (specialize m xs) := by
  simp only [checkResults, Bool.and_eq_true, List.all_eq_true] at out
  obtain ⟨⟨main, result⟩, sels⟩ := out
  constructor
  · exact safe.live eff h
  · rw [matchesAt_sound eff main, horner_eval]
    rfl
  · rw [matchesAt_sound eff result, Term.eval, horner_eval]
    rfl
  · intro k hk
    rw [matchesAt_sound eff (sels k hk), horner_eval]
    rfl
  · intro k hk
    apply missing_bucket
    intro e he hcol
    exact hk (coverage e he k (by simp [hcol]))
  · exact fun _ hp => safe.frame eff hp
  · rw [eff.memory]
    exact eff.state

#assert_axioms Safe.live [propext, Classical.choice, Quot.sound] native []
#assert_axioms matchesAt_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms deliver [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
