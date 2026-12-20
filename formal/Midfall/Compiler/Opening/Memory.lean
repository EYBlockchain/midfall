import Midfall.Compiler.VmExecution.Run
import Midfall.Halo2.Exec.Kzg.GSMul
import Midfall.LoweringV3.PcsRows

/-!
Symbolic word and group-point cells for the closed PCS code. Updating one
interval forgets all intersecting cells. A scalar scratch write therefore
cannot accidentally leave a 128-byte point or a VK slice marked as live.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (Value Locals bindings modulus restore get update)

abbrev Point := List (Nat × Term)

/-- An interpretation of source slots. The group is multiplicative. -/
structure Inputs (G : Type) where
  codec : G1Codec G
  scalar : Memory
  point : Nat → G

def scaled (a : Term) (v : Point) : Point :=
  v.map (fun e => (e.1, Vm.Execution.times a e.2))

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]

def sumPoint (ι : Inputs G) : Point → G
  | [] => 1
  | (i,a) :: xs => gsmul (a.eval ι.scalar) (ι.point i) * sumPoint ι xs

theorem sumPoint_append (ι : Inputs G) (xs ys : Point) :
    sumPoint ι (xs ++ ys) = sumPoint ι xs * sumPoint ι ys := by
  induction xs with
  | nil => simp [sumPoint]
  | cons e xs ih =>
    obtain ⟨i,a⟩ := e
    simp only [List.cons_append, sumPoint, ih, mul_assoc]

theorem sumPoint_scaled (ι : Inputs G) (a : Term) (xs : Point) :
    sumPoint ι (scaled a xs) = gsmul (a.eval ι.scalar) (sumPoint ι xs) := by
  induction xs with
  | nil => exact (gsmul_one_pt _).symm
  | cons e xs ih =>
    obtain ⟨i,b⟩ := e
    rw [sumPoint, gsmul_mul, ← ih]
    simp only [scaled, List.map_cons, sumPoint, Vm.Execution.times_eval, gsmul_mul_gsmul]

def unitPoint (i : Nat) : Point := [(i,.lit 1)]

@[simp] theorem sumPoint_unit (ι : Inputs G) (i : Nat) :
    sumPoint ι (unitPoint i) = ι.point i := by
  simp [unitPoint, sumPoint, Term.eval, gsmul_one]

inductive Cell where
  | word (w : Value)
  | point (v : Point)
  | keep (len : Nat)

abbrev Heap := List (Nat × Cell)

def Cell.bytes : Cell → Nat
  | .word _ => 32
  | .point _ => 128
  | .keep n => n

def Cell.Holds (ι : Inputs G) (s t : EvmState) (p : Nat) : Cell → Prop
  | .word w => loadWord t.memory p = w.eval ι.scalar
  | .point v => bytesAt t p 128 = ι.codec.toEip (sumPoint ι v)
  | .keep n => bytesAt t p n = bytesAt s p n

def forget (h : Heap) (p n : Nat) : Heap :=
  h.filter (fun e => decide (e.1 + e.2.bytes ≤ p ∨ p + n ≤ e.1))

def insert (h : Heap) (p : Nat) (c : Cell) : Heap :=
  (p,c) :: forget h p c.bytes

def load (h : Heap) (p : Nat) : Option Value :=
  match h.lookup p with
  | some (.word w) => some w
  | _ => none

def pointAt (h : Heap) (p : Nat) : Option Point :=
  match h.lookup p with
  | some (.point v) => some v
  | _ => none

/-- Only the caller's memory and its active-word watermark can change locally.
External reads may additionally set the return-data buffer. -/
structure Frame (s t : EvmState) : Prop where
  world : Yul.Bridge.WorldEq s t
  env : t.env = s.env
  halted : t.halted = s.halted

structure Ready (ι : Inputs G) (s t : EvmState) (h : Heap) : Prop extends Frame s t where
  live : ∀ p c, (p,c) ∈ h → c.Holds ι s t p

def Outside (s t : EvmState) (p n : Nat) : Prop :=
  ∀ i, i < p ∨ p+n ≤ i → t.memory i = s.memory i

variable {ι : Inputs G} {s t u : EvmState} {h : Heap} {p n : Nat}

theorem Frame.refl (s : EvmState) : Frame s s := ⟨Yul.Bridge.WorldEq.refl s, rfl, rfl⟩

theorem Frame.trans (hs : Frame s t) (ht : Frame t u) : Frame s u :=
  ⟨hs.world.trans ht.world, ht.env.trans hs.env, ht.halted.trans hs.halted⟩

theorem Outside.bytes (hout : Outside t u p n) {q k : Nat} (hd : q+k ≤ p ∨ p+n ≤ q) :
    bytesAt u q k = bytesAt t q k := by
  unfold bytesAt readBytes
  congr 2
  exact List.map_congr_left fun i hi => hout (q+i) (by have := List.mem_range.mp hi; omega)

theorem Ready.touch (hr : Ready ι s t h) (p : Nat) :
    Ready ι s (touchMemory t p 32) h := by
  refine ⟨⟨hr.world, hr.env, hr.halted⟩, ?_⟩
  intro q c hc
  cases c <;> exact hr.live _ _ hc

theorem Ready.load {w : Value} (hr : Ready ι s t h) (hw : Opening.load h p = some w) :
    loadWord t.memory p = w.eval ι.scalar := by
  unfold Opening.load at hw
  split at hw
  · cases hw
    exact hr.live _ _ (Vm.Execution.lookup_mem ‹_›)
  · contradiction

theorem Ready.point {v : Point} (hr : Ready ι s t h) (hv : pointAt h p = some v) :
    bytesAt t p 128 = ι.codec.toEip (sumPoint ι v) := by
  unfold pointAt at hv
  split at hv
  · cases hv
    exact hr.live _ _ (Vm.Execution.lookup_mem ‹_›)
  · contradiction

theorem Ready.forget (hr : Ready ι s t h) (hf : Frame t u) (hout : Outside t u p n) :
    Ready ι s u (Opening.forget h p n) := by
  refine ⟨hr.toFrame.trans hf, ?_⟩
  intro q c hm
  obtain ⟨hmem, hd⟩ := List.mem_filter.mp hm
  have ha : q+c.bytes ≤ p ∨ p+n ≤ q := of_decide_eq_true hd
  have hl := hr.live _ _ hmem
  cases c with
  | word w =>
    change q+32 ≤ p ∨ p+n ≤ q at ha
    exact (Midfall.Yul.Word.loadWord_congr _ _ _
      (fun i hi => hout (q+i) (by omega))).trans hl
  | point v => exact (hout.bytes ha).trans hl
  | keep k => exact (hout.bytes ha).trans hl

theorem Ready.insert (hr : Ready ι s t h) (hf : Frame t u) (c : Cell)
    (hout : Outside t u p c.bytes) (hl : c.Holds ι s u p) :
    Ready ι s u (Opening.insert h p c) := by
  have hp := hr.forget hf hout
  refine ⟨hp.toFrame, ?_⟩
  intro q v hm
  obtain he | hm := List.mem_cons.mp hm
  · cases he
    exact hl
  · exact hp.live _ _ hm

def store (t : EvmState) (p : Nat) (w : U256) : EvmState :=
  { touchMemory t p 32 with memory := storeWord t.memory p w }

theorem Ready.store (hr : Ready ι s t h) (p : Nat) (w : Value) :
    Ready ι s (Opening.store t p (w.eval ι.scalar)) (Opening.insert h p (.word w)) := by
  refine hr.insert ?_ _ ?_ ?_
  · exact ⟨Yul.Bridge.WorldEq.refl t, rfl, rfl⟩
  · intro i hi
    change i < p ∨ p+32 ≤ i at hi
    exact ite_eq_right (show ¬(p ≤ i ∧ i < p + 32) by omega)
  · exact Midfall.Yul.Word.loadWord_storeWord_same _ _ _

def copy (t : EvmState) (dst src : Nat) : EvmState :=
  { touchMemory2 t dst 128 src 128 with memory := copyWithin t.memory dst src 128 }

theorem copy_read (t : EvmState) (dst src : Nat) :
    bytesAt (copy t dst src) dst 128 = bytesAt t src 128 := by
  unfold bytesAt readBytes
  congr 2
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  dsimp only [copy, copyWithin]
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem Ready.copy (hr : Ready ι s t h) {src : Nat} {v : Point}
    (hv : pointAt h src = some v) (dst : Nat) :
    Ready ι s (Opening.copy t dst src) (Opening.insert h dst (.point v)) := by
  refine hr.insert ?_ _ ?_ ?_
  · exact ⟨Yul.Bridge.WorldEq.refl t, rfl, rfl⟩
  · intro i hi
    change i < dst ∨ dst+128 ≤ i at hi
    exact ite_eq_right (show ¬(dst ≤ i ∧ i < dst + 128) by omega)
  · exact (copy_read _ _ _).trans (hr.point hv)

#assert_axioms Ready.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ready.copy [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
