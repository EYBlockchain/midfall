import Midfall.Gen.Plan.Quotient.Program
import Midfall.Proofs.Quotient.Affine

/-!
# Midfall.Proofs.Quotient.Machine: the interpreter's instructions on scalars

## Purpose
The compiler's theorems are about field elements; the interpreter works on words of memory. Between
them stands the machine of this file: a stack of scalars, the accumulators, and one step for every
instruction the compiler can emit and does not refuse, also for those that the interpreter's type
`QInstr` does not have. The compiler is proved against this machine, once, in `Fuse.lean`,
`Compact.lean` and `Program.lean`. That the interpreter does the same on words is one lemma with one
case per instruction (`Run.lean`): this is the only place that changes when the interpreter gets a
new instruction. Layer: algebra (SPEC §3), for the compiler (§7.4).

## Main definitions
* `Accs`, `Accs.fold`: the accumulators, and an identity's value added to them.
* `St`, `Machine`: the state; what a program reads.
* `Machine.value`, `Machine.consume`, `Machine.step`, `Machine.run`: the instructions.
* `Operands`, `CInstr.Ok`: the static conditions on an instruction's operands.
* `CInstr.meant`: the instructions with a step; the compiler refuses the others.
* `Moves`: what an emitter does. The form in which every lemma about emitted code is stated.

## Main statements
* `run_append`, `Machine.step_depth`: the run of two pieces; a step changes the depth as `stepDepth`
  says.
* `Moves.seq`, `Moves.one`: one piece after another; one instruction.
* `Moves.const`: a constant that is put in the table.

## Proof strategy
Unfolding. `Moves` asks its property for every table that extends the emitter's, because tables only
grow: the properties of two pieces then hold for the final table.

## Assumptions
None.

## References
SPEC §7.4; `Midfall/Gen/Plan/Quotient/Instr.lean` (`CInstr`, `Effect`),
`Midfall/Proofs/Algebra/Meaning/Quotient/Run.lean` (`Qvm.step`). The machine agrees with the one of
the test `test/corpus/QuotientValues.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics.EVM (U256)
open Midfall.Halo2 (frWord natCast_frWord_toNat)
open Midfall.Ir.Qvm Midfall.Gen.Quotient

/-! ### The accumulators -/

/-- **The accumulators**: the main one, and one bucket for each simple selector. -/
@[ext] structure Accs (p : ℕ) where
  /-- The main accumulator. -/
  main : Fr p
  /-- The buckets, by number. -/
  bucket : Nat → Fr p

/-- **An identity's value is added**: the main accumulator advances by one power of `y`; the value
    goes to the main accumulator, or to its bucket after that has advanced by `gap` powers. -/
def Accs.fold {p : ℕ} (y : Fr p) (t : Target) (gap : Option Nat) (x : Fr p) (A : Accs p) : Accs p :=
  match t with
  | .main => ⟨A.main * y + x, A.bucket⟩
  | .sel s =>
    ⟨A.main * y, fun s' => if s' = s then A.bucket s * y ^ gap.getD 0 + x else A.bucket s'⟩

/-! ### The machine -/

/-- **The state**: the stack, the top first, and the accumulators. -/
structure St (p : ℕ) where
  /-- The stack. -/
  stack : List (Fr p)
  /-- The accumulators. -/
  accs : Accs p

/-- **What a program reads**: the constant table, the memory words as scalars, the batching
    challenge; and what the native calls do, a parameter. -/
structure Machine (p : ℕ) where
  /-- The constant table. -/
  table : List U256
  /-- The value of a memory operand. -/
  mem : QMem → Fr p
  /-- The batching challenge. -/
  y : Fr p
  /-- The effect of a native call on the accumulators. -/
  nat : NK → Accs p → Accs p

section
variable {p : ℕ} (M : Machine p)

/-- Constant number `c`, as a scalar. -/
def Machine.const (c : Nat) : Fr p := ((M.table.getD c 0).toNat : Fr p)

/-- The linear combination that a list of (position, key) stands for. -/
def Machine.terms {κ : Type} (ts : List (Nat × κ)) : Lin p κ := ts.map fun t => (M.const t.1, t.2)

/-- The value of `modarith7`. The group of products of two vectors is left out: it is empty in every
    program the compiler returns. -/
def Machine.ma7 (m : MA7) : Fr p :=
  m.cond.elim 1 (wordV M.mem) * (m.seed.elim 0 M.const +
    (m.lin.map fun b => linDen (wordV M.mem) (M.terms b)).sum +
    (m.rows.map fun r => wordV M.mem r.1 * linDen (wordV M.mem) (M.terms r.2)).sum +
    linDen (wordV M.mem) (M.terms m.mems) + linDen (prodV M.mem) (M.terms m.prods))

/-- **The value an instruction puts on the stack**, when the top is `b` and the word below it is
    `a`. Zero for the instructions the compiler refuses. -/
def Machine.value (a b : Fr p) : CInstr → Fr p
  | .base (.pushMem q) => wordV M.mem q
  | .base .add => a + b
  | .base .neg => -b
  | .base (.mulConstU8 c) => b * M.const c
  | .base (.addMemU16 q) => b + wordV M.mem q
  | .base (.mulMemU16 q) => b * wordV M.mem q
  | .base (.modarith7 m) => M.ma7 m
  | .base .mul => a * b
  | .base (.pushConstU8 c) => M.const c
  | .base (.addConstU8 c) => b + M.const c
  | .addProdConst l r c => b + prodV M.mem (l, r) * M.const c
  | .base (.addConstMem q c) => b + wordV M.mem q * M.const c
  | .base (.addProd l r) => b + prodV M.mem (l, r)
  | .base (.runProdConst ts) =>
      b + (ts.map fun t => prodV M.mem (t.1, t.2.1) * M.const t.2.2).sum
  | .base (.lin7 ts) => linDen (wordV M.mem) (M.terms ts)
  | _ => 0

/-- What an instruction does to the accumulators, when it consumes the value `x`. -/
def Machine.consume (x : Fr p) (A : Accs p) : CInstr → Accs p
  | .foldMain => A.fold M.y .main none x
  | .base (.foldSelector s g) => A.fold M.y (.sel s) (some g) x
  | .base (.native n) => M.nat n A
  | _ => A

/-- **One instruction**; none when the stack does not allow it. -/
def Machine.step (s : St p) (i : CInstr) : Option (St p) :=
  match i.effect, s.stack with
  | .push, l => some ⟨M.value 0 0 i :: l, s.accs⟩
  | .binary, b :: a :: l => some ⟨M.value a b i :: l, s.accs⟩
  | .inPlace, b :: l => some ⟨M.value 0 b i :: l, s.accs⟩
  | .fold, [b] => some ⟨[], M.consume b s.accs i⟩
  | .native, [] => some ⟨[], M.consume 0 s.accs i⟩
  | _, _ => none

/-- **A program**: one instruction after the other. -/
def Machine.run (s : St p) (code : List CInstr) : Option (St p) := code.foldlM M.step s

/-- The run of one instruction and the rest. -/
theorem run_cons (s : St p) (i : CInstr) (code : List CInstr) :
    M.run s (i :: code) = (M.step s i).bind fun s' => M.run s' code := by
  simp only [Machine.run, List.foldlM_cons, Option.bind_eq_bind]

/-- The run of two pieces. -/
theorem run_append (s : St p) (c d : List CInstr) :
    M.run s (c ++ d) = (M.run s c).bind fun s' => M.run s' d := by
  simp only [Machine.run, List.foldlM_append, Option.bind_eq_bind]

/-- The depth of the stack changes as `stepDepth` says. -/
theorem Machine.step_depth {s s' : St p} {i : CInstr} (h : M.step s i = some s') :
    stepDepth s.stack.length i = some s'.stack.length := by
  obtain ⟨l, A⟩ := s
  unfold Machine.step at h
  unfold stepDepth
  split at h <;> cases h <;> simp_all

/-! ### Static conditions -/

/-- **What operands may be**: a position in the constant table, the address of a word, the bucket
    and gap of `fold_selector`, a native call. -/
structure Operands where
  /-- A position in the constant table. -/
  const : Nat → Prop
  /-- The two-byte address of a word. -/
  addr : Nat → Prop
  /-- A bucket and a gap. -/
  fold : Nat → Nat → Prop
  /-- A native call. -/
  native : NK → Prop

variable (O : Operands)

/-- A scaled word. -/
def Operands.term (t : Nat × Nat) : Prop := O.const t.1 ∧ O.addr t.2

/-- A scaled product of two words, constant first. -/
def Operands.prod (t : Nat × (Nat × Nat)) : Prop := O.const t.1 ∧ O.addr t.2.1 ∧ O.addr t.2.2

/-- The operands of `modarith7` (`MA7.ok` for any set of operands). -/
structure MA7Ok (m : MA7) : Prop where
  /-- The condition word. -/
  cond : ∀ q ∈ m.cond, O.addr q
  /-- The constant. -/
  seed : ∀ c ∈ m.seed, O.const c
  /-- The counts fit one byte. -/
  counts : m.lin.length < 256 ∧ m.rows.length < 256 ∧ m.mems.length < 256 ∧ m.prods.length < 256
  /-- The linear blocks. -/
  lin : ∀ b ∈ m.lin, b.length = 7 ∧ ∀ t ∈ b, O.term t
  /-- The rows. -/
  rows : ∀ r ∈ m.rows, O.addr r.1 ∧ r.2.length = 7 ∧ ∀ t ∈ r.2, O.term t
  /-- The scaled words. -/
  mems : ∀ t ∈ m.mems, O.term t
  /-- The scaled products. -/
  prods : ∀ t ∈ m.prods, O.prod t

/-- **An instruction's operands are in range.** The stack is not looked at: `Machine.step` and
    `stepDepth` do that. -/
def _root_.Midfall.Gen.Quotient.CInstr.Ok : CInstr → Prop
  | .base (.pushMem q) | .base (.addMemU16 q) | .base (.mulMemU16 q) => O.addr q
  | .base (.pushConstU8 c) | .base (.addConstU8 c) | .base (.mulConstU8 c) => O.const c
  | .base (.modarith7 m) => MA7Ok O m
  | .base (.foldSelector s g) => O.fold s g
  | .base (.native n) => O.native n
  | .addProdConst l r c => O.prod (c, l, r)
  | .base (.addConstMem q c) => O.term (c, q)
  | .base (.addProd l r) => O.addr l ∧ O.addr r
  | .base (.runProdConst ts) => ts.length < 65536 ∧ ∀ t ∈ ts, O.prod (t.2.2, t.1, t.2.1)
  | .base (.lin7 ts) => ts.length = 7 ∧ ∀ t ∈ ts, O.term t
  | _ => True

/-- **The compiler does not refuse the instruction**, or it is an `addProdConst`, which the
    compaction may still put into a run. -/
def _root_.Midfall.Gen.Quotient.CInstr.meant (i : CInstr) : Bool :=
  (refusal i).isNone || (asProd i).isSome

/-! ### What an emitter does -/

/-- **The emitter's code takes the machine from the state `s` to `s'`.** Whenever it succeeds from a
    table `T`, and no instruction of its code is refused: the table it returns extends `T`; and if
    the machine's table starts with the returned one, every operand is in range and the run from `s`
    ends in `s'`. -/
def Moves (E : CEmitter) (s s' : St p) : Prop :=
  ∀ ⦃T T' : List U256⦄ ⦃code : List CInstr⦄, E T = .ok (code, T') → (∀ i ∈ code, i.meant = true) →
    T <+: T' ∧ (T' <+: M.table → (∀ i ∈ code, i.Ok O) ∧ M.run s code = some s')

variable {M O}

/-- **One piece after another.** -/
theorem Moves.seq {E F : CEmitter} {s s' s'' : St p} (h : Moves M O E s s')
    (h' : Moves M O F s' s'') :
    Moves M O (seqC E F) s s'' := by
  intro T T' code e hm
  obtain ⟨⟨c, T1⟩, h1, e⟩ := bind_ok e
  obtain ⟨⟨d, T2⟩, h2, e⟩ := bind_ok e
  cases e
  simp only [List.mem_append] at hm
  obtain ⟨p1, q1⟩ := h h1 fun i hi => hm i (.inl hi)
  obtain ⟨p2, q2⟩ := h' h2 fun i hi => hm i (.inr hi)
  refine ⟨p1.trans p2, fun ht => ?_⟩
  obtain ⟨o1, r1⟩ := q1 (p2.trans ht)
  obtain ⟨o2, r2⟩ := q2 ht
  refine ⟨fun i hi => (List.mem_append.1 hi).elim (o1 i) (o2 i), ?_⟩
  rw [run_append, r1]; exact r2

/-- **One instruction, which needs no new constant.** -/
theorem Moves.one {i : CInstr} {s s' : St p} (ho : i.meant = true → i.Ok O)
    (hs : i.meant = true → M.step s i = some s') : Moves M O (oneC i) s s' := by
  intro T T' code e hm
  cases e
  have hm := hm i (List.mem_singleton_self i)
  refine ⟨List.prefix_rfl, fun _ => ⟨by simpa using ho hm, ?_⟩⟩
  rw [run_cons, hs hm]; rfl

/-- Nothing has to be shown for an instruction the compiler refuses. -/
theorem Moves.refused {i : CInstr} {s s' : St p} (h : i.meant = false) : Moves M O (oneC i) s s' :=
  Moves.one (fun hm => by simp [h] at hm) fun hm => by simp [h] at hm

/-- **A slot holds its constant, and slots only grow**: the new table has `w` at the slot, and the
    old table is a prefix of it, so a slot handed out before keeps its value. -/
theorem slot_correct {T T' : List U256} {w : U256} {c : Nat} (h : slot T w = .ok (c, T')) :
    T'[c]? = some w ∧ T <+: T' := by
  unfold slot at h
  split at h
  · next i hi =>
    cases h
    obtain ⟨hl, he, -⟩ := List.idxOf?_eq_some_iff.mp hi
    exact ⟨by simp [hl, he], List.prefix_rfl⟩
  · split at h
    · cases h; exact ⟨by simp, List.prefix_append _ _⟩
    · cases h

end

/-- The conditions on constants of a machine: a one-byte position in its table, with the word of a
    scalar. -/
def Slot8 {p : ℕ} (M : Machine p) (c : Nat) : Prop :=
  c ≤ 255 ∧ M.table[c]? = some (frWord (M.const c))

section
variable {p : ℕ} [Fact (Nat.Prime p)] {M : Machine p} {O : Operands}

/-- A position of the compiler's table, read in the machine's table. -/
theorem const_of_slot (hp : p < 2 ^ 256) {T T' : List U256} {x : Fr p} {c : Nat}
    (h : slot T (frWord x) = .ok (c, T')) (ht : T' <+: M.table) :
    M.const c = x ∧ M.table[c]? = some (frWord (M.const c)) := by
  obtain ⟨hc, -⟩ := slot_correct h
  obtain ⟨R, hR⟩ := ht
  have hc : M.table[c]? = some (frWord x) := by
    rw [← hR, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hc).1, hc]
  have e : M.const c = x := by
    rw [Machine.const, List.getD_eq_getElem?_getD, hc]
    exact natCast_frWord_toNat hp x
  exact ⟨e, by rw [e, hc]⟩

/-- **One instruction with a new constant**: `f c` is the instruction for position `c`. -/
theorem Moves.const (hp : p < 2 ^ 256) (hO : ∀ c, Slot8 M c → O.const c) {x : Fr p}
    {f : Nat → CInstr} {s s' : St p} (h8 : ∀ c, (f c).meant = true → c ≤ 255)
    (ho : ∀ c, c ≤ 255 → O.const c → (f c).Ok O)
    (hs : ∀ c, c ≤ 255 → M.const c = x → M.step s (f c) = some s') :
    Moves M O (fun T => do let (c, T) ← liftQ (slot T (frWord x)); .ok ([f c], T)) s s' := by
  intro T T' code e hm
  obtain ⟨⟨c, T1⟩, h1, e⟩ := bind_ok e
  cases e
  have h1 : slot T (frWord x) = .ok (c, T') := by
    unfold liftQ Except.mapError at h1
    split at h1 <;> cases h1
    assumption
  have h8 := h8 c (hm _ (List.mem_singleton_self _))
  refine ⟨(slot_correct h1).2, fun ht => ?_⟩
  obtain ⟨hc, hl⟩ := const_of_slot hp h1 ht
  refine ⟨by simpa using ho c h8 (hO c ⟨h8, hl⟩), ?_⟩
  rw [run_cons, hs c h8 hc]; rfl

end

end Midfall.Proofs.Quotient
