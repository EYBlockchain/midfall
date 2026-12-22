import Midfall.Proofs.Algebra.Meaning.Quotient.Run
import Midfall.Proofs.Algebra.Word.ModR
import Midfall.Proofs.Quotient.Machine

/-!
# Midfall.Proofs.Quotient.Run: the interpreter's run is the machine's run

## Purpose
The link between the machine on scalars (`Machine.lean`), for which the compiler is proved, and the
reference interpreter `Qvm.run`, which the generated code is proved to follow (`loop_sem`): a run of
the machine is a run of the interpreter, on the words of the scalars. **This is the only file that
looks at the meaning of the interpreter's instructions**: a new instruction in `QInstr` needs one
case in `step_sim`. Layer: algebra (SPEC §3), for the compiler (§7.4).

## Main definitions
* `Scratch`: the slots that the interpreter and the native calls keep.
* `HoldsAccs`, `Spilled`: the accumulators and the spilled stack are in memory.
* `Adds`: a native call does to the memory what `g` does to the accumulators.
* `Linked`: the machine reads what the memory holds.
* `Sim`: a state of the interpreter shows a state of the machine.

## Main statements
* `mulmod_fr`, `addmod_fr`, `neg_fr`: the interpreter's arithmetic is the field's, on words.
* `ma7_word`: the value of `modarith7`.
* `step_sim`: one instruction. `run_sim_at`: the first instructions of a program. `run_sim`: a
  program.

## Proof strategy
Each word operation is compared with the field operation as numbers below `r`; it takes any words,
so only the words that are pushed must be canonical. `step_sim` has one case per instruction; the
pushes share `sim_push`, the changes in place `sim_top`.

## Assumptions
What the native calls do is the field `native` of `Linked`.

## References
SPEC §7.4; `Midfall/Proofs/Algebra/Meaning/Quotient/Run.lean` (`Qvm.step`, `Qvm.run`),
`Ma7Sem.lean` (`ma7Val`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics.EVM hiding Layout
open Midfall.Halo2 Midfall.Ir Midfall.Ir.Qvm Midfall.Gen.Quotient Midfall.Proofs.Algebra
open Midfall.Proofs.Algebra.Qvm

variable {p : ℕ} [Fact (Nat.Prime p)]

/-! ### The interpreter's arithmetic is the field's -/

omit [Fact (Nat.Prime p)] in
/-- A scalar fits a word. -/
theorem lt_word (hp : p = frMod) : p < 2 ^ 256 := by rw [hp]; decide

/-- `mulmod` by `r` is the product in the field, for any two words. -/
theorem mulmod_fr (hp : p = frMod) (a b : U256) :
    Op3.mulmod.eval a b rW = frWord ((a.toNat : Fr p) * (b.toNat : Fr p)) := by
  apply BitVec.eq_of_toNat_eq
  rw [mulmod_r, frWord_toNat (lt_word hp), ← Nat.cast_mul, ZMod.val_natCast, hp]

/-- `addmod` by `r` is the sum in the field, for any two words. -/
theorem addmod_fr (hp : p = frMod) (a b : U256) :
    Op3.addmod.eval a b rW = frWord ((a.toNat : Fr p) + (b.toNat : Fr p)) := by
  apply BitVec.eq_of_toNat_eq
  rw [addmod_r, frWord_toNat (lt_word hp), ← Nat.cast_add, ZMod.val_natCast, hp]

/-- A subtraction of words that does not go below 0, as numbers. (Stated on numbers: `omega` on the
    words themselves unfolds `r` and does not end.) -/
theorem sub_canon {m v : Nat} (h3 : v < m) (h4 : m < 2 ^ 256) :
    (2 ^ 256 - v + m) % 2 ^ 256 = m - v := by
  rw [show 2 ^ 256 - v + m = m - v + 2 ^ 256 by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- `addmod(0, sub(r, t), r)` is the negation in the field, for a canonical word `t`; for `t = 0`
    the subtraction gives `r`, and the addition reduces it to 0. (For `t > r` it is wrong: the
    subtraction wraps modulo `2^256`.) -/
theorem neg_fr (hp : p = frMod) (v : Fr p) :
    Op3.addmod.eval 0 (Op2.sub.eval rW (frWord v)) rW = frWord (-v) := by
  -- Strategy: as numbers, `sub(r, t)` is `r - t`, whose class modulo `r` is that of `-t`.
  have h1 : rW.toNat = p := by rw [hp]; decide
  have h3 := ZMod.val_lt v
  have h5 : (Op2.sub.eval rW (frWord v)).toNat = p - v.val := by
    have e : (Op2.sub.eval rW (frWord v)).toNat =
        (2 ^ 256 - (frWord v).toNat + rW.toNat) % 2 ^ 256 := BitVec.toNat_sub _ _
    rw [e, h1, frWord_toNat (lt_word hp)]
    exact sub_canon h3 (lt_word hp)
  rw [addmod_fr hp, h5, Nat.cast_sub h3.le]
  simp

/-- The product of the words of two scalars. -/
theorem mul_w (hp : p = frMod) (a b : Fr p) :
    Op3.mulmod.eval (frWord a) (frWord b) rW = frWord (a * b) := by
  rw [mulmod_fr hp, natCast_frWord_toNat (lt_word hp), natCast_frWord_toNat (lt_word hp)]

/-- The sum of the words of two scalars. -/
theorem add_w (hp : p = frMod) (a b : Fr p) :
    Op3.addmod.eval (frWord a) (frWord b) rW = frWord (a + b) := by
  rw [addmod_fr hp, natCast_frWord_toNat (lt_word hp), natCast_frWord_toNat (lt_word hp)]

/-! ### Memory -/

/-- **The slots that are kept** by the interpreter's instructions and by the native calls: any set
    with the data region and the table of powers, and without the accumulators and the stack. The
    native calls have more scratch memory, so the set is a parameter. -/
structure Scratch (K : Slot → Prop) : Prop where
  /-- The words the program reads. -/
  words : ∀ i, K (.mem "data" i)
  /-- The powers of `y`. -/
  spow : ∀ i, K (.mem "spow" i)
  /-- The main accumulator changes. -/
  numer : ∀ i, ¬ K (.mem "numer" i)
  /-- The buckets change. -/
  sel : ∀ i, ¬ K (.mem "sel" i)
  /-- The stack changes. -/
  stack : ∀ i, ¬ K (.mem "stack" i)

/-- **The accumulators are in memory**: the main one, and the buckets the layout has. -/
structure HoldsAccs (cfg : QCfg) (σ : Store) (A : Accs p) : Prop where
  /-- The main accumulator. -/
  main : σ (.mem "numer" 0) = frWord A.main
  /-- The buckets. -/
  bucket : ∀ s < cfg.nsel, σ (.mem "sel" s) = frWord (A.bucket s)

/-- The spilled words, the topmost first: the last of the list is in word 0 of the stack. -/
def Spilled (σ : Store) : List (Fr p) → Prop
  | [] => True
  | x :: l => σ (.mem "stack" l.length) = frWord x ∧ Spilled σ l

omit [Fact (Nat.Prime p)] in
/-- The spilled words do not change when only higher stack words or other regions do. -/
theorem Spilled.congr {σ τ : Store} : ∀ {l : List (Fr p)}, Spilled σ l →
    (∀ i < l.length, τ (.mem "stack" i) = σ (.mem "stack" i)) → Spilled τ l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons x l ih =>
    intro h e
    exact ⟨(e _ (by simp)).trans h.1, ih h.2 fun i hi => e i (Nat.lt_succ_of_lt hi)⟩

/-- **A native call adds**: from every store that has the kept slots of `σ0` and holds the
    accumulators `A`, the body `f` leaves the kept slots and holds `g A`. -/
def Adds (cfg : QCfg) (K : Slot → Prop) (σ0 : Store) (f : Store → Store) (g : Accs p → Accs p) :
    Prop :=
  ∀ σ A, (∀ x, K x → σ x = σ0 x) → HoldsAccs cfg σ A →
    HoldsAccs cfg (f σ) (g A) ∧ ∀ x, K x → f σ x = σ0 x

/-- **The machine reads what the memory holds.** `σ0` is the store when the loop starts. -/
structure Linked (cfg : QCfg) (len : Nat) (K : Slot → Prop) (σ0 : Store)
    (nat : NK → Nat → Store → Store) (M : Machine p) (O : Operands) : Prop where
  /-- The field. -/
  field : p = frMod
  /-- The kept slots. -/
  scratch : Scratch K
  /-- An allowed position of the constant table has the canonical word of its value. -/
  const : ∀ c, O.const c → cfg.const c = frWord (M.const c)
  /-- An allowed address holds the canonical word of its value. -/
  word : ∀ q, O.addr q → σ0 (.mem "data" (dIdx cfg len q)) = frWord (wordV M.mem q)
  /-- An allowed bucket exists, and its power is in the table. -/
  fold : ∀ s g, O.fold s g → s < cfg.nsel ∧ (g ≠ 0 → σ0 (.mem "spow" g) = frWord (M.y ^ g))
  /-- The native calls. -/
  native : ∀ n off, O.native n → Adds cfg K σ0 (nat n off) (M.nat n)

/-- **The interpreter's state shows the machine's**: the top is live when the stack is not empty,
    and is the word of its first scalar; the others are spilled; the accumulators are in memory; the
    kept slots are those of `σ0`. -/
structure Sim (cfg : QCfg) (K : Slot → Prop) (σ0 : Store) (s : St p) (a : QAbs) (top : U256)
    (σ : Store) : Prop where
  /-- Whether the top is live. -/
  live : a.top = !s.stack.isEmpty
  /-- The number of spilled words. -/
  depth : a.depth = s.stack.length - 1
  /-- The stack's words. -/
  words : ∀ b l, s.stack = b :: l → top = frWord b ∧ Spilled σ l
  /-- The accumulators. -/
  accs : HoldsAccs cfg σ s.accs
  /-- The kept slots. -/
  kept : ∀ x, K x → σ x = σ0 x

section
variable {cfg : QCfg} {len : Nat} {K : Slot → Prop} {σ0 : Store}
  {nat : NK → Nat → Store → Store} {M : Machine p} {O : Operands}

/-! ### The value of `modarith7` -/

/-- **An accumulator taken through a list adds a sum**, when every item adds its value. -/
theorem accN_sum {α : Type} (xs : List α) (d : α) (g : α → U256 → U256) (v : α → Fr p)
    (h : ∀ x ∈ xs, ∀ a, g x (frWord a) = frWord (a + v x)) (a : Fr p) :
    accN (fun i => g (xs.getD i d)) xs.length (frWord a) = frWord (a + (xs.map v).sum) := by
  -- Strategy: the first `n` items add the sum of the first `n` values, by induction on `n`.
  suffices hs : ∀ n ≤ xs.length, accN (fun i => g (xs.getD i d)) n (frWord a) =
      frWord (a + ((xs.take n).map v).sum) by simpa using hs _ le_rfl
  intro n
  induction n with
  | zero => intro _; simp [accN]
  | succ n ih =>
    intro hn
    have hn' : n < xs.length := hn
    rw [accN_succ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem hn',
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn', Option.getD_some,
      h _ (List.getElem_mem hn')]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_singleton, add_assoc]

/-- The word 0. -/
theorem zero_w (hp : p = frMod) : (0 : U256) = frWord (0 : Fr p) := by
  apply BitVec.eq_of_toNat_eq
  rw [frWord_toNat (lt_word hp)]
  simp

/-- An allowed address, read in a store with the kept slots of the start. -/
theorem Linked.read (H : Linked cfg len K σ0 nat M O) {σ : Store} (hσ : ∀ x, K x → σ x = σ0 x)
    {q : Nat} (h : O.addr q) : σ (.mem "data" (dIdx cfg len q)) = frWord (wordV M.mem q) :=
  (hσ _ (H.scratch.words _)).trans (H.word q h)

/-- An allowed position, as the arms read it. -/
theorem Linked.read_const (H : Linked cfg len K σ0 nat M O) {c : Nat} (h : O.const c) :
    BitVec.ofNat 256 (cAt cfg c) = frWord (M.const c) := by
  rw [← H.const c h]; exact BitVec.ofNat_toNat ..

/-- **A linear block adds its value.** -/
theorem linBlock_word (H : Linked cfg len K σ0 nat M O) {σ : Store} (hσ : ∀ x, K x → σ x = σ0 x)
    {b : List (Nat × Nat)} (hb : b.length = 7 ∧ ∀ t ∈ b, O.term t) (a : Fr p) :
    linBlock cfg len rW σ b (frWord a) = frWord (a + linDen (wordV M.mem) (M.terms b)) := by
  have := accN_sum b (0, 0) (linTerm cfg len rW σ) (fun t => M.const t.1 * wordV M.mem t.2)
    (fun t h a => by
      rw [linTerm, H.read_const (hb.2 t h).1, H.read hσ (hb.2 t h).2, mul_w H.field, add_w H.field])
    a
  rw [hb.1] at this
  rw [linBlock, this, linDen, Machine.terms, List.map_map]; rfl

/-- **A scaled product adds its value.** -/
theorem prodTerm_word (H : Linked cfg len K σ0 nat M O) {σ : Store} (hσ : ∀ x, K x → σ x = σ0 x)
    {t : Nat × (Nat × Nat)} (ht : O.prod t) (a : Fr p) :
    prodTerm cfg len rW σ t (frWord a) = frWord (a + M.const t.1 * prodV M.mem t.2) := by
  rw [prodTerm, H.read_const ht.1, H.read hσ ht.2.1, H.read hσ ht.2.2, mul_w H.field,
    mul_w H.field, add_w H.field]
  congr 2; ring

/-- **`modarith7` computes its value**, on a store with the kept slots of the start. -/
theorem ma7_word (H : Linked cfg len K σ0 nat M O) {σ : Store} (hσ : ∀ x, K x → σ x = σ0 x)
    {m : MA7} (hm : MA7Ok O m) : ma7Val cfg len rW σ m = frWord (M.ma7 m) := by
  -- Strategy: a term adds its product; a block and a group add the sum of their terms (`accN_sum`).
  have hp := H.field
  have h1 : ∀ t, O.term t → ∀ a, linTerm cfg len rW σ t (frWord a) =
      frWord (a + M.const t.1 * wordV M.mem t.2) := fun t ht a => by
    rw [linTerm, H.read_const ht.1, H.read hσ ht.2, mul_w hp, add_w hp]
  have h2 : ∀ x t, O.term t → ∀ a, rowTerm cfg len rW σ (frWord x) t (frWord a) =
      frWord (a + x * (M.const t.1 * wordV M.mem t.2)) := fun x t ht a => by
    rw [rowTerm, H.read_const ht.1, H.read hσ ht.2, mul_w hp, mul_w hp, add_w hp]
    congr 2; ring
  have b2 : ∀ r ∈ m.rows, ∀ a, rowBlock cfg len rW σ r (frWord a) =
      frWord (a + wordV M.mem r.1 * linDen (wordV M.mem) (M.terms r.2)) := fun r hr a => by
    obtain ⟨hq, hl, ht⟩ := hm.rows r hr
    have := accN_sum r.2 (0, 0) _ _ (fun t h => h2 (wordV M.mem r.1) t (ht t h)) a
    rw [hl] at this
    rw [rowBlock, H.read hσ hq, this, List.sum_map_mul_left, linDen, Machine.terms, List.map_map]
    rfl
  have hs : MA7.seedVal cfg m = frWord (m.seed.elim 0 M.const) := by
    unfold MA7.seedVal
    split
    · next c h => rw [H.read_const (hm.seed c h), h]; rfl
    · next h => rw [h]; exact zero_w hp
  have hg : groupsAcc cfg len rW σ m (MA7.seedVal cfg m) = frWord (m.seed.elim 0 M.const +
      (m.lin.map fun b => linDen (wordV M.mem) (M.terms b)).sum +
      (m.rows.map fun r => wordV M.mem r.1 * linDen (wordV M.mem) (M.terms r.2)).sum +
      linDen (wordV M.mem) (M.terms m.mems) + linDen (prodV M.mem) (M.terms m.prods)) := by
    rw [groupsAcc, hs, accN_sum _ _ _ _ fun b hb => linBlock_word H hσ (hm.lin b hb),
      accN_sum _ _ _ _ b2,
      accN_sum _ _ _ _ fun t h => h1 t (hm.mems t h),
      accN_sum _ _ _ _ fun t h => prodTerm_word H hσ (hm.prods t h), linDen, linDen, Machine.terms,
      Machine.terms, List.map_map, List.map_map]
    rfl
  rw [ma7Val, hg, condMul, Machine.ma7]
  split
  · next q hq => rw [H.read hσ (hm.cond q hq), mul_w hp, hq]; rfl
  · next hq => rw [hq]; simp

/-! ### One instruction -/

/-- What a spill leaves: every slot outside the stack, and the stack words below. -/
theorem spillS_eq (a : QAbs) (top : U256) (σ : Store) :
    (∀ x, (∀ i, x ≠ .mem "stack" i) → spillS a top σ x = σ x) ∧
    ∀ i < a.depth, spillS a top σ (.mem "stack" i) = σ (.mem "stack" i) := by
  unfold spillS
  refine ⟨fun x hx => ?_, fun i hi => ?_⟩ <;> split <;> try rfl
  · exact ite_eq_right (hx _)
  · exact ite_eq_right (by simp; omega)

/-- **An instruction that pushes the word of `x`**: a live top is spilled, `x` is the new top. -/
theorem sim_push (H : Linked cfg len K σ0 nat M O) {s : St p} {a : QAbs} {top : U256} {σ : Store}
    (h : Sim cfg K σ0 s a top σ) (x : Fr p) (o : Nat) :
    Sim cfg K σ0 ⟨x :: s.stack, s.accs⟩ ⟨o, a.pushD, true⟩ (frWord x) (spillS a top σ) := by
  obtain ⟨e1, e2⟩ := spillS_eq a top σ
  refine ⟨rfl, ?_, ?_, ⟨?_, fun i hi => ?_⟩, fun x hx => ?_⟩
  · rw [QAbs.pushD, h.live, h.depth]
    cases s.stack <;> simp
  · rintro b l ⟨⟩
    refine ⟨rfl, ?_⟩
    have hd := h.depth
    have ht := h.live
    have hw := h.words
    cases hs : s.stack with
    | nil => trivial
    | cons b l =>
      rw [hs] at hd ht
      obtain ⟨w1, w2⟩ := hw b l hs
      simp only [List.length_cons, Nat.add_sub_cancel] at hd
      refine ⟨?_, w2.congr fun i hi => e2 i (hd ▸ hi)⟩
      rw [spillS, ht, ← hd, ← w1]
      simp [Store.set]
  · rw [e1 _ (by simp)]; exact h.accs.main
  · rw [e1 _ (by simp)]; exact h.accs.bucket i hi
  · rw [e1 _ fun i hi => H.scratch.stack i (hi ▸ hx)]; exact h.kept x hx

omit [Fact (Nat.Prime p)] in
/-- **An instruction that puts the word of `x` in the place of the top.** -/
theorem sim_top {A : Accs p} {l : List (Fr p)} {b : Fr p} {a : QAbs} {top : U256} {σ : Store}
    (h : Sim cfg K σ0 ⟨b :: l, A⟩ a top σ) (x : Fr p) (o : Nat) :
    Sim cfg K σ0 ⟨x :: l, A⟩ ⟨o, a.depth, a.top⟩ (frWord x) σ :=
  ⟨h.live, h.depth, by rintro _ _ ⟨⟩; exact ⟨rfl, (h.words b l rfl).2⟩, h.accs, h.kept⟩

omit [Fact (Nat.Prime p)] in
/-- **An instruction that replaces the two topmost words** by the word of `x`. -/
theorem sim_binary {A : Accs p} {l : List (Fr p)} {b c : Fr p} {a : QAbs} {top : U256} {σ : Store}
    (h : Sim cfg K σ0 ⟨b :: c :: l, A⟩ a top σ) (x : Fr p) (o : Nat) :
    σ (.mem "stack" (a.depth - 1)) = frWord c ∧
    Sim cfg K σ0 ⟨x :: l, A⟩ ⟨o, a.depth - 1, true⟩ (frWord x) σ := by
  have hd : a.depth = l.length + 1 := h.depth
  obtain ⟨-, w1, w2⟩ := h.words b (c :: l) rfl
  refine ⟨by rw [hd]; exact w1, rfl, by simp [hd], ?_, h.accs, h.kept⟩
  rintro _ _ ⟨⟩; exact ⟨rfl, w2⟩

/-- **`fold_selector`** adds the top to its bucket. -/
theorem sim_fold (H : Linked cfg len K σ0 nat M O) {A : Accs p} {b : Fr p} {a : QAbs} {top : U256}
    {σ : Store} (h : Sim cfg K σ0 ⟨[b], A⟩ a top σ) {s g : Nat} (hf : O.fold s g) (o : Nat) :
    Sim cfg K σ0 ⟨[], A.fold M.y (.sel s) (some g) b⟩ ⟨o, a.depth, false⟩ top
      (foldS rW (frWord M.y) s g top σ) := by
  have hp := H.field
  obtain ⟨hs, hg⟩ := H.fold s g hf
  obtain ⟨rfl, -⟩ := h.words b [] rfl
  have hv : (if g = 0 then σ (.mem "sel" s) else
      Op3.mulmod.eval (σ (.mem "sel" s)) (σ (.mem "spow" g)) rW) =
      frWord (A.bucket s * M.y ^ g) := by
    split
    · next h0 => rw [h.accs.bucket s hs, h0, pow_zero, mul_one]
    · next h0 =>
      rw [h.accs.bucket s hs, h.kept _ (H.scratch.spow g), hg h0, mul_w hp]
  refine ⟨rfl, h.depth, by simp, ⟨?_, fun i hi => ?_⟩, fun x hx => ?_⟩
  · simp [foldS, Store.set, Accs.fold, h.accs.main, mul_w hp]
  · by_cases hi' : i = s
    · subst hi'
      simp only [foldS, Store.set, Slot.mem.injEq, String.reduceEq, false_and, ite_true, ite_false]
      rw [hv, add_w hp, Accs.fold]; simp
    · simp [foldS, Store.set, Accs.fold, hi', h.accs.bucket i hi]
  · have h1 : x ≠ .mem "sel" s := fun e => H.scratch.sel s (e ▸ hx)
    have h2 : x ≠ .mem "numer" 0 := fun e => H.scratch.numer 0 (e ▸ hx)
    simp only [foldS, Store.set, h1, h2, ite_false]
    exact h.kept x hx

/-- **One instruction**: the interpreter's step shows the machine's step.

    One case per instruction of `QInstr`: this is what a new instruction adds. -/
theorem step_sim (H : Linked cfg len K σ0 nat M O) {s s' : St p} {a : QAbs} {top : U256} {σ : Store}
    {q : QInstr} (ho : (CInstr.base q).Ok O) (hs : M.step s (.base q) = some s')
    (h : Sim cfg K σ0 s a top σ) :
    Sim cfg K σ0 s' (stepAbs a q) (Qvm.step cfg len nat rW (frWord M.y) a q top σ).1
      (Qvm.step cfg len nat rW (frWord M.y) a q top σ).2 := by
  -- Strategy: the machine's step gives the shape of the stack; then the lemma of the
  -- instruction's effect, and the arithmetic of the value.
  have hp := H.field
  obtain ⟨l, A⟩ := s
  unfold Machine.step at hs
  cases q <;> simp only [CInstr.effect] at hs
  case pushMem q =>
    cases hs
    have e := sim_push H h (wordV M.mem q) (a.off + (QInstr.pushMem q).size)
    simp only [Qvm.step, H.read e.kept ho]; exact e
  case pushConstU8 c =>
    cases hs
    have e := sim_push H h (M.const c) (a.off + (QInstr.pushConstU8 c).size)
    simp only [Qvm.step, H.read_const ho]; exact e
  case lin7 ts =>
    cases hs
    have e := sim_push H h (linDen (wordV M.mem) (M.terms ts)) (a.off + (QInstr.lin7 ts).size)
    have hv := linBlock_word H e.kept ho 0
    rw [← zero_w hp, zero_add] at hv
    simp only [Qvm.step, hv]; exact e
  case modarith7 m =>
    cases hs
    have e := sim_push H h (M.ma7 m) (a.off + (QInstr.modarith7 m).size)
    simp only [Qvm.step, ma7_word H e.kept ho]; exact e
  case add =>
    rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩ <;> cases hs
    obtain ⟨e1, e2⟩ := sim_binary h (c + b) (a.off + 1)
    rw [Qvm.step, e1, (h.words _ _ rfl).1, add_w hp]
    exact e2
  case mul =>
    rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩ <;> cases hs
    obtain ⟨e1, e2⟩ := sim_binary h (c * b) (a.off + 1)
    rw [Qvm.step, e1, (h.words _ _ rfl).1, mul_w hp]
    exact e2
  case neg =>
    rcases l with _ | ⟨b, l⟩ <;> cases hs
    rw [Qvm.step, (h.words _ _ rfl).1, neg_fr hp]
    exact sim_top h ..
  case addConstU8 c =>
    rcases l with _ | ⟨b, l⟩ <;> cases hs
    rw [Qvm.step, (h.words _ _ rfl).1, H.read_const ho, add_w hp]
    exact sim_top h ..
  case mulConstU8 c =>
    rcases l with _ | ⟨b, l⟩ <;> cases hs
    rw [Qvm.step, (h.words _ _ rfl).1, H.read_const ho, mul_w hp]
    exact sim_top h ..
  case addMemU16 q =>
    rcases l with _ | ⟨b, l⟩ <;> cases hs
    rw [Qvm.step, (h.words _ _ rfl).1, H.read h.kept ho, add_w hp]
    exact sim_top h ..
  case mulMemU16 q =>
    rcases l with _ | ⟨b, l⟩ <;> cases hs
    rw [Qvm.step, (h.words _ _ rfl).1, H.read h.kept ho, mul_w hp]
    exact sim_top h ..
  case addConstMem q c =>
    rcases l with _ | ⟨b, l⟩ <;> cases hs
    rw [Qvm.step, (h.words _ _ rfl).1, H.read h.kept ho.2, H.read_const ho.1, mul_w hp, add_w hp]
    exact sim_top h ..
  case addProd q r =>
    rcases l with _ | ⟨b, l⟩ <;> cases hs
    rw [Qvm.step, (h.words _ _ rfl).1, H.read h.kept ho.1, H.read h.kept ho.2, mul_w hp, add_w hp]
    exact sim_top h ..
  case runProdConst ts =>
    rcases l with _ | ⟨b, l⟩ <;> cases hs
    have hv := accN_sum ts (0, 0, 0) (fun t => prodTerm cfg len rW σ (t.2.2, t.1, t.2.1))
      (fun t => prodV M.mem (t.1, t.2.1) * M.const t.2.2) (fun t ht a => by
        rw [prodTerm_word H h.kept (ho.2 t ht), mul_comm]) b
    rw [Qvm.step, (h.words _ _ rfl).1, runAcc, hv]
    exact sim_top h ..
  case foldSelector s g =>
    rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩ <;> cases hs
    exact sim_fold H h ho _
  case native n =>
    rcases l with _ | ⟨b, l⟩ <;> cases hs
    obtain ⟨h1, h2⟩ := H.native n (a.off + (n.width + 1)) ho σ A h.kept h.accs
    exact ⟨rfl, rfl, by simp, h1, h2⟩

omit [Fact (Nat.Prime p)] in
/-- **The interpreter's program is the compiler's**, when it has all its instructions. -/
theorem toQL_spec : ∀ {code : List CInstr} {prog : List QInstr}, toQL code = some prog →
    code = prog.map .base := by
  intro code
  induction code with
  | nil => intro prog h; cases h; rfl
  | cons i code ih =>
    intro prog h
    simp only [toQL, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q, h1, qs, h2, h⟩ := h
    cases h
    unfold CInstr.toQ at h1
    split at h1 <;> cases h1
    rw [List.map_cons, ← ih h2]

/-- **It has the bytes the compiler wrote.** Used where the program's length and its place in the
    key are fixed. -/
theorem toQL_encode {code : List CInstr} {prog : List QInstr} (h : toQL code = some prog) :
    encodeProg prog = encodeC code := by
  rw [toQL_spec h, encodeC, List.flatMap_map]; rfl

/-- **The first `j` instructions of a program**: the machine is in some state, and the interpreter
    shows it. Hypotheses as in `run_sim`.

    Used by `run_sim`, and by `compile_correct` for the state before a native call. -/
theorem run_sim_at (H : Linked cfg len K σ0 nat M O) {s s' : St p} {code : List CInstr}
    {prog : List QInstr} (hq : toQL code = some prog) (ho : ∀ i ∈ code, i.Ok O)
    (hs : M.run s code = some s') {top : U256} (h : Sim cfg K σ0 s QAbs.init top σ0) :
    ∀ j ≤ prog.length, ∃ t, M.run s (code.take j) = some t ∧
      Sim cfg K σ0 t (absAt prog j) (Qvm.run cfg len nat rW (frWord M.y) prog top σ0 j).1
        (Qvm.run cfg len nat rW (frWord M.y) prog top σ0 j).2 := by
  -- Strategy: induction on `j`.
  obtain rfl := toQL_spec hq
  intro j
  induction j with
  | zero => intro _; exact ⟨s, rfl, h⟩
  | succ j ih =>
    intro hj
    obtain ⟨t, h1, h2⟩ := ih (by omega)
    have hj' : j < prog.length := hj
    have e : (prog.map CInstr.base).take (j + 1) = (prog.map CInstr.base).take j ++
        [.base prog[j]] := by simp [List.take_add_one, hj']
    -- the machine does not stop at instruction `j`, because the whole run ends well
    obtain ⟨t', h3⟩ : ∃ t', M.step t (.base prog[j]) = some t' := by
      have h4 := hs
      rw [← List.take_append_drop (j + 1) (prog.map _), e, run_append, run_append, h1,
        Option.bind_some, run_cons] at h4
      cases h5 : M.step t (.base prog[j]) with
      | none => rw [h5] at h4; cases h4
      | some t' => exact ⟨t', rfl⟩
    refine ⟨t', by rw [e, run_append, h1, Option.bind_some, run_cons, h3]; rfl, ?_⟩
    rw [absAt_succ prog j (by omega), Qvm.run]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < prog.length by omega),
      Option.getD_some]
    exact step_sim H (ho _ (List.mem_map_of_mem (List.getElem_mem hj'))) h3 h2

/-- **A program**: the interpreter's run shows the machine's run.

    In words: when the machine runs `code` from `s` to `s'`, all operands are in range, and the
    interpreter has every instruction of `code`, then the interpreter's run of the program, started
    in a state that shows `s`, ends in a state that shows `s'`.

    Hypotheses: `H`: the memory at the start holds what the machine reads (`Linked`). `hq`: the
    program is translated. `ho`: the operands are allowed, from the compiler's theorem.

    What it does not say: that the program is well-formed (`Wf.lean`).

    Used by `compile_correct` (`Correct.lean`). -/
theorem run_sim (H : Linked cfg len K σ0 nat M O) {s s' : St p} {code : List CInstr}
    {prog : List QInstr} (hq : toQL code = some prog) (ho : ∀ i ∈ code, i.Ok O)
    (hs : M.run s code = some s') {top : U256} (h : Sim cfg K σ0 s QAbs.init top σ0) :
    Sim cfg K σ0 s' (absAt prog prog.length)
      (Qvm.run cfg len nat rW (frWord M.y) prog top σ0 prog.length).1
      (Qvm.run cfg len nat rW (frWord M.y) prog top σ0 prog.length).2 := by
  obtain ⟨t, h1, h2⟩ := run_sim_at H hq ho hs h _ le_rfl
  rw [List.take_of_length_le (by rw [toQL_spec hq]; simp), hs] at h1
  cases h1; exact h2

end

end Midfall.Proofs.Quotient
