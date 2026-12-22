import Midfall.Proofs.Quotient.Machine
import Midfall.Proofs.Quotient.Modarith

/-!
# Midfall.Proofs.Quotient.Fuse: the emitted code pushes the expression's value

## Purpose
The correctness of the emission (`emitC`, `Midfall/Gen/Plan/Quotient/Fuse.lean`): the textbook
theorem for a compiler to a stack machine, over the scalar field, with the fused instructions.
Layer: algebra (SPEC §3), for the compiler (§7.4).

## Main definitions
* `Pushes`: whatever the emitter returns pushes the given scalar and changes nothing else.
* `Setting`: what the theorems assume about the machine and the operands.

## Main statements
* `slotLin_ok`: a linear combination, read back from its positions in the table, is the same.
* `blockI_ok`, `fusedI_ok`: the instruction of a limb block, and `modarith7`.
* `binC_ok`, `addedOf_ok`: the plain forms, and a product that is added.
* `emitC_ok`: the emission is correct for the expression's value.

## Proof strategy
The constants: positions are read back in the machine's table, and give the combination the
compiler started with, so the value of the instruction is literally the value of the shape
(`Block.den`, `Fused.den`). Then `emitC_ok` is an induction on the bound, for all expressions; every
branch is one lemma about pieces of code (`Moves.seq`, `Moves.one`, `Moves.const`).

## Assumptions
None beyond the hypotheses of the theorems.

## Not covered
Code that contains a refused instruction: `Moves` says nothing about it.

## References
SPEC §7.4; `docs/quotient-compiler-inventory.md` §10.2, files 4 to 6.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics.EVM (U256)
open Midfall.Halo2 (frWord)
open Midfall.Ir.Qvm Midfall.Gen.Quotient

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- The property of memory operands under which the emitted operands are in range: a two-byte
    address is allowed. -/
def Operands.mem (O : Operands) : QMem → Prop
  | .lit q => q ≤ 65535 → O.addr q
  | .token _ => True

/-- **What the emission's theorems assume**: a scalar fits a word, and a one-byte position in the
    machine's table is an allowed operand. -/
structure Setting (M : Machine p) (O : Operands) : Prop where
  /-- A scalar fits a word. -/
  fits : p < 2 ^ 256
  /-- One-byte positions in the table are allowed. -/
  const : ∀ c, Slot8 M c → O.const c

variable {M : Machine p} {O : Operands}

/-! ### Constants of fused instructions -/

omit [Fact (Nat.Prime p)] in
/-- **A list of operands with constants.** `R T a b T'` for a single operand gives: the table grows;
    if the machine's table starts with it, `back` gives the operand `a` back from `b`, and `b` is in
    range. The same then holds for the list. -/
theorem slotsAll_ok {α β : Type} {f : α → List U256 → Option (β × List U256)} {back : β → α}
    {good : β → Prop} : ∀ {as : List α} {T T' : List U256} {bs : List β},
    (∀ a ∈ as, ∀ T b T', f a T = some (b, T') →
      T <+: T' ∧ (T' <+: M.table → back b = a ∧ good b)) →
    slotsAll f as T = some (bs, T') →
    T <+: T' ∧ (T' <+: M.table → bs.map back = as ∧ ∀ b ∈ bs, good b) := by
  intro as
  induction as with
  | nil => intro T T' bs _ h; cases h; exact ⟨List.prefix_rfl, fun _ => by simp⟩
  | cons a as ih =>
    intro T T' bs hf h
    simp only [slotsAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b, T1⟩, h1, ⟨bs', T2⟩, h2, h⟩ := h
    cases h
    obtain ⟨p1, q1⟩ := hf a (by simp) _ _ _ h1
    obtain ⟨p2, q2⟩ := ih (fun a ha => hf a (by simp [ha])) h2
    refine ⟨p1.trans p2, fun ht => ?_⟩
    obtain ⟨e1, g1⟩ := q1 (p2.trans ht)
    obtain ⟨e2, g2⟩ := q2 ht
    exact ⟨by rw [List.map_cons, e1, e2], List.forall_mem_cons.2 ⟨g1, g2⟩⟩

/-- A list without operands comes from a list without operands. -/
theorem slotsAll_nil {α β : Type} {f : α → List U256 → Option (β × List U256)} {as : List α}
    {T T' : List U256} (h : slotsAll f as T = some ([], T')) : as = [] ∧ T' = T := by
  cases as with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons a as =>
    simp only [slotsAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases h

/-- A one-byte position: the table grows, the position is in range and holds the constant. -/
theorem slot8_ok (S : Setting M O) {T T' : List U256} {x : Fr p} {c : Nat}
    (h : slot8 T (frWord x) = some (c, T')) :
    T <+: T' ∧ (T' <+: M.table → M.const c = x ∧ O.const c) := by
  unfold slot8 at h
  split at h <;> [skip; cases h]
  next i T1 hs =>
  split at h <;> cases h
  next h8 =>
  refine ⟨(slot_correct hs).2, fun ht => ?_⟩
  obtain ⟨h1, h2⟩ := const_of_slot S.fits hs ht
  exact ⟨h1, S.const c ⟨h8, h2⟩⟩

/-- **A linear combination, read back from its positions, is the same**, and its operands are in
    range when its keys are. -/
theorem slotLin_ok (S : Setting M O) {κ : Type} {ts : Lin p κ} {xs : List (Nat × κ)}
    {T T' : List U256} (h : slotLin ts T = some (xs, T')) :
    T <+: T' ∧ (T' <+: M.table → M.terms xs = ts ∧ xs.length = ts.length ∧
      ∀ Q : κ → Prop, Keys Q ts → ∀ t ∈ xs, O.const t.1 ∧ Q t.2) := by
  have hs := slotsAll_ok (M := M) (back := fun t : Nat × κ => (M.const t.1, t.2))
    (good := fun t => O.const t.1) (fun a _ T b T' hf => by
      obtain ⟨⟨c, T1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hf
      cases h2
      obtain ⟨p1, q1⟩ := slot8_ok S h1
      exact ⟨p1, fun ht => ⟨by rw [(q1 ht).1], (q1 ht).2⟩⟩) h
  refine ⟨hs.1, fun ht => ⟨(hs.2 ht).1, ?_, fun Q hQ t hx => ⟨(hs.2 ht).2 t hx, ?_⟩⟩⟩
  · rw [← (hs.2 ht).1, List.length_map]
  · rw [← (hs.2 ht).1] at hQ
    exact hQ _ (List.mem_map_of_mem (f := fun t : Nat × κ => (M.const t.1, t.2)) hx)

/-! ### Fused instructions -/

/-- The code of `i` alone, from the top value `b` or none, as one step that pushes. -/
theorem step_push {s : St p} {i : CInstr} (h : i.effect = .push) :
    M.step s i = some ⟨M.value 0 0 i :: s.stack, s.accs⟩ := by simp [Machine.step, h]

/-- One instruction in place. -/
theorem step_inPlace {i : CInstr} (h : i.effect = .inPlace) (b : Fr p) (l : List (Fr p))
    (A : Accs p) : M.step ⟨b :: l, A⟩ i = some ⟨M.value 0 b i :: l, A⟩ := by
  simp [Machine.step, h]

/-- **The emitter pushes the scalar `x`**, from every state, and changes nothing else. -/
def Pushes (M : Machine p) (O : Operands) (E : CEmitter) (x : Fr p) : Prop :=
  ∀ l A, Moves M O E ⟨l, A⟩ ⟨x :: l, A⟩

/-- **The instruction of a limb block has the block's value.** -/
theorem blockI_ok (S : Setting M O) {T T' : List U256} {b : Block p} {i : CInstr}
    (h : blockI T b = some (i, T')) (hm : i.meant = true) :
    b.isPair = false ∧ (b.Ok O.addr → T <+: T' ∧ (T' <+: M.table →
      i.Ok O ∧ i.effect = .push ∧ M.value 0 0 i = b.den (wordV M.mem))) := by
  cases b with
  | lin ts =>
    simp only [blockI, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨xs, T1⟩, h1, h⟩ := h
    cases h
    obtain ⟨p1, q1⟩ := slotLin_ok S h1
    refine ⟨rfl, fun hb => ⟨p1, fun ht => ?_⟩⟩
    obtain ⟨e, l, g⟩ := q1 ht
    exact ⟨⟨by rw [l, hb.1], g _ hb.2⟩, rfl, by rw [Machine.value, e]; rfl⟩
  | row l ts =>
    simp only [blockI, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    cases h
    cases hm
  | pair l r cs =>
    simp only [blockI, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    cases h
    cases hm

/-- The blocks of a recognised sum, by kind, when none is the products of two vectors. -/
theorem blocks_split (w : Nat → Fr p) (m : Fused p) (hp : m.pairs = []) :
    (m.blocks.map (Block.den w)).sum = (m.lin.map (linDen w)).sum +
      (m.rows.map fun r => w r.1 * linDen w r.2).sum ∧
    ∀ A : Nat → Prop, (∀ b ∈ m.blocks, b.Ok A) → (∀ ts ∈ m.lin, ts.length = 7 ∧ Keys A ts) ∧
      ∀ r ∈ m.rows, A r.1 ∧ r.2.length = 7 ∧ Keys A r.2 := by
  obtain ⟨_, _, bs, _, _⟩ := m
  simp only [Fused.lin, Fused.rows, Fused.pairs] at hp ⊢
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases b with
    | lin ts =>
      obtain ⟨h1, h2⟩ := ih hp
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons, List.forall_mem_cons, h1]
      refine ⟨by simp only [Block.den]; ring, fun A h => ?_⟩
      exact ⟨⟨h.1, (h2 A h.2).1⟩, (h2 A h.2).2⟩
    | row l ts =>
      obtain ⟨h1, h2⟩ := ih hp
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons, List.forall_mem_cons, h1]
      refine ⟨by simp only [Block.den]; ring, fun A h => ?_⟩
      exact ⟨(h2 A h.2).1, h.1, (h2 A h.2).2⟩
    | pair l r cs => simp at hp

/-- **`modarith7` has the value of the operands it was made from.** -/
theorem fusedI_ok (S : Setting M O) {T T' : List U256} {m : Fused p} {i : CInstr}
    (h : fusedI T m = some (i, T')) (hm : i.meant = true) :
    m.pairs = [] ∧ (m.Ok O.addr → T <+: T' ∧ (T' <+: M.table →
      i.Ok O ∧ i.effect = .push ∧ M.value 0 0 i = m.den (wordV M.mem))) := by
  -- Strategy: six lists of constants, one after the other; each is read back (`slotLin_ok`,
  -- `slotsAll_ok`); then the value of the instruction is the value of `m`, block kind by kind.
  simp only [fusedI, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨seed, T1⟩, h1, ⟨lin, T2⟩, h2, ⟨rows, T3⟩, h3, ⟨pairs, T4⟩, h4, ⟨mems, T5⟩, h5,
    ⟨prods, T6⟩, h6, h⟩ := h
  cases h
  have hp : pairs = [] := by simpa [CInstr.meant, refusal, asProd, MA7.proved] using hm
  subst hp
  obtain ⟨hp, rfl⟩ := slotsAll_nil h4
  refine ⟨hp, fun ho => ?_⟩
  obtain ⟨hden, hblk⟩ := blocks_split (wordV M.mem) m hp
  obtain ⟨hl, hr⟩ := hblk _ ho.blocks
  -- the constant
  have s1 : T <+: T1 ∧ (T1 <+: M.table → seed.elim 0 M.const = m.seed ∧ ∀ c ∈ seed, O.const c) := by
    unfold seedI at h1
    split at h1
    · next h0 => cases h1; exact ⟨List.prefix_rfl, fun _ => ⟨by simp [h0], by simp⟩⟩
    · obtain ⟨⟨c, T1⟩, h7, h⟩ := Option.map_eq_some_iff.1 h1
      cases h
      obtain ⟨p1, q1⟩ := slot8_ok S h7
      exact ⟨p1, fun ht => ⟨(q1 ht).1, by simpa using (q1 ht).2⟩⟩
  -- the linear blocks
  have s2 := slotsAll_ok (M := M) (back := M.terms)
    (good := fun b => b.length = 7 ∧ ∀ t ∈ b, O.term t) (fun a ha T b T' hf => by
      obtain ⟨p1, q1⟩ := slotLin_ok S hf
      refine ⟨p1, fun ht => ?_⟩
      obtain ⟨e, l, g⟩ := q1 ht
      exact ⟨e, by rw [l, (hl a ha).1], g _ (hl a ha).2⟩) h2
  -- the rows
  have s3 := slotsAll_ok (M := M) (back := fun r : Nat × List (Nat × Nat) => (r.1, M.terms r.2))
    (good := fun r => O.addr r.1 ∧ r.2.length = 7 ∧ ∀ t ∈ r.2, O.term t) (fun a ha T b T' hf => by
      obtain ⟨⟨xs, T1⟩, h7, h⟩ := Option.map_eq_some_iff.1 hf
      cases h
      obtain ⟨p1, q1⟩ := slotLin_ok S h7
      refine ⟨p1, fun ht => ?_⟩
      obtain ⟨e, l, g⟩ := q1 ht
      exact ⟨by rw [e], (hr a ha).1, by rw [l, (hr a ha).2.1], g _ (hr a ha).2.2⟩) h3
  -- the words and the products
  have s5 := slotLin_ok S h5
  have s6 := slotLin_ok S h6
  have p6 := s6.1
  have p5 := s5.1.trans p6
  have p3 := s3.1.trans p5
  have p2 := s2.1.trans p3
  refine ⟨s1.1.trans p2, fun ht => ?_⟩
  obtain ⟨e1, g1⟩ := s1.2 (p2.trans ht)
  obtain ⟨e2, g2⟩ := s2.2 (p3.trans ht)
  obtain ⟨e3, g3⟩ := s3.2 (p5.trans ht)
  obtain ⟨e5, l5, g5⟩ := s5.2 (p6.trans ht)
  obtain ⟨e6, l6, g6⟩ := s6.2 ht
  refine ⟨⟨ho.cond, g1, ?_, g2, g3, g5 _ ho.mems, g6 _ ho.prods⟩, rfl, ?_⟩
  · have hc := ho.counts
    rw [← l5, ← l6, ← e2, ← e3, List.length_map, List.length_map] at hc
    exact hc
  · rw [Machine.value, Machine.ma7, Fused.den, hden]
    dsimp only
    rw [e1, e5, e6, ← e2, ← e3, List.map_map, List.map_map]
    simp only [Function.comp_def]
    ring

/-- **One fused instruction for the whole expression.** -/
theorem wholeI_ok (S : Setting M O) {T T' : List U256} {e : QExpr (Fr p)} {i : CInstr}
    (h : wholeI T e = some (i, T')) (he : e.AllMem O.mem) (hm : i.meant = true) :
    T <+: T' ∧ (T' <+: M.table →
      i.Ok O ∧ i.effect = .push ∧ M.value 0 0 i = e.den M.mem) := by
  have hs : ∀ q, Short O.mem q → O.addr q := fun q h => h.2 h.1
  have hk : ∀ {κ : Type} {Q R : κ → Prop} {l : Lin p κ}, (∀ k, Q k → R k) → Keys Q l → Keys R l :=
    fun h hl t ht => h _ (hl t ht)
  have hb : ∀ b : Block p, b.Ok (Short O.mem) → b.Ok O.addr := fun b h => by
    cases b with
    | lin ts => exact ⟨h.1, hk hs h.2⟩
    | row l ts => exact ⟨hs _ h.1, h.2.1, hk hs h.2.2⟩
    | pair l r cs => trivial
  simp only [wholeI, Option.or_eq_some_iff, Option.bind_eq_some_iff] at h
  rcases h with ⟨m, hf, h⟩ | ⟨-, b, hf, h⟩
  · obtain ⟨hp, h2⟩ := fusedI_ok S h hm
    obtain ⟨h3, h4⟩ := fuse_den (v := M.mem) (P := O.mem) hf hp
    have h4 := h4 he
    rw [h3]
    exact h2 ⟨fun q hq => hs q (h4.cond q hq), fun b h => hb b (h4.blocks b h), hk hs h4.mems,
      hk (fun q h => ⟨hs _ h.1, hs _ h.2⟩) h4.prods, h4.counts⟩
  · obtain ⟨hp, h2⟩ := blockI_ok S h hm
    obtain ⟨h3, h4⟩ := limbShape_den (v := M.mem) (P := O.mem) hf hp
    rw [h3]
    exact h2 (hb b (h4 he))

/-! ### Plain code -/

/-- One instruction with a one-byte constant, as `slot8` gives it. -/
theorem slot8C_ok (S : Setting M O) {x : Fr p} {f : Nat → CInstr} {e : CError} {s s' : St p}
    (hs : ∀ c, O.const c → M.const c = x → (f c).Ok O ∧ M.step s (f c) = some s') :
    Moves M O (fun T => match slot8 T (frWord x) with
      | some (i, T) => .ok ([f i], T)
      | none => .error e) s s' := by
  intro T T' code h hm
  dsimp only at h
  split at h <;> cases h
  next i hi =>
  obtain ⟨p1, q1⟩ := slot8_ok S hi
  refine ⟨p1, fun ht => ?_⟩
  obtain ⟨h1, h2⟩ := q1 ht
  obtain ⟨h3, h4⟩ := hs i h2 h1
  exact ⟨by simpa using h3, by rw [run_cons, h4]; rfl⟩

/-- The value of an operation. -/
def _root_.Midfall.Gen.Quotient.QOp.eval : QOp → Fr p → Fr p → Fr p
  | .add => (· + ·)
  | .mul => (· * ·)

/-- **An added product** adds the value of its expression to the top. -/
theorem addedOf_ok (S : Setting M O) {T : List U256} {e : QExpr (Fr p)} {x : Added p}
    (h : addedOf T e = some x) (he : e.AllMem O.mem) (b : Fr p) (l : List (Fr p)) (A : Accs p) :
    Moves M O x.code ⟨b :: l, A⟩ ⟨(b + e.den M.mem) :: l, A⟩ := by
  unfold addedOf at h
  split at h
  · next c q r hf =>
    split at h <;> cases h
    have hk := (factors_mem hf he).1
    rw [factors_val M.mem hf]
    refine slot8C_ok S (f := .addProdConst q r) fun i h1 h2 => ⟨⟨h1, ?_, ?_⟩, ?_⟩
    · exact (hk q (by simp)).2 (hk q (by simp)).1
    · exact (hk r (by simp)).2 (hk r (by simp)).1
    · rw [step_inPlace rfl, Machine.value, h2]; simp [prodV]; ring
  · next c q hf =>
    split at h <;> cases h
    have hk := (factors_mem hf he).1
    rw [factors_val M.mem hf]
    refine slot8C_ok S (f := fun i => .base (.addConstMem q i)) fun i h1 h2 =>
      ⟨⟨h1, (hk q (by simp)).2 (hk q (by simp)).1⟩, ?_⟩
    rw [step_inPlace rfl, Machine.value, h2]; simp [wordV]; ring
  · next q r hf =>
    cases h
    have hk := (factors_mem hf he).1
    rw [factors_val M.mem hf]
    refine Moves.one (i := .base (.addProd q r)) (fun _ => ⟨?_, ?_⟩) fun _ => ?_
    · exact (hk q (by simp)).2 (hk q (by simp)).1
    · exact (hk r (by simp)).2 (hk r (by simp)).1
    · rw [step_inPlace rfl, Machine.value]; simp [prodV]
  · cases h

/-- A memory word is pushed. -/
theorem pushMemC_ok {m : QMem} (hm : O.mem m) : Pushes M O (pushMemC m) (M.mem m) := by
  intro l A
  unfold pushMemC
  split
  · split
    · next q h => exact Moves.one (i := .base (.pushMem q)) (fun _ => hm h) fun _ => step_push rfl
    · split
      · exact Moves.refused rfl
      · intro T T' code h; cases h
  · exact Moves.refused rfl

/-- The stack operation. -/
theorem instr_ok (o : QOp) (a b : Fr p) (l : List (Fr p)) (A : Accs p) :
    Moves M O (oneC o.instr) ⟨b :: a :: l, A⟩ ⟨o.eval a b :: l, A⟩ := by
  cases o
  · exact Moves.one (i := .base .add) (fun _ => trivial) fun _ => rfl
  · exact Moves.one (i := .base .mul) (fun _ => trivial) fun _ => rfl

/-- **An operand that needs no push** is combined with the top. -/
theorem leafC_ok (S : Setting M O) {o : QOp} {e : QExpr (Fr p)} {E : CEmitter}
    (h : leafC o e = some E) (he : e.AllMem O.mem) (b : Fr p) (l : List (Fr p)) (A : Accs p) :
    Moves M O E ⟨b :: l, A⟩ ⟨o.eval b (e.den M.mem) :: l, A⟩ := by
  unfold leafC at h
  split at h <;> cases h
  · next x =>
    refine Moves.const S.fits S.const (f := o.constI) (fun c hm => ?_) (fun c h8 h => ?_)
      fun c h8 h => ?_
    · by_contra h8; cases o <;> simp [QOp.constI, h8, CInstr.meant, refusal, asProd] at hm
    · cases o <;> simpa [QOp.constI, h8, CInstr.Ok] using h
    · cases o <;> simp [QOp.constI, h8, Machine.step, CInstr.effect, Machine.value, h, QOp.eval,
        QExpr.den]
  · split
    · next q h8 =>
      cases o
      · exact Moves.one (i := .base (.addMemU16 q)) (fun _ => he h8) fun _ => rfl
      · exact Moves.one (i := .base (.mulMemU16 q)) (fun _ => he h8) fun _ => rfl
    · exact (pushMemC_ok he _ A).seq (instr_ok o ..)
  · exact (pushMemC_ok he _ A).seq (instr_ok o ..)

/-- **A sum or product** pushes its value, when the emitters of the two operands push theirs. -/
theorem binC_ok (S : Setting M O) (o : QOp) (ho : ∀ x y : Fr p, o.eval x y = o.eval y x)
    {ea eb : CEmitter} {a b : QExpr (Fr p)} (ha : a.AllMem O.mem) (hb : b.AllMem O.mem)
    (pa : Pushes M O ea (a.den M.mem)) (pb : Pushes M O eb (b.den M.mem)) :
    Pushes M O (binC o ea eb a b) (o.eval (a.den M.mem) (b.den M.mem)) := by
  intro l A
  unfold binC
  split
  · next h => exact (pa l A).seq (leafC_ok S h hb ..)
  · next h => rw [ho]; exact (pb l A).seq (leafC_ok S h ha ..)
  · exact ((pa l A).seq (pb _ A)).seq (instr_ok o ..)

/-! ### The emission -/

/-- The products of two vectors are refused: when nothing of the code of a block is, the block is
    not one of them. -/
theorem blockC_notPair (S : Setting M O) {T T' : List U256} {b : Block p} {code : List CInstr}
    (h : blockC b T = .ok (code, T')) (hm : ∀ i ∈ code, i.meant = true) : b.isPair = false := by
  unfold blockC at h
  split at h <;> cases h
  next hi => exact (blockI_ok S hi (hm _ (List.mem_singleton_self _))).1

/-- A block is pushed. -/
theorem blockC_ok (S : Setting M O) {b : Block p} (hb : b.Ok (Short O.mem)) :
    Pushes M O (blockC b) (b.den (wordV M.mem)) := by
  intro l A T T' code h hm
  unfold blockC at h
  split at h <;> cases h
  next i hi =>
  have hb : b.Ok O.addr := by
    cases b with
    | lin ts => exact ⟨hb.1, fun t ht => (hb.2 t ht).2 (hb.2 t ht).1⟩
    | row l ts => exact ⟨hb.1.2 hb.1.1, hb.2.1, fun t ht => (hb.2.2 t ht).2 (hb.2.2 t ht).1⟩
    | pair l r cs => trivial
  obtain ⟨-, h1⟩ := blockI_ok S hi (hm _ (List.mem_singleton_self _))
  obtain ⟨p1, q1⟩ := h1 hb
  refine ⟨p1, fun ht => ?_⟩
  obtain ⟨h2, h3, h4⟩ := q1 ht
  exact ⟨by simpa using h2, by rw [run_cons, step_push h3, h4]; rfl⟩

/-- **The emission is correct.**

    In words: whatever code `emitC` returns for the expression `e`, if none of its instructions is
    refused, then running it pushes the value of `e` and changes nothing else; all its operands are
    in range; and the constant table has only grown.

    Hypotheses: `S`: a scalar fits a word, one-byte positions of the table are allowed. `he`: every
    memory operand of `e` with a two-byte address is allowed (`lower_correct` and `lower_mem` give
    this).

    What it does not say: that `emitC` succeeds.

    Used by `identityC_ok` (`Program.lean`). -/
theorem emitC_ok (S : Setting M O) : ∀ (n : Nat) {e : QExpr (Fr p)}, e.AllMem O.mem →
    Pushes M O (emitC n e) (e.den M.mem) := by
  -- Strategy: induction on the bound; one case per branch of `emitC`. The fifth power is refused;
  -- the fused forms are `wholeI_ok` and `splitBlock_den`; the plain ones `addedOf_ok`, `binC_ok`.
  intro n
  induction n with
  | zero => intro e _ l A T T' code h; cases h
  | succ n ih =>
    intro e he l A T T' code h hm
    unfold emitC at h
    split at h
    · -- the fifth power
      obtain ⟨⟨c, T1⟩, _, h⟩ := bind_ok h
      cases h
      exact absurd (hm .pow5 (by simp)) (by decide)
    split at h
    · -- one fused instruction
      next i T1 hw =>
      cases h
      obtain ⟨p1, q1⟩ := wholeI_ok S hw he (hm _ (List.mem_singleton_self _))
      refine ⟨p1, fun ht => ?_⟩
      obtain ⟨h2, h3, h4⟩ := q1 ht
      exact ⟨by simpa using h2, by rw [run_cons, step_push h3, h4]; rfl⟩
    split at h
    · -- a block and the rest
      next b rest hs =>
      have hs := (Option.filter_eq_some_iff.1 hs).1
      have hb : b.isPair = false := by
        obtain ⟨⟨c, T1⟩, h1, h2⟩ := bind_ok h
        obtain ⟨⟨c1, T2⟩, -, h1⟩ := bind_ok h1
        obtain ⟨⟨c2, T3⟩, h3, h1⟩ := bind_ok h1
        cases h1; cases h2
        exact blockC_notPair S h3 fun i hi => hm i (by simp [hi])
      obtain ⟨h1, h2⟩ := splitBlock_den (v := M.mem) (P := O.mem) hs hb
      obtain ⟨h3, h4⟩ := h2 he
      rw [h1]
      exact (((ih h4 l A).seq (blockC_ok S h3 _ A)).seq (instr_ok .add ..)) h hm
    split at h
    · -- a constant
      next x =>
      refine Moves.const S.fits S.const (f := fun c => if c ≤ 255 then .base (.pushConstU8 c) else
        .pushConst c) (fun c hm => ?_) (fun c h8 h => ?_) (fun c h8 h => ?_) h hm
      · by_contra h8; simp [h8, CInstr.meant, refusal, asProd] at hm
      · simpa [h8, CInstr.Ok] using h
      · simp [h8, Machine.step, CInstr.effect, Machine.value, h, QExpr.den]
    · exact pushMemC_ok he l A h hm
    · -- a sum
      split at h
      · next hx => exact ((ih he.1 l A).seq (addedOf_ok S hx he.2 ..)) h hm
      · next hx =>
        rw [QExpr.den, add_comm]
        exact ((ih he.2 l A).seq (addedOf_ok S hx he.1 ..)) h hm
      · exact binC_ok S .add add_comm he.1 he.2 (ih he.1) (ih he.2) l A h hm
    · exact binC_ok S .mul mul_comm he.1 he.2 (ih he.1) (ih he.2) l A h hm
    · next a _ _ _ =>
      exact ((ih (e := a) he l A).seq (Moves.one (i := .base .neg) (fun _ => trivial) fun _ => rfl))
        h hm

end Midfall.Proofs.Quotient
