import Midfall.Proofs.Quotient.Compact
import Midfall.Proofs.Quotient.Fold
import Midfall.Proofs.Quotient.Fuse

/-!
# Midfall.Proofs.Quotient.Program: the whole program folds the identities

## Purpose
The correctness of the compiler (`compile`, `Midfall/Gen/Plan/Quotient/Program.lean`) on the machine
of `Machine.lean`: the program folds the value of every identity it is responsible for into the
accumulators, in order, and leaves the stack empty. Layer: algebra (SPEC §3), for the compiler
(§7.4).

## Main definitions
* `Compiled`: what is known about the parts of a program that `compile` returned.
* `Program.items`, `onMain`: the gates' identities with given values; identities that go to the main
  accumulator.
* `loopItems`, `nativeItems`: the identities the interpreter's loop adds, and those among them that
  a native call computes.

## Main statements
* `compiled`: `compile` succeeds only with a program that is `Compiled`.
* `identityC_ok`, `gatesC_ok`: the code of one identity, and of all gates.
* `compile_run`: the whole program.
* `program_closed`: the accumulators, when all identities are folded, as sums of powers of `y`.

## Proof strategy
Every piece is a `Moves` between states with an empty stack; the pieces are put together by
`Moves.seq`. The compaction is `compact_ok`. That the identities of the loop are those after the
inline ones follows from the test `inlineFirst`.

## Assumptions
What the native calls do is a hypothesis: call number `k` folds the identity of the `k`-th native
gate; the two family calls fold given values.

## References
SPEC §7.4; `docs/quotient-compiler-inventory.md` §10.2, file 8.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics.EVM (U256)
open Midfall.Halo2 Midfall.Ir.Qvm Midfall.Gen.Quotient

variable {p : ℕ}

/-! ### What `compile` returns -/

/-- **The parts of a compiled program.** `n` are the counts of the identities that are not gates,
    `code` is the code of the gates before the compaction. -/
structure Compiled (cs : ConstraintSystem (Fr p)) (deg : Nat) (L : QLayout) (forms : List Form)
    (P : Program p) (n : Counts) (code : List CInstr) : Prop where
  /-- The gates' identities. -/
  gate : gateIds cs L = .ok P.gates
  /-- The counts. -/
  count : countsOf cs deg = .ok n
  /-- One form for each gate identity. -/
  length : P.gates.length = forms.length
  /-- The inline gates come first. -/
  first : inlineFirst forms = true
  /-- The gaps. -/
  gap : P.gaps = gaps (fun _ => none) 0 (P.gates.map (·.target) ++ List.replicate n.total .main)
  /-- The tails. -/
  tail : P.tails = tails (selectorCols cs).length
    (P.gates.map (·.target) ++ List.replicate n.total .main)
  /-- The code of the gates, and the constant table. -/
  emitted : gatesC 0 (forms.zip (P.gates.zip P.gaps)) [] = .ok (code, P.consts)
  /-- The compaction. -/
  compacted : compact (code ++ tailC n) = .ok P.code
  /-- No instruction is refused. -/
  accepted : ∀ i ∈ P.code, refusal i = none
  /-- The largest power. -/
  power : P.maxPower = maxPower P.gaps P.tails
  /-- The number of native gates. -/
  native : P.natives = forms.count .native

/-- A test that ends with an error did not fail. -/
theorem ite_ok {ε α : Type} {c : Prop} [Decidable c] {e : ε} {x : Except ε α} {a : α}
    (h : (if c then .error e else x) = .ok a) : ¬ c ∧ x = .ok a := by
  split at h
  · cases h
  · next hc => exact ⟨hc, h⟩

/-- **`compile` succeeds only with a compiled program** that keeps the stack discipline. -/
theorem compiled {cs : ConstraintSystem (Fr p)} {deg : Nat} {L : QLayout} {forms : List Form}
    {P : Program p} (h : compile cs deg L forms = .ok P) :
    ∃ n code, Compiled cs deg L forms P n code ∧ maxDepth 0 0 0 P.code = .ok P.maxStack := by
  obtain ⟨gates, h1, h⟩ := bind_ok h
  obtain ⟨n, h2, h⟩ := bind_ok h
  obtain ⟨h3, h⟩ := ite_ok h
  obtain ⟨h4, h⟩ := ite_ok h
  obtain ⟨⟨code, consts⟩, h5, h⟩ := bind_ok h
  obtain ⟨code', h6, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
  next h7 =>
  obtain ⟨d, h8, h⟩ := bind_ok h
  cases h
  exact ⟨n, code, ⟨h1, h2, not_not.1 h3, by simpa using h4, rfl, rfl, h5, h6,
    List.findSome?_eq_none_iff.1 (Option.eq_none_iff_forall_ne_some.2 h7), rfl, rfl⟩, h8⟩

/-! ### Identities -/

/-- **The gates' identities**, with the values `vs`. -/
def _root_.Midfall.Gen.Quotient.Program.items (P : Program p) (vs : List (Fr p)) : List (Item p) :=
  mkItems (P.gates.map (·.target)) P.gaps vs

/-- **Identities of the main accumulator.** -/
def onMain (vs : List (Fr p)) : List (Item p) := vs.map fun v => ⟨.main, none, v⟩

/-- The identities the loop adds. -/
def loopItems (l : List (Form × Item p)) : List (Item p) :=
  (l.filter fun x => decide (x.1 ≠ .inline)).map (·.2)

/-- The identities that native calls add, in the order of the calls. -/
def nativeItems (l : List (Form × Item p)) : List (Item p) :=
  (l.filter fun x => decide (x.1 = .native)).map (·.2)

/-- **What the native calls do to the accumulators**: call number `k` adds the `k`-th identity of
    `ids`; the family calls add the identities with the values `pv` and `lv`. -/
def nativeEffect (y : Fr p) (ids : List (Item p)) (pv lv : List (Fr p)) : NK → Accs p → Accs p
  | .ident k => Accs.foldAll y ids[k]?.toList
  | .perm => Accs.foldAll y (onMain pv)
  | .lookup => Accs.foldAll y (onMain lv)

/-- Call number `k` adds identity number `k`. -/
theorem nativeEffect_ident (y : Fr p) {ids : List (Item p)} (pv lv : List (Fr p)) {k : Nat}
    {i : Item p} (h : ids[k]? = some i) (A : Accs p) :
    nativeEffect y ids pv lv (.ident k) A = A.foldAll y [i] := by rw [nativeEffect, h]; rfl

/-- The number of native identities. -/
theorem nativeItems_length {forms : List Form} : ∀ {l : List (Item p)}, l.length = forms.length →
    (nativeItems (forms.zip l)).length = forms.count .native := by
  induction forms with
  | nil => intro l hl; rfl
  | cons f fs ih =>
    intro l hl
    cases l with
    | nil => cases hl
    | cons i l =>
      have ih := ih (l := l) (by simpa using hl)
      unfold nativeItems at ih ⊢
      by_cases hf : f = .native <;> simp_all

/-- The loop adds the identities after the inline ones. -/
theorem loopItems_eq {forms : List Form} (h : inlineFirst forms = true) : ∀ {l : List (Item p)},
    l.length = forms.length → loopItems (forms.zip l) = l.drop (forms.count .inline) := by
  induction forms with
  | nil => intro l hl; rw [List.eq_nil_of_length_eq_zero hl]; rfl
  | cons f fs ih =>
    intro l hl
    cases l with
    | nil => cases hl
    | cons i l =>
      have hl' : l.length = fs.length := by simpa using hl
      by_cases hf : f = .inline
      · subst hf
        simpa [loopItems] using ih (by simpa [inlineFirst] using h) hl'
      · have ha : ∀ g ∈ f :: fs, g ≠ .inline := by
          simpa [inlineFirst, List.dropWhile_cons, hf] using h
        rw [List.count_eq_zero.2 fun hm => ha _ hm rfl, List.drop_zero, loopItems,
          List.filter_eq_self.2 fun x hx => by simpa using ha _ (List.of_mem_zip hx).1]
        exact List.map_snd_zip (by simp [hl'])

/-- **The identities of all families are the gates' and those of the main accumulator.** -/
theorem mkItems_main (ts : List Target) : ∀ (last : Last) (n : Nat) (vs ws : List (Fr p)),
    ts.length = vs.length →
    mkItems (ts ++ List.replicate ws.length .main)
      (gaps last n (ts ++ List.replicate ws.length .main)) (vs ++ ws) =
    mkItems ts (gaps last n (ts ++ List.replicate ws.length .main)) vs ++ onMain ws := by
  induction ts with
  | nil =>
    intro last n vs ws h
    obtain rfl := List.eq_nil_of_length_eq_zero h.symm
    simp only [List.nil_append, mkItems, List.zip_nil_left, List.map_nil]
    induction ws generalizing n with
    | nil => rfl
    | cons w ws ih =>
      simpa [List.replicate_succ, gaps, onMain, Last.gap, Last.set] using ih (n + 1)
  | cons t ts ih =>
    intro last n vs ws h
    cases vs with
    | nil => cases h
    | cons v vs => simpa [mkItems, gaps] using ih (last.set t n) (n + 1) vs ws (by simpa using h)

section
variable [Fact (Nat.Prime p)] {M : Machine p} {O : Operands}

/-! ### The code of the identities -/

/-- **The code of one identity** adds its value to the accumulators, from an empty stack to an empty
    stack. -/
theorem identityC_ok (S : Setting M O) {g : GateId p} {gap : Option Nat}
    (hg : g.expr.AllMem O.mem)
    (hf : ∀ s, g.target = .sel s → s ≤ 255 → gap.getD 0 ≤ 65535 → O.fold s (gap.getD 0))
    (A : Accs p) : Moves M O (identityC g gap) ⟨[], A⟩
      ⟨[], A.fold M.y g.target gap (g.expr.den M.mem)⟩ := by
  refine (emitC_ok S _ hg [] A).seq fun T T' code h hm => ?_
  obtain ⟨i, hi, h⟩ := bind_ok h
  cases h
  refine ⟨List.prefix_rfl, fun _ => ?_⟩
  unfold foldI at hi
  split at hi
  · next ht => cases hi; exact ⟨by simp [CInstr.Ok], by rw [ht]; rfl⟩
  · next s ht =>
    obtain ⟨h1, hi⟩ := ite_ok hi
    obtain ⟨h2, hi⟩ := ite_ok hi
    cases hi
    exact ⟨List.forall_mem_singleton.2 (hf s ht (by omega) (by omega)), by rw [ht]; rfl⟩

/-- The identities of a list of gates with their forms and gaps. -/
def tagged (v : QMem → Fr p) (gs : List (Form × GateId p × Option Nat)) : List (Form × Item p) :=
  gs.map fun x => (x.1, ⟨x.2.1.target, x.2.2, x.2.1.expr.den v⟩)

/-- **The code of the gates**, from native number `k` on. `hn`: native call number `k + j` adds the
    `j`-th native identity of the list. -/
theorem gatesC_ok (S : Setting M O) : ∀ (gs : List (Form × GateId p × Option Nat)) (k : Nat)
    (A : Accs p), (∀ x ∈ gs, x.2.1.expr.AllMem O.mem) →
    (∀ x ∈ gs, ∀ s, x.2.1.target = .sel s → s ≤ 255 → x.2.2.getD 0 ≤ 65535 →
      O.fold s (x.2.2.getD 0)) →
    (∀ j i, (nativeItems (tagged M.mem gs))[j]? = some i →
      (k + j ≤ 65535 → O.native (.ident (k + j))) ∧
        ∀ A, M.nat (.ident (k + j)) A = A.foldAll M.y [i]) →
    Moves M O (gatesC k gs) ⟨[], A⟩ ⟨[], A.foldAll M.y (loopItems (tagged M.mem gs))⟩ := by
  intro gs
  induction gs with
  | nil =>
    intro k A _ _ _ T T' code h _
    cases h
    exact ⟨List.prefix_rfl, fun _ => ⟨by simp, rfl⟩⟩
  | cons x gs ih =>
    obtain ⟨f, g, gap⟩ := x
    intro k A hm hf hn
    obtain ⟨hm1, hm2⟩ := List.forall_mem_cons.1 hm
    obtain ⟨hf1, hf2⟩ := List.forall_mem_cons.1 hf
    cases f with
    | inline => exact ih k A hm2 hf2 hn
    | bytecode => exact (identityC_ok S hm1 hf1 A).seq (ih k _ hm2 hf2 hn)
    | native =>
      obtain ⟨h1, h2⟩ := hn 0 ⟨g.target, gap, g.expr.den M.mem⟩ rfl
      refine Moves.seq (s' := ⟨[], A.foldAll M.y [⟨g.target, gap, g.expr.den M.mem⟩]⟩) ?_
        (ih (k + 1) _ hm2 hf2 fun j i h => ?_)
      · unfold nativeC
        split
        · intro T T' code h; cases h
        · exact Moves.one (i := .base (.native (.ident k))) (fun _ => h1 (by omega))
            fun _ => by rw [← h2]; rfl
      · rw [show k + 1 + j = k + (j + 1) by omega]; exact hn (j + 1) i h

omit [Fact (Nat.Prime p)] in
/-- One family's call adds its identities; without identities there is no call. -/
theorem familyC_ok {n : Nat} {k : NK} {vs : List (Fr p)} (hv : vs.length = n)
    (hn : n ≠ 0 → O.native k ∧ ∀ A, M.nat k A = A.foldAll M.y (onMain vs)) (A : Accs p) :
    (∀ i ∈ (if n = 0 then [] else [CInstr.base (.native k)]), i.Ok O) ∧
    M.run ⟨[], A⟩ (if n = 0 then [] else [.base (.native k)]) =
      some ⟨[], A.foldAll M.y (onMain vs)⟩ := by
  split
  · next h => rw [List.eq_nil_of_length_eq_zero (hv.trans h)]; exact ⟨by simp, rfl⟩
  · next h =>
    obtain ⟨h1, h2⟩ := hn h
    exact ⟨List.forall_mem_singleton.2 h1, by rw [← h2]; rfl⟩

/-! ### The program -/

omit [Fact (Nat.Prime p)] in
/-- The gaps of the gates are at most the largest power. -/
theorem gap_le {P : Program p} {cs : ConstraintSystem (Fr p)} {deg : Nat} {L : QLayout}
    {forms : List Form} {n : Counts} {code : List CInstr} (C : Compiled cs deg L forms P n code)
    {g : Option Nat} (h : g ∈ P.gaps) : g.getD 0 ≤ P.maxPower := by
  have hm : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (max a b)
      exact ⟨by simp only [List.foldl_cons]; omega,
        List.forall_mem_cons.2 ⟨by simp only [List.foldl_cons]; omega, h2⟩⟩
  cases g with
  | none => exact Nat.zero_le _
  | some g =>
    rw [C.power]
    exact (hm _ 0).2 g (List.mem_append_left _ (List.mem_filterMap.2 ⟨_, h, rfl⟩))

omit [Fact (Nat.Prime p)] in
/-- There is one item for each form. -/
theorem items_length {P : Program p} {cs : ConstraintSystem (Fr p)} {deg : Nat} {L : QLayout}
    {forms : List Form} {n : Counts} {code : List CInstr} (C : Compiled cs deg L forms P n code)
    {vs : List (Fr p)} (hv : vs.length = P.gates.length) : (P.items vs).length = forms.length := by
  have hg : ∀ (ts : List Target) (last : Last) (n : Nat), (gaps last n ts).length = ts.length := by
    intro ts; induction ts with
    | nil => intros; rfl
    | cons t ts ih => intros; simp [gaps, ih]
  simp only [Program.items, mkItems, List.length_map, List.length_zip, C.gap, hg,
    List.length_append, hv, ← C.length]
  omega

/-- **The program is correct on scalars.**

    In words: from an empty stack and the accumulators `A`, the program ends with an empty stack and
    the accumulators to which every identity of the loop is added, in order: the gates after the
    inline ones, then the permutation identities, then the lookup identities. All operands are in
    range.

    Hypotheses:
    * `S`: a scalar fits a word; one-byte positions of the table are allowed operands.
    * `C`: from `compiled`.
    * `ht`: the machine's constant table starts with the program's.
    * `hm`: every memory operand of a gate with a two-byte address is allowed (from the lowering).
    * `hf`: a bucket and a gap in the compiler's bounds are allowed operands.
    * `hn`, `np`, `nl`: what the native calls do (the generated native code).

    What it does not say: anything about words and memory (`Run.lean`), or that `compile` succeeds.

    Used by `compile_correct` (`Correct.lean`) for the values, and by `compile_wf` for the
    operands. -/
theorem compile_run (S : Setting M O) {cs : ConstraintSystem (Fr p)} {deg : Nat} {L : QLayout}
    {forms : List Form} {P : Program p} {n : Counts} {code : List CInstr}
    (C : Compiled cs deg L forms P n code) (ht : P.consts <+: M.table)
    (hm : ∀ g ∈ P.gates, g.expr.AllMem O.mem)
    (hf : ∀ g ∈ P.gates, ∀ s, g.target = .sel s → s ≤ 255 → ∀ i, i ≤ P.maxPower → i ≤ 65535 →
      O.fold s i)
    {pv lv : List (Fr p)} (hp : pv.length = n.perm) (hl : lv.length = n.lookup)
    (hn : ∀ k i, (nativeItems (forms.zip (P.items (P.gates.map fun g => g.expr.den M.mem))))[k]? =
      some i → (k ≤ 65535 → O.native (.ident k)) ∧ ∀ A, M.nat (.ident k) A = A.foldAll M.y [i])
    (np : n.perm ≠ 0 → O.native .perm ∧ ∀ A, M.nat .perm A = A.foldAll M.y (onMain pv))
    (nl : n.lookup ≠ 0 → O.native .lookup ∧ ∀ A, M.nat .lookup A = A.foldAll M.y (onMain lv))
    (A : Accs p) :
    (∀ i ∈ P.code, i.Ok O) ∧ M.run ⟨[], A⟩ P.code = some ⟨[], A.foldAll M.y
      ((P.items (P.gates.map fun g => g.expr.den M.mem)).drop (forms.count .inline) ++ onMain pv ++
        onMain lv)⟩ := by
  -- Strategy: the code before the compaction is that of the gates and the two calls; the
  -- compaction keeps the run and the operands.
  have hz : tagged M.mem (forms.zip (P.gates.zip P.gaps)) =
      forms.zip (P.items (P.gates.map fun g => g.expr.den M.mem)) := by
    have : P.items (P.gates.map fun g => g.expr.den M.mem) =
        (P.gates.zip P.gaps).map fun x => ⟨x.1.target, x.2, x.1.expr.den M.mem⟩ := by
      unfold Program.items mkItems
      generalize P.gaps = gs
      induction P.gates generalizing gs with
      | nil => rfl
      | cons g l ih => cases gs with
        | nil => rfl
        | cons a gs => simp [ih gs]
    rw [this, List.zip_map_right]; rfl
  have hlen := items_length C (vs := P.gates.map fun g => g.expr.den M.mem) (by simp)
  have R := compact_ok (M := M) (O := O) C.compacted C.accepted
  have hmem : ∀ x ∈ forms.zip (P.gates.zip P.gaps), x.2.1 ∈ P.gates ∧ x.2.2 ∈ P.gaps :=
    fun x hx => List.of_mem_zip (List.of_mem_zip hx).2
  obtain ⟨-, h⟩ := gatesC_ok S _ 0 A (fun x hx => hm _ (hmem x hx).1)
    (fun x hx s hs h8 hg => hf _ (hmem x hx).1 s hs h8 _ (gap_le C (hmem x hx).2) hg)
    (fun j i h => by rw [Nat.zero_add]; exact hn j i (hz ▸ h)) C.emitted
    fun i hi => R.meant i (List.mem_append_left _ hi)
  obtain ⟨o1, r1⟩ := h ht
  obtain ⟨o2, r2⟩ := familyC_ok hp np
    (A.foldAll M.y (loopItems (tagged M.mem (forms.zip (P.gates.zip P.gaps)))))
  obtain ⟨o3, r3⟩ := familyC_ok hl nl
    ((A.foldAll M.y (loopItems (tagged M.mem (forms.zip (P.gates.zip P.gaps))))).foldAll M.y
      (onMain pv))
  refine ⟨R.ok fun i hi => (List.mem_append.1 hi).elim (o1 i) fun hi =>
    (List.mem_append.1 hi).elim (o2 i) (o3 i), R.run _ _ ?_⟩
  rw [run_append, r1, foldAll_append, foldAll_append, ← loopItems_eq C.first hlen, ← hz,
    Option.bind_some, tailC, run_append, r2]
  exact r3

/-- **The accumulators at the end, as sums of powers of `y`.**

    In words: fold all identities from zero: the gates with the values `vs`, then the values `ws` of
    the permutation, lookup and trash identities, all to the main accumulator. Then the main
    accumulator is the batched sum of its identities, and so is each bucket after its tail: each
    value has the factor `y` to the number of identities after it.

    Hypotheses: `C`: from `compiled`. `hv`, `hw`: one value for each identity.

    What it does not say: who folds what: the inline gates are folded before the loop, the trash
    identities after it.

    Used by `compile_groups` (`Correct.lean`), with `grouped_spec`. -/
theorem program_closed {cs : ConstraintSystem (Fr p)} {deg : Nat} {L : QLayout}
    {forms : List Form} {P : Program p} {n : Counts} {code : List CInstr}
    (C : Compiled cs deg L forms P n code) (y : Fr p) {vs ws : List (Fr p)}
    (hv : vs.length = P.gates.length) (hw : ws.length = n.total) :
    let ids := (P.gates.map (·.target)).zip vs ++ ws.map fun w => (Target.main, w)
    let A := Accs.zero.foldAll y (P.items vs ++ onMain ws)
    A.main = batched y .main ids ∧
    ∀ s t, P.tails[s]? = some t → A.bucket s * y ^ t = batched y (.sel s) ids := by
  have h1 : ((P.gates.map (·.target)).zip vs ++ ws.map fun w => (Target.main, w)).map (·.1) =
      P.gates.map (·.target) ++ List.replicate ws.length .main := by
    rw [List.map_append, List.map_fst_zip (by simp [hv]), List.map_map]
    congr 1
    induction ws with
    | nil => rfl
    | cons w ws ih => simp [List.replicate_succ]
  have h2 : ((P.gates.map (·.target)).zip vs ++ ws.map fun w => (Target.main, w)).map (·.2) =
      vs ++ ws := by
    rw [List.map_append, List.map_snd_zip (by simp [hv]), List.map_map]
    simp
  have h := folded y ((P.gates.map (·.target)).zip vs ++ ws.map fun w => (Target.main, w))
    (selectorCols cs).length
  rw [h1, h2, mkItems_main _ _ _ _ _ (by simp [hv])] at h
  rw [Program.items, C.gap, C.tail, ← hw]
  exact h

end

end Midfall.Proofs.Quotient
