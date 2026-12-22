import Midfall.Proofs.Coverage.Sections.PlanOk
import Midfall.Proofs.Quotient.Total
import Midfall.Proofs.Lowering.Assemble

/-!
# Midfall.Proofs.Coverage.Sections.QuotientSize: how large the quotient's program can be

## Purpose
The contract's memory holds the state and the stack of the quotient's interpreter, and its key holds
the program. The planner computes their sizes from the compiled program. This file bounds them by
numbers of the key, for the bound on memory (`docs/COVERAGE.md` §3). Layer: coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `sizes_le`: **the powers of `y` and the stack** are bounded by `keyTerms` and by the length of the
  program.
* `advice_addr`: **if some gate reads an advice cell, the evaluation of an advice query is below
  `2^16`**, because the program has two bytes for an address. This bounds everything that is in
  memory before the evaluations: the proof, the public inputs, the key and its program.
* `sizes_empty`: a key without gate polynomials has a program of at most 32 bytes.

## Proof strategy
Each number is followed through the compiler. The largest power is a distance between two
identities, so it is at most the number of identities. The stack grows by at most one word per
instruction, and an instruction has at least one byte. The scratch of the permutation and of the
lookups counts columns and inputs. An address of a gate comes from a leaf of its polynomial, by
induction on the polynomial.

## Assumptions
None.

## Not covered
The length of the program: it is bounded by the addresses, in
`Midfall.Proofs.Coverage.Sections.Facts`.

## References
`Midfall/Gen/Plan/Quotient/Parts.lean` (`sizesOf`, `gatesInRange`), `Fold.lean`, `Program.lean`;
Rust `proofs/solidity-verifier/src/lowering/quotient.rs:249-272`, `:1335-1351`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall.Halo2 Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Spec
open Midfall.Proofs.Quotient (mapM_ok gaps_lt ite_ok compiled)
open Midfall.Reference

/-! ### Small facts about lists and numbers -/

/-- A walk that succeeds has one result per element. -/
theorem mapM_len {ε α β : Type} {f : α → Except ε β} {l : List α} {r : List β}
    (h : l.mapM f = .ok r) : r.length = l.length := (mapM_ok h).length_eq.symm

section
variable {p : ℕ}

/-- A quotient rounded up is at most the dividend. -/
theorem ceil_le {a b : Nat} (h : 1 ≤ b) : (a + b - 1) / b ≤ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.div_eq_of_lt (by omega)]
  · refine Nat.div_le_of_le_mul ?_
    have := Nat.mul_le_mul ha h
    zify [show 1 ≤ a + b by omega] at *
    nlinarith

/-! ### The addresses of the gates -/

/-- **A polynomial that reads an advice cell has the address of an advice evaluation** among its
    addresses, once lowered. By induction on the polynomial. -/
theorem lowerN_reads {cs : ConstraintSystem (Fr p)} {L : QLayout} : ∀ {e : Expression (Fr p)}
    {x : NExpr}, lowerN cs L e = .ok x → e.readsAdvice = true →
    ∃ c rot a, L.advice c rot = some a ∧ a ∈ x.addrs := by
  intro e
  induction e with
  | constant c => simp [Expression.readsAdvice]
  | selector c => simp [Expression.readsAdvice]
  | fixed c => simp [Expression.readsAdvice]
  | «instance» c => simp [Expression.readsAdvice]
  | challenge c => simp [Expression.readsAdvice]
  | advice q =>
      intro x h _
      simp only [lowerN, queryN, evalWord] at h
      split at h
      · cases ha : L.advice q.columnIndex q.rotation.int with
        | none => simp [ha, Except.map] at h
        | some a =>
            simp only [ha, Except.map, Except.ok.injEq] at h
            exact ⟨_, _, a, ha, by simp [← h, NExpr.addrs]⟩
      · cases h
  | negated a ih =>
      intro x h hr
      obtain ⟨y, hy, h⟩ := bind_ok h
      cases h
      obtain ⟨c, r, a, h1, h2⟩ := ih hy hr
      exact ⟨c, r, a, h1, h2⟩
  | scaled a s ih =>
      intro x h hr
      obtain ⟨y, hy, h⟩ := bind_ok h
      cases h
      obtain ⟨c, r, a, h1, h2⟩ := ih hy hr
      exact ⟨c, r, a, h1, h2⟩
  | sum a b iha ihb =>
      intro x h hr
      obtain ⟨y, hy, h⟩ := bind_ok h
      obtain ⟨z, hz, h⟩ := bind_ok h
      cases h
      simp only [Expression.readsAdvice, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · obtain ⟨c, r, a, h1, h2⟩ := iha hy hr
        exact ⟨c, r, a, h1, by simp [NExpr.addrs, h2]⟩
      · obtain ⟨c, r, a, h1, h2⟩ := ihb hz hr
        exact ⟨c, r, a, h1, by simp [NExpr.addrs, h2]⟩
  | product a b iha ihb =>
      intro x h hr
      obtain ⟨y, hy, h⟩ := bind_ok h
      obtain ⟨z, hz, h⟩ := bind_ok h
      cases h
      simp only [Expression.readsAdvice, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · obtain ⟨c, r, a, h1, h2⟩ := iha hy hr
        exact ⟨c, r, a, h1, by simp [NExpr.addrs, h2]⟩
      · obtain ⟨c, r, a, h1, h2⟩ := ihb hz hr
        exact ⟨c, r, a, h1, by simp [NExpr.addrs, h2]⟩

/-- **If the program compiles and some gate reads an advice cell, an advice evaluation has a
    two-byte address.** The compiler refuses a gate with a longer address (`gatesInRange`). -/
theorem advice_addr {cs : ConstraintSystem (Fr p)} {deg : Nat} {W : QWords}
    {c : Program p × List (Form × NExpr)} (h : quotientProgram cs deg W = .ok c)
    (hr : gatesReadAdvice cs = true) :
    ∃ col rot a, W.advice col rot = some a ∧ a < 0x10000 := by
  obtain ⟨es, he, h⟩ := bind_ok h
  obtain ⟨_, hg, -⟩ := bind_ok h
  have hg : ∀ a ∈ es.flatMap NExpr.addrs, 0x100 ≤ a ∧ a < 0x10000 := by
    simp only [gatesInRange] at hg
    split at hg
    · rename_i hf
      intro a ha
      have := List.find?_eq_none.1 hf a ha
      simpa using this
    · cases hg
  simp only [gatesReadAdvice, List.any_eq_true] at hr
  obtain ⟨g, hg1, e, he1, hr⟩ := hr
  have hm : e ∈ cs.gates.toList.flatMap (·.polys.toList) := List.mem_flatMap.2 ⟨g, hg1, he1⟩
  obtain ⟨x, hx, hl⟩ : ∃ x ∈ es, liftQ (lowerN cs W.toQLayout e) = .ok x := by
    have := mapM_ok he
    clear hg he h hg1 he1
    generalize cs.gates.toList.flatMap (·.polys.toList) = l at this hm
    clear * - this hm
    induction this with
    | nil => simp at hm
    | cons h1 _ ih =>
        rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨_, by simp, h1⟩
        · obtain ⟨x, hx, h2⟩ := ih hm
          exact ⟨x, by simp [hx], h2⟩
  obtain ⟨col, rot, a, h1, h2⟩ := lowerN_reads (mapError_ok hl) hr
  exact ⟨col, rot, a, h1, (hg a (List.mem_flatMap.2 ⟨x, hx, h2⟩)).2⟩

/-! ### The stack and the powers -/

/-- An instruction has at least one byte. -/
theorem encode_pos (i : CInstr) : 1 ≤ i.encode.length := by
  cases i with
  | base i => cases i <;> simp [CInstr.encode, QInstr.encode]
  | _ => simp [CInstr.encode]

/-- A program has at least as many bytes as instructions. -/
theorem code_le_bytes (P : Program p) : P.code.length ≤ P.bytes.length := by
  simp only [Program.bytes, encodeC]
  generalize P.code = l
  induction l with
  | nil => simp
  | cons i l ih =>
      have := encode_pos i
      simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- The stack grows by at most one word per instruction. -/
theorem maxDepth_le : ∀ {l : List CInstr} {n d m k : Nat}, maxDepth n d m l = .ok k →
    k ≤ max m (d + l.length)
  | [], n, d, m, k, h => by
      simp only [maxDepth] at h
      split at h
      · cases h; exact le_max_left _ _
      · cases h
  | i :: l, n, d, m, k, h => by
      simp only [maxDepth] at h
      split at h
      · rename_i d' hd
        have h1 := maxDepth_le h
        have h2 : d' ≤ d + 1 := by
          unfold stepDepth at hd
          split at hd <;> (try split at hd) <;> simp at hd <;> omega
        simp only [List.length_cons]; omega
      · cases h

/-- **The largest power of `y` is at most the number of identities.** -/
theorem maxPower_le (t : List Target) (b : Nat) : maxPower (gaps (fun _ => none) 0 t) (tails b t) ≤
    t.length := by
  refine foldl_max_le (Nat.zero_le _) fun x hx => ?_
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨g, hg, hx⟩ := List.mem_filterMap.1 hx
    have := (gaps_lt t (fun _ => none) 0).2 g hg
    simp only [id] at hx
    rw [hx] at this; simp at this; omega
  · simp only [tails, List.mem_map] at hx
    obtain ⟨s, -, rfl⟩ := hx
    split <;> omega

/-- The identities of the permutation argument: at most two per column, and one. -/
theorem perm_count_le {deg cols n : Nat} (h : permCount deg cols = .ok n) : n ≤ 2 * cols + 1 := by
  unfold permCount at h
  split at h
  · cases h
  · split at h
    · cases h; omega
    · cases h
      have : (cols + (deg - 2) - 1) / (deg - 2) ≤ cols := ceil_le (by omega)
      omega

/-- A lookup has at most as many chunks as inputs. -/
theorem numChunks_le {F : Type} {l : LogupBatchedArgument F} {deg n : Nat}
    (h : l.numChunks deg = .ok n) : n ≤ l.inputExpressions.size := by
  obtain ⟨nb, -, h⟩ := bind_ok h
  by_cases h0 : nb = 0
  · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [h0, ite_false] at h
    cases h
    exact ceil_le (by omega)

/-- One identity per gate polynomial. -/
theorem gateIds_len {cs : ConstraintSystem (Fr p)} {L : QLayout} {gs : List (GateId p)}
    (h : gateIds cs L = .ok gs) : gs.length = (cs.gates.toList.map (·.polys.size)).sum := by
  obtain ⟨gg, hg, h⟩ := bind_ok h
  cases h
  have := mapM_ok hg
  rw [List.length_flatten]
  congr 1
  generalize cs.gates.toList = l at this
  clear * - this
  induction this with
  | nil => rfl
  | cons h1 _ ih =>
      obtain ⟨t, -, h1⟩ := bind_ok h1
      simp only [List.map_cons, ih, mapM_len h1, Array.length_toList]

/-- Two lists in step: the sums compare as the elements do. -/
theorem sum_forall₂ {α β : Type} {R : α → β → Prop} {f : α → Nat} {g : β → Nat} {l : List α}
    {r : List β} (h : List.Forall₂ R l r) (hR : ∀ a b, R a b → g b ≤ f a) :
    (r.map g).sum ≤ (l.map f).sum := by
  induction h with
  | nil => simp
  | cons h1 _ ih => simp only [List.map_cons, List.sum_cons]; have := hR _ _ h1; omega

/-- **The identities that are not gates**: of the permutation, the lookups and the trash
    arguments. -/
theorem counts_le {cs : ConstraintSystem (Fr p)} {deg : Nat} {c : Counts}
    (h : countsOf cs deg = .ok c) : c.total ≤ 2 * cs.permutation.columns.size + 1 +
      ((cs.lookups.toList.map (·.inputExpressions.size)).sum + 2 * cs.lookups.size) +
      cs.trashcans.size := by
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨ls, hl, h⟩ := bind_ok h
  cases h
  have h1 := perm_count_le ha
  have h2 : ls.sum ≤ (cs.lookups.toList.map (·.inputExpressions.size)).sum +
      2 * cs.lookups.size := by
    have := sum_forall₂ (f := fun x : LogupBatchedArgument (Fr p) × Nat =>
      x.1.inputExpressions.size + 2) (g := id) (mapM_ok hl) (by
        rintro ⟨l, i⟩ b hb
        simp only [lookupCount] at hb
        split at hb
        · rename_i n hn
          cases hb
          have := numChunks_le hn
          simp only [id]; omega
        · cases hb)
    rw [List.map_id] at this
    refine this.trans (le_of_eq ?_)
    have h3 : cs.lookups.toList.zipIdx.map (fun x => x.1.inputExpressions.size + 2) =
        cs.lookups.toList.map (fun l => l.inputExpressions.size + 2) := by
      conv_rhs => rw [← List.zipIdx_map_fst 0 cs.lookups.toList]
      rw [List.map_map]; rfl
    rw [h3, List.sum_map_add]
    simp [Nat.mul_comm]
  simp only [Counts.total]
  omega

/-- **The two numbers of a compiled program**: its largest power, and the depth of its stack. -/
theorem compile_le {cs : ConstraintSystem (Fr p)} {deg : Nat} {L : QLayout} {forms : List Form}
    {P : Program p} (h : compile cs deg L forms = .ok P) :
    P.maxPower ≤ 2 * keyTerms cs + 1 ∧ P.maxStack ≤ P.bytes.length := by
  obtain ⟨c, code, hc, hd⟩ := compiled h
  constructor
  · rw [hc.power, hc.gap, hc.tail]
    refine (maxPower_le _ _).trans ?_
    have h1 := gateIds_len hc.gate
    have h2 := counts_le hc.count
    simp only [List.length_append, List.length_map, List.length_replicate, keyTerms]
    omega
  · have h1 := code_le_bytes P
    have h2 := maxDepth_le hd
    omega

/-! ### The scratch of the native parts, and all sizes -/

/-- The scratch of the permutation counts columns and products. -/
theorem perm_scratch {cs : ConstraintSystem (Fr p)} {deg : Nat} {W : QWords} {a : PermPlan}
    (h : permPlan cs deg W = .ok a) : a.scratchWords ≤ 5 * keyTerms cs + 1 := by
  obtain ⟨vals, hv, h⟩ := bind_ok h
  have h1 := mapM_len hv
  obtain ⟨h0, h⟩ := ite_ok h
  obtain ⟨h2, h⟩ := ite_ok h
  obtain ⟨h3, h⟩ := ite_ok h
  rw [not_not] at h2 h3
  cases h
  have h4 := ceil_le (a := cs.permutation.columns.toList.length) (b := deg - 2) (by omega)
  simp only [PermPlan.scratchWords, PermPlan.kDelta, PermPlan.kLast, PermPlan.kNext, PermPlan.kCur,
    PermPlan.n, PermPlan.m, List.length_map, h1, h3, keyTerms]
  simp only [Array.length_toList] at h4 ⊢
  omega

/-- A chunk is at most as long as the list it was cut from. -/
theorem rustChunks_go_le {α : Type} (N : Nat) : ∀ (fuel n : Nat) (xs : Array α)
    (acc : Array (Array α)), xs.size ≤ N → (∀ c ∈ acc, c.size ≤ N) →
    ∀ c ∈ rustChunks.go fuel n xs acc, c.size ≤ N
  | 0, _, _, _, _, h => h
  | fuel + 1, n, xs, acc, hx, h => by
      simp only [rustChunks.go]
      split
      · exact h
      · refine rustChunks_go_le N fuel n _ _ (by simp; omega) ?_
        intro c hc
        rcases Array.mem_push.1 hc with hc | rfl
        · exact h c hc
        · simp; omega

/-- The scratch of the lookups counts the inputs of the largest chunk. -/
theorem lookup_scratch {cs : ConstraintSystem (Fr p)} {deg : Nat} {W : QWords}
    {ls : List LookupPlan} (h : lookupPlans cs deg W = .ok ls) :
    lookupScratchWords ls ≤ 3 * (keyTerms cs + 1) := by
  obtain ⟨-, h⟩ := ite_ok h
  have hm := mapM_ok h
  have key : ∀ l ∈ ls, ∀ c ∈ l.chunks, c.length ≤ keyTerms cs := by
    intro l hl c hc
    obtain ⟨⟨⟨a, w⟩, i⟩, ha, hx⟩ := Quotient.forall₂_mem hm l hl
    have ha : a ∈ cs.lookups.toList := (List.of_mem_zip (List.fst_mem_of_mem_zipIdx ha)).1
    have hs : a.inputExpressions.size ≤ keyTerms cs := by
      have := List.single_le_sum (l := cs.lookups.toList.map (·.inputExpressions.size))
        (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ha)
      simp only [keyTerms]; omega
    refine le_trans ?_ hs
    change lookupPlan cs deg W i a w = .ok l at hx
    unfold lookupPlan at hx
    split at hx
    swap
    · cases hx
    rename_i b hb
    obtain ⟨_, he, hx⟩ := bind_ok hx
    cases he
    obtain ⟨cc, hcc, hx⟩ := bind_ok hx
    obtain ⟨-, hx⟩ := ite_ok hx
    obtain ⟨t, -, hx⟩ := bind_ok hx
    obtain ⟨s, -, hx⟩ := bind_ok hx
    cases hx
    obtain ⟨ins, hi, hy⟩ := Quotient.forall₂_mem (mapM_ok hcc) c hc
    rw [mapM_len hy, Array.length_toList]
    obtain ⟨nb, -, hb⟩ := bind_ok hb
    obtain ⟨ch, hch, hb⟩ := bind_ok hb
    cases hb
    obtain ⟨-, hch⟩ := ite_ok hch
    cases hch
    exact rustChunks_go_le _ _ _ _ _ le_rfl (by simp) ins (Array.mem_toList_iff.1 hi)
  have : maxParallel ls ≤ keyTerms cs + 1 := by
    unfold maxParallel
    have hk : ∀ k ∈ ls.flatMap (fun l => l.chunks.map List.length), k ≤ keyTerms cs + 1 := by
      intro k hk
      obtain ⟨l, hl, hk⟩ := List.mem_flatMap.1 hk
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      have := key l hl c hc; omega
    split
    · omega
    · rename_i k ks he
      rw [he] at hk
      exact foldl_max_le (hk k (by simp)) fun x hx => hk x (by simp [hx])
  simp only [lookupScratchWords]; omega

/-- **The sizes of the quotient, bounded by the key**: the words of the powers of `y`, and the words
    of the stack, which is also the scratch of the native parts. Used for the end of memory. -/
theorem sizes_le {cs : ConstraintSystem (Fr p)} {deg : Nat} {W : QWords} {q : QuotientSizes}
    (h : quotientSizes cs deg W = .ok q) :
    q.powers ≤ 2 * keyTerms cs + 2 ∧ q.stack ≤ max q.len (5 * keyTerms cs + 3) := by
  obtain ⟨⟨P, gs⟩, hP, h⟩ := bind_ok h
  obtain ⟨perm, hp, h⟩ := bind_ok h
  obtain ⟨ls, hl, h⟩ := bind_ok h
  cases h
  obtain ⟨es, -, hP⟩ := bind_ok hP
  obtain ⟨_, -, hP⟩ := bind_ok hP
  obtain ⟨gs, -, hP⟩ := bind_ok hP
  obtain ⟨n, -, hP⟩ := bind_ok hP
  dsimp only at hP
  obtain ⟨P', hc, hP'⟩ := bind_ok hP
  cases hP'
  obtain ⟨h1, h2⟩ := compile_le hc
  have h3 := perm_scratch hp
  have h4 := lookup_scratch hl
  simp only [sizesOf, powerWords, scratchWords]
  constructor
  · split <;> omega
  · split <;> split <;> omega

/-! ### A key without gate polynomials -/

/-- The two calls for the permutation and the lookups have at most 32 bytes. -/
theorem tail_code (n : Counts) {code : List CInstr} (h : compact ([] ++ tailC n) = .ok code) :
    (encodeC code).length ≤ 32 := by
  unfold tailC at h
  split at h <;> split at h <;> cases h <;> decide

/-- **Without gate polynomials the program is only these calls**, and there are no constants. -/
theorem compile_empty {cs : ConstraintSystem (Fr p)} {deg : Nat} {L : QLayout} {forms : List Form}
    {P : Program p} (h : compile cs deg L forms = .ok P)
    (h0 : ∀ g ∈ cs.gates.toList, g.polys.size = 0) :
    P.consts = [] ∧ P.bytes.length ≤ 32 := by
  obtain ⟨n, code, hc, -⟩ := compiled h
  have hg : P.gates = [] := by
    apply List.length_eq_zero_iff.1
    rw [gateIds_len hc.gate]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      exact h0 g hg
  have hf : forms = [] := List.length_eq_zero_iff.1 (by rw [← hc.length, hg, List.length_nil])
  have he := hc.emitted
  rw [hf, List.zip_nil_left] at he
  simp only [gatesC, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  exact ⟨he.symm, tail_code n hc.compacted⟩

/-- The same for the sizes. Used for the end of memory, where the two-byte addresses say nothing. -/
theorem sizes_empty {cs : ConstraintSystem (Fr p)} {deg : Nat} {W : QWords} {q : QuotientSizes}
    (h : quotientSizes cs deg W = .ok q) (h0 : ∀ g ∈ cs.gates.toList, g.polys.size = 0) :
    q.consts = 0 ∧ q.len ≤ 32 := by
  obtain ⟨⟨P, gs⟩, hP, h⟩ := bind_ok h
  obtain ⟨perm, hp, h⟩ := bind_ok h
  obtain ⟨ls, hl, h⟩ := bind_ok h
  cases h
  obtain ⟨es, -, hP⟩ := bind_ok hP
  obtain ⟨_, -, hP⟩ := bind_ok hP
  obtain ⟨gs, -, hP⟩ := bind_ok hP
  obtain ⟨n, -, hP⟩ := bind_ok hP
  dsimp only at hP
  obtain ⟨P', hc, hP'⟩ := bind_ok hP
  cases hP'
  obtain ⟨h1, h2⟩ := compile_empty hc h0
  exact ⟨by simp only [sizesOf, h1, List.length_nil], h2⟩

end

end Midfall.Proofs.Coverage
