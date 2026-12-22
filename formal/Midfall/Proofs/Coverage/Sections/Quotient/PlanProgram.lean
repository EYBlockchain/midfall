import Midfall.Proofs.Coverage.Sections.Quotient.PlanWords

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.PlanProgram: buckets, gaps, gates of a planned program

## Purpose
The code around the interpreter's loop and the gates printed as Yul use numbers that the compiler
computed: buckets, powers of `y`, the number of native gates. This file proves that they are in
range, and that the interpreter's program is well formed, for every program the planner compiled.
Layer: coverage (SPEC §3).

## Main definitions
* `Made cs deg W P gs`: **the steps by which the planner made the program `P`** and the gates `gs`.

## Main statements
* `quotientProgram_made`: a successful `quotientProgram` has these steps.
* `Made.wf`: **the program passes the interpreter's test** (`Qvm.wf`).
* `Made.bucket`, `Made.gap`, `Made.tail`: buckets and powers are in range.
* `Made.powers`: without buckets there is no table of powers.
* `Made.ident_from`: every gate printed as Yul comes from a gate polynomial, and its bucket and
  power exist.
* `Made.natives`: **there are as many native gates as the program can call.**

## Proof strategy
`Compiled` (`Midfall.Proofs.Quotient.Program`) has the compiler's closed forms. A gap or a tail is
at most the largest power, and the table has one word more than that. A gate polynomial is lowered
twice, for the program and for the text, by two passes over the same list: so there are equally
many.

`Made.wf` is `compile_wf`; its hypotheses on the memory are proved as in `compilable_wf`, which
cannot be used because it asks for the test `compilable`, and here the program is known to exist.

## Assumptions
`Made.wf` needs that the key's payload does not end with the program. A key without any commitment
(no fixed column and no column in the permutation argument) fails that; the planner accepts it, and
the interpreter's reads of the program's last bytes would then leave the payload.

## Not covered
That the planner succeeds: `Midfall/Proofs/Coverage/Sections/QuotientPlan.lean`.

## References
`Midfall/Gen/Plan/Quotient/Program.lean`, `Fold.lean`, `Parts.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2
open Midfall.Proofs.Quotient

section
variable {p : ℕ} {cs : ConstraintSystem (Fr p)} {deg : Nat} {W : QWords} {P : Program p}
  {gs : List (Form × NExpr)}

/-- **The steps of `quotientProgram`.** -/
structure Made (cs : ConstraintSystem (Fr p)) (deg : Nat) (W : QWords) (P : Program p)
    (gs : List (Form × NExpr)) : Prop where
  /-- The gates' polynomials for the text, and the form of each. -/
  gates : ∃ es forms, gateExprs cs W = .ok es ∧ gs = forms.zip es ∧ es.length = P.gates.length ∧
    compile cs deg W.toQLayout forms = .ok P

/-- The passes over the gates' polynomials for the text and for the program give lists of the same
    length. -/
theorem gates_length {es : List NExpr} {ids : List (GateId p)} (he : gateExprs cs W = .ok es)
    (hg : gateIds cs W.toQLayout = .ok ids) : es.length = ids.length := by
  obtain ⟨gss, h1, hg⟩ := bind_ok hg
  cases hg
  rw [← (mapM_ok he).length_eq, List.length_flatten, List.length_flatMap]
  congr 1
  have h2 := mapM_ok h1
  clear h1 he hg
  generalize cs.gates.toList = l at h2
  induction h2 with
  | nil => rfl
  | cons h _ ih =>
    rw [List.map_cons, List.map_cons, ih]
    obtain ⟨t, -, h⟩ := bind_ok h
    rw [(mapM_ok h).length_eq]

/-- **A program that the planner compiled was made by these steps.** -/
theorem quotientProgram_made (h : quotientProgram cs deg W = .ok (P, gs)) : Made cs deg W P gs := by
  obtain ⟨es, he, h⟩ := bind_ok h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok h
  obtain ⟨ids, hg, h⟩ := bind_ok h
  obtain ⟨ns, -, h⟩ := bind_ok h
  obtain ⟨P', hc, h⟩ := bind_ok h
  cases h
  obtain ⟨n, code, C, -⟩ := compiled hc
  have := C.gate.symm.trans hg
  cases this
  exact ⟨es, _, he, rfl, gates_length he hg, hc⟩

/-- The compiler's closed forms. -/
theorem Made.compiled (h : Made cs deg W P gs) : ∃ forms n code, gs.map (·.1) = forms ∧
    gs.length = P.gates.length ∧ Compiled cs deg W.toQLayout forms P n code := by
  obtain ⟨es, forms, -, rfl, hl, hc⟩ := h.gates
  obtain ⟨n, code, C, -⟩ := Midfall.Proofs.Quotient.compiled hc
  have hf : forms.length = es.length := by rw [hl, C.length]
  exact ⟨forms, n, code, List.map_fst_zip hf.le, by rw [List.length_zip, hf, hl, Nat.min_self], C⟩

/-! ### Buckets and powers -/

/-- There is one tail for each simple selector. -/
theorem Made.buckets (h : Made cs deg W P gs) : P.tails.length = (selectorCols cs).length := by
  obtain ⟨_, n, code, -, -, C⟩ := h.compiled
  simp [C.tail, tails]

/-- **The bucket of a gate exists.** -/
theorem Made.bucket (h : Made cs deg W P gs) {g : GateId p} (hg : g ∈ P.gates) {s : Nat}
    (hs : g.target = .sel s) : s < P.tails.length := by
  obtain ⟨_, n, code, -, -, C⟩ := h.compiled
  rw [h.buckets]
  exact gateIds_sel C.gate g hg s hs

/-- A number that is not 0 and at most the largest power is in the table of powers. -/
theorem lt_powerWords {m k : Nat} (h : k ≤ m) (h0 : k ≠ 0) : k < powerWords m := by
  unfold powerWords; split <;> omega

/-- **The power for a gap is in the table.** -/
theorem Made.gap (h : Made cs deg W P gs) {g : Option Nat} (hg : g ∈ P.gaps)
    (h0 : g.getD 0 ≠ 0) : g.getD 0 < powerWords P.maxPower := by
  obtain ⟨_, n, code, -, -, C⟩ := h.compiled
  exact lt_powerWords (gap_le C hg) h0

/-- **The power for a tail is in the table.** -/
theorem Made.tail (h : Made cs deg W P gs) {t : Nat} (ht : t ∈ P.tails) (h0 : t ≠ 0) :
    t < powerWords P.maxPower := by
  obtain ⟨_, n, code, -, -, C⟩ := h.compiled
  refine lt_powerWords ?_ h0
  rw [C.power]
  exact (le_foldl_max _ 0).2 _ (List.mem_append_right _ ht)

/-- Without buckets no identity has a gap. -/
theorem gaps_none : ∀ (ts : List Target) (l : Last) (n : Nat), (∀ t ∈ ts, t = .main) →
    ∀ g ∈ gaps l n ts, g = none
  | [], _, _, _ => by simp [gaps]
  | t :: ts, l, n, h => by
      have h1 := h t List.mem_cons_self
      subst h1
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · rfl
      · exact gaps_none ts _ _ (fun t ht => h t (List.mem_cons_of_mem _ ht)) g hg

/-- **Without buckets there is no table of powers**: every identity goes to the main accumulator, so
    there are no gaps and no tails. -/
theorem Made.powers (h : Made cs deg W P gs) (h0 : P.tails.length = 0) :
    powerWords P.maxPower = 0 := by
  obtain ⟨_, n, code, -, -, C⟩ := h.compiled
  have ht : P.tails = [] := List.eq_nil_of_length_eq_zero h0
  have hm : ∀ g ∈ P.gaps, g = none := by
    rw [C.gap]
    refine gaps_none _ _ _ fun t ht => ?_
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ht
      cases e : g.target with
      | main => rfl
      | sel s => have := h.bucket hg e; omega
    · exact (List.mem_replicate.1 ht).2
  have h1 : P.gaps.filterMap id = [] := List.filterMap_eq_nil_iff.2 hm
  rw [C.power, ht, maxPower, h1]
  rfl

/-! ### The interpreter's program -/

/-- **The program passes the interpreter's test.** Hypotheses: `hq`: the interpreter has all its
    instructions. `hA`: the planner's test of the map. `hL`, `hy`: every address that a gate reads
    and that of `y` are in `data`. `hst`, `htop`: the stack's region, which ends below `2^32`.
    `hK`, `hK'`: the key's payload has whole words after the program, and at least one. -/
theorem Made.wf [Fact (Nat.Prime p)] (hp : p < 2 ^ 256) (h : Made cs deg W P gs)
    {prog : List QInstr} (hq : toQL P.code = some prog) {A : QuotientMap} {K : KeyWords}
    {perm : PermPlan} {ls : List LookupPlan}
    (hA : checkMap (interpCfg P A K) P.bytes.length (sizesOf P perm ls) A = .ok ())
    (hL : Places W.toQLayout (InMap A)) (hy : InMap A A.y) (hst : A.stack ≤ A.top)
    (htop : A.top < 2 ^ 32) (hK : 32 ≤ K.tail.size) (hK' : K.tail.size % 32 = 0) :
    Midfall.Ir.Qvm.wf (interpCfg P A K) prog = true := by
  -- Strategy: `compile_wf` for the program of the compiler; its hypotheses on addresses come from
  -- the planner's test of the map.
  obtain ⟨es, forms, -, -, -, hc⟩ := h.gates
  have hlen : P.bytes.length = qlen prog := by rw [qlen, toQL_encode hq]; rfl
  obtain ⟨hm, hroom⟩ := checkMap_ok hA hlen
  have hdat : ∀ q, InMap A q → InData (interpCfg P A K) (encodeProg prog).length q := by
    intro q hq
    have h1 := hq.dataAt hm.data
    obtain ⟨q1, q2, q3⟩ := hq
    have e1 := hm.dat
    simp only [DataAt, room, ← e1] at h1
    refine ⟨by rw [← qlen, ← e1]; exact q1, by rw [← qlen, ← e1]; exact q3, ?_⟩
    rw [← qlen, ← e1]; exact h1.1
  refine compile_wf hp hc hq (cfg := interpCfg P A K) ?_ ?_ ?_ h.buckets.ge le_rfl ?_ le_rfl
  · simp [interpCfg]
  · exact ⟨fun c r a e => hdat a (hL.fixed c r a e), fun c r a e => hdat a (hL.advice c r a e),
      fun c r a e => hdat a (hL.committed c r a e), fun i a e => hdat a (hL.challenge i a e)⟩
  · have hy' := (hdat _ hy).high
    rw [← qlen, ← hm.dat] at hy'
    simp only [QCfg.ok, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨?_, hy'⟩, hK⟩, hK'⟩
    rw [← qlen, QCfg.endAddr, ← hm.stack]
    change A.stack + 32 * ((A.top - A.stack) / 32) < 2 ^ 32
    omega
  · change P.maxStack ≤ (A.top - A.stack) / 32 + 1
    have : P.maxStack ≤ (sizesOf P perm ls).stack := le_max_left _ _
    omega

/-! ### The gates printed as Yul -/

/-- What `identsOf` makes an identity from: a gate polynomial `e`, and the target and the gap that
    the program has for it. -/
theorem Made.ident_from (h : Made cs deg W P gs) {f : Form} {is : List QIdent}
    (hi : identsOf P gs f = .ok is) : ∀ i ∈ is, ∃ g ∈ cs.gates.toList, ∃ e ∈ g.polys.toList,
      ∃ x t gap, lowerN cs W.toQLayout e = .ok x ∧ boundIdent (gateIdent x t gap) = .ok i ∧
        ∀ s, t = .sel s → s < P.tails.length ∧
          (gap.getD 0 ≠ 0 → gap.getD 0 < powerWords P.maxPower) := by
  intro i hm
  obtain ⟨⟨⟨form, x⟩, g, gap⟩, hx, hb⟩ := forall₂_mem (mapM_ok hi) i hm
  obtain ⟨h1, h2⟩ := List.of_mem_zip (List.mem_filter.1 hx).1
  obtain ⟨h3, h4⟩ := List.of_mem_zip h2
  obtain ⟨es, forms, he, rfl, -, -⟩ := h.gates
  obtain ⟨e, h5, h6⟩ := forall₂_mem (mapM_ok he) x (List.of_mem_zip h1).2
  obtain ⟨G, h7, h8⟩ := List.mem_flatMap.1 h5
  refine ⟨G, h7, e, h8, x, g.target, gap, ?_, hb, fun s hs => ⟨h.bucket h3 hs, h.gap h4⟩⟩
  unfold liftQ Except.mapError at h6
  split at h6 <;> cases h6
  assumption

/-- **There are as many native gates as the program can call.** -/
theorem Made.natives (h : Made cs deg W P gs) {is : List QIdent}
    (hi : identsOf P gs .native = .ok is) : is.length = P.natives := by
  obtain ⟨forms, n, code, hf, hl, C⟩ := h.compiled
  have hg : P.gates.length ≤ P.gaps.length := by
    rw [C.gap, (gaps_lt _ _ _).1, List.length_append, List.length_map]
    exact Nat.le_add_right _ _
  rw [← (mapM_ok hi).length_eq, C.native, ← hf, List.count_eq_countP, List.countP_map,
    ← List.countP_eq_length_filter]
  have hz : (gs.zip (P.gates.zip P.gaps)).map Prod.fst = gs :=
    List.map_fst_zip (by rw [List.length_zip, hl]; omega)
  conv_rhs => rw [← hz, List.countP_map]
  refine List.countP_congr fun x _ => ?_
  simp

end

end Midfall.Proofs.Coverage.Qvm
