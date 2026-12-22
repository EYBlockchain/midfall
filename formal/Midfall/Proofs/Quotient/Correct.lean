import Midfall.Proofs.Quotient.Gates
import Midfall.Proofs.Quotient.Program
import Midfall.Proofs.Quotient.Run

/-!
# Midfall.Proofs.Quotient.Correct: the quotient compiler is correct

## Purpose
The theorem of the quotient compiler: the interpreter's run of a compiled program adds to the
accumulators in memory the values of the key's gates, as the Reference verifier evaluates them, and
the values of the permutation and lookup identities. Then the accumulators are the scalars that the
Reference verifier's linearization groups by selector. Layer: algebra (SPEC §3), for the compiler
(§7.4).

## Main definitions
* `runOps`: the operands with a value in memory.

## Main statements
* `compile_correct`: the run of the compiled program.
* `foldAll_split`: before the loop, in the loop, after the loop.
* `compile_groups`: the accumulators are the groups of the Reference verifier.

## Proof strategy
`compile_run` on the machine that reads its values from memory, then `run_sim`, and `run_sim_at` for
the states on the way. The Reference's side of the values is `lower_correct` and `gateIds_ref`.
`compile_groups` is `program_closed` and `grouped_spec`: the targets and the Reference's keys
correspond one to one.

## Assumptions
What the native calls do is a hypothesis: the meaning of the generated native code.

## Not covered
* That `compile` succeeds: `compile_total` (`Total.lean`).
* The code before the loop (inline gates) and after it (trash identities, the tails).

## References
SPEC §7.4; `Midfall/Reference/Exec/Verifier.lean` (`partiallyEvaluateIdentities`),
`Midfall/Reference/Exec/Linearization.lean` (`computeLinearizationCommitment`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics.EVM hiding Layout
open Midfall.Halo2 Midfall.Ir Midfall.Ir.Qvm Midfall.Gen.Quotient Midfall.Proofs.Algebra
open Midfall.Proofs.Algebra.Qvm

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- **The operands with a value in memory**: constants and words that hold the canonical word of
    the machine's value, buckets of the layout whose power is in the table, and the native calls of
    the program (`calls`). -/
def runOps (cfg : QCfg) (len : Nat) (σ : Store) (M : Machine p) (calls : NK → Prop) :
    Operands where
  const c := cfg.const c = frWord (M.const c)
  addr q := σ (.mem "data" (dIdx cfg len q)) = frWord (wordV M.mem q)
  fold s g := s < cfg.nsel ∧ (g ≠ 0 → σ (.mem "spow" g) = frWord (M.y ^ g))
  native := calls

/-- **The compiled program adds the identities' values to the accumulators.**

    In words: let the compiler turn the gates of the constraint system `cs` into the program `P`,
    and let the memory `σ` hold, when the interpreter's loop starts, the evaluations with which the
    Reference verifier evaluates the gates, and the powers of `y`. Then

    * the Reference verifier's walk over the gates does not fail; it returns values `vs`, one for
      each gate identity of `P`, with the column of its selector (`refGates`, the first part of
      `partiallyEvaluateIdentities`);
    * the interpreter's run, started with the accumulators `A` in memory, ends with the
      accumulators to which these values are added, each in its place (`Accs.fold`): first the
      gates after the inline ones, then the permutation values `pv`, then the lookup values `lv`;
    * the run changes nothing else, except scratch memory (the slots outside `K`);
    * the same two facts hold before every instruction, for some values of the accumulators: this is
      the store from which a native call starts.

    Hypotheses:
    * `hp`: the field is the scalar field of BLS12-381.
    * `h`: the compiler succeeded.
    * `hq`: the interpreter has every instruction of the program.
    * `ht`: the constant table in the key contract starts with the program's.
    * `hs`: the layout has a bucket for each selector.
    * `hE`: the evaluations are in the data region (`EvalWords`), from the transcript block and the
      Lagrange block.
    * `hy`: the table of powers, from the code before the loop.
    * `hK`: the kept slots contain the data region and the table of powers.
    * `hn`: native call number `k` adds the value of the `k`-th native gate; `np`, `nl`: the family
      calls add `pv` and `lv`: the meaning of the generated native code. A family without identities
      has no call, and nothing is asked.
    * `hA`: the accumulators at the start, from the inline gates.

    What it does not say: that `compile` succeeds (`compile_total`); that the program is well-formed
    (`compile_wf`); that `pv` and `lv` are the Reference's values of the permutation and lookup
    identities (theorems on the native code).

    Used by: the theorem on the quotient block, through `loop_sem`. -/
theorem compile_correct (hp : p = frMod) {cs : ConstraintSystem (Fr p)} {deg : Nat} {L : QLayout}
    {forms : List Form} {P : Program p} (h : compile cs deg L forms = .ok P)
    {prog : List QInstr} (hq : toQL P.code = some prog) {cfg : QCfg} {len : Nat}
    (ht : P.consts <+: cfg.pre.drop cfg.chead) (hs : (selectorCols cs).length ≤ cfg.nsel)
    {ae fe ie ch : Array (Fr p)} {σ : Store}
    (hE : EvalWords cfg len cs L ae fe ie ch fun i => σ (.mem "data" i))
    {y : Fr p} (hy : ∀ g, g ≠ 0 → g ≤ P.maxPower → σ (.mem "spow" g) = frWord (y ^ g))
    {K : Slot → Prop} (hK : Scratch K) :
    ∃ vs : List (Fr p), vs.length = P.gates.length ∧
      refGates (Expression.verifierCallbacks ae fe ie ch) cs.gates =
        .ok ((P.gates.map fun g => g.target.key (selectorCols cs)).zip vs).toArray ∧
      ∀ {n : Counts}, countsOf cs deg = .ok n →
      ∀ {pv lv : List (Fr p)}, pv.length = n.perm → lv.length = n.lookup →
      ∀ {nat : NK → Nat → Store → Store},
        (∀ k i, (nativeItems (forms.zip (P.items vs)))[k]? = some i → ∀ off,
          Adds cfg K σ (nat (.ident k) off) (Accs.foldAll y [i])) →
        (n.perm ≠ 0 → ∀ off, Adds cfg K σ (nat .perm off) (Accs.foldAll y (onMain pv))) →
        (n.lookup ≠ 0 → ∀ off, Adds cfg K σ (nat .lookup off) (Accs.foldAll y (onMain lv))) →
      ∀ {A : Accs p}, HoldsAccs cfg σ A → ∀ top,
        let σ' := (Qvm.run cfg len nat rW (frWord y) prog top σ prog.length).2
        HoldsAccs cfg σ' (A.foldAll y
          ((P.items vs).drop (forms.count .inline) ++ onMain pv ++ onMain lv)) ∧
        (∀ x, K x → σ' x = σ x) ∧
        ∀ j ≤ prog.length, let σj := (Qvm.run cfg len nat rW (frWord y) prog top σ j).2
          (∃ B : Accs p, HoldsAccs cfg σj B) ∧ ∀ x, K x → σj x = σ x := by
  -- Strategy: the values are those of the lowered expressions. The machine reads the memory; its
  -- native calls are the identities' folds. `compile_run` gives its run, `run_sim` the
  -- interpreter's.
  obtain ⟨n, code, C, -⟩ := compiled h
  let v : QMem → Fr p := memVal cfg len L fun i => σ (.mem "data" i)
  refine ⟨P.gates.map fun g => g.expr.den v, by simp, ?_, ?_⟩
  · rw [gateIds_ref C.gate fun e x he => (lower_correct (lt_word hp) hE he).1, List.zip_map']
  intro n' hn' pv lv hpv hlv nat hn np nl A hA top
  obtain rfl : n = n' := by have := C.count.symm.trans hn'; cases this; rfl
  let ids := nativeItems (forms.zip (P.items (P.gates.map fun g => g.expr.den v)))
  let M : Machine p := ⟨cfg.pre.drop cfg.chead, v, y, nativeEffect y ids pv lv⟩
  let O := runOps cfg len σ M fun
    | .ident k => k < ids.length
    | .perm => n.perm ≠ 0
    | .lookup => n.lookup ≠ 0
  have S : Setting M O := ⟨lt_word hp, fun c hc => by
    have h1 := hc.2
    simp only [M, List.getElem?_drop] at h1
    show cfg.const c = _
    rw [QCfg.const, List.getD_eq_getElem?_getD, h1]; rfl⟩
  have H : Linked cfg len K σ nat M O := by
    refine ⟨hp, hK, fun c h => h, fun q h => h, fun s g h => h, fun k off hk => ?_⟩
    cases k with
    | ident k =>
      obtain ⟨i, hi⟩ : ∃ i, ids[k]? = some i := ⟨_, List.getElem?_eq_getElem hk⟩
      have : M.nat (.ident k) = Accs.foldAll y [i] :=
        funext fun A => nativeEffect_ident y pv lv hi A
      rw [this]; exact hn k i hi off
    | perm => exact np hk off
    | lookup => exact nl hk off
  obtain ⟨ho, hr⟩ := compile_run S C ht
    (fun g hg => by
      obtain ⟨G, -, e, -, -, he⟩ := gateIds_from C.gate g hg
      exact (lower_correct (lt_word hp) hE he).2.mono fun m hm => by
        cases m with
        | lit q => exact fun _ => hm.word
        | token t => trivial)
    (fun g hg s hs' _ i hi _ => ⟨(gateIds_sel C.gate g hg s hs').trans_le hs, fun h0 => hy i h0 hi⟩)
    hpv hlv
    (fun k i hk => ⟨fun _ => (List.getElem?_eq_some_iff.1 hk).1, nativeEffect_ident y pv lv hk⟩)
    (fun h => ⟨h, fun _ => rfl⟩) (fun h => ⟨h, fun _ => rfl⟩) A
  have h0 : Sim cfg K σ (⟨[], A⟩ : St p) QAbs.init top σ := ⟨rfl, rfl, by simp, hA, fun _ _ => rfl⟩
  have hS := run_sim H hq ho hr h0
  refine ⟨hS.accs, hS.kept, fun j hj => ?_⟩
  obtain ⟨t, -, ht⟩ := run_sim_at H hq ho hr h0 j hj
  exact ⟨⟨t.accs, ht.accs⟩, ht.kept⟩

omit [Fact (Nat.Prime p)] in
/-- **Before, in and after the loop.** Folding the inline gates from zero, then what the loop adds,
    then the trash identities `tv`, is folding all identities from zero. -/
theorem foldAll_split (y : Fr p) (items : List (Item p)) (k : Nat) (pv lv tv : List (Fr p)) :
    ((Accs.zero.foldAll y (items.take k)).foldAll y
      (items.drop k ++ onMain pv ++ onMain lv)).foldAll y (onMain tv) =
    Accs.zero.foldAll y (items ++ onMain (pv ++ lv ++ tv)) := by
  simp only [← foldAll_append, onMain, List.map_append, ← List.append_assoc, List.take_append_drop]

omit [Fact (Nat.Prime p)] in
/-- The batched sum does not change when the keys are renamed one to one. -/
theorem batched_key {K K' : Type} [DecidableEq K] [DecidableEq K'] (y : Fr p) (f : K → K') (k : K) :
    ∀ {l : List (K × Fr p)}, (∀ t ∈ l, f t.1 = f k → t.1 = k) →
    batched y (f k) (l.map fun t => (f t.1, t.2)) = batched y k l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons t l ih =>
    intro h
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    simp only [List.map_cons, batched, ih h2, List.length_map]
    congr 1
    by_cases ht : t.1 = k
    · simp [ht]
    · rw [ite_eq_right ht, ite_eq_right fun e => ht (h1 e)]

/-- The groups of identities whose keys are the selector columns `cols` of their targets, when the
    accumulators are batched sums. -/
theorem groups_of (y : Fr p) {cols : List Nat} (hc : cols.Nodup) {ids : List (Target × Fr p)}
    (hin : ∀ i ∈ ids, ∀ s, i.1 = .sel s → s < cols.length) {A : Accs p} {tl : List Nat}
    (hl : tl.length = cols.length) (h1 : A.main = batched y .main ids)
    (h2 : ∀ s e, tl[s]? = some e → A.bucket s * y ^ e = batched y (.sel s) ids) :
    ∀ t ∈ refGroups y (ids.map fun t => (t.1.key cols, t.2)), match t.1 with
      | none => t.2 = A.main
      | some c => ∃ s e, cols[s]? = some c ∧ tl[s]? = some e ∧ t.2 = A.bucket s * y ^ e := by
  -- Strategy: every group belongs to the key of some target, and the key determines the target,
  -- because the columns are distinct.
  have hinj : ∀ i ∈ ids, ∀ j : Target, (∀ s, j = .sel s → s < cols.length) →
      i.1.key cols = j.key cols → i.1 = j := by
    intro i hi j hj h
    have hi := hin i hi
    generalize i.1 = k at hi h
    cases k with
    | main =>
      cases j with
      | main => rfl
      | sel s => simp [Target.key, hj s rfl] at h
    | sel r =>
      have hr := hi r rfl
      cases j with
      | main => simp [Target.key, hr] at h
      | sel s =>
        have hs := hj s rfl
        simp only [Target.key, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hs,
          Option.some.injEq] at h
        rw [(List.Nodup.getElem_inj_iff hc).1 h]
  intro t ht
  obtain ⟨-, g2, g3⟩ := grouped_spec y (ids.map fun t => (t.1.key cols, t.2))
  obtain ⟨u, hu, hk⟩ := (g3 t.1).1 ⟨t, ht, rfl⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
  have hv := g2 t ht
  rw [← hk, batched_key y (Target.key cols) i.1 fun j hj h => hinj j hj _ (hin i hi) h] at hv
  dsimp only at hk
  rw [← hk, hv]
  cases hi1 : i.1 with
  | main => exact h1.symm
  | sel s =>
    have hs := hin i hi s hi1
    simp only [Target.key, List.getElem?_eq_getElem hs]
    refine ⟨s, tl[s], List.getElem?_eq_getElem hs, List.getElem?_eq_getElem (hl ▸ hs), ?_⟩
    exact (h2 s _ (List.getElem?_eq_getElem (hl ▸ hs))).symm

/-- **The accumulators are the groups of the Reference verifier.**

    In words: let `refs` be the identities as the Reference verifier has them: for each gate
    identity the column of its selector and the value, then the values `ws` of the permutation,
    lookup and trash identities without a column. The Reference's `computeLinearizationCommitment`
    walks this list and groups it by column. Fold the same values with the compiler's targets and
    gaps, from zero. Then every group is an accumulator: the group without a column is the main
    accumulator, and the group of a column is the bucket of this column times `y` to its tail.

    Hypotheses: `h`: the compiler succeeded. `hn`: the counts. `hv`, `hw`: one value for each
    identity.

    What it does not say: that a column without identities has a zero bucket (it has, `folded`),
    which the contract also puts on a commitment; and how the groups are used afterwards.

    Used by: the theorem on the quotient block, together with `compile_correct` (for the gates in
    the loop) and `foldAll_split`. -/
theorem compile_groups {cs : ConstraintSystem (Fr p)} {deg : Nat} {L : QLayout}
    {forms : List Form} {P : Program p} (h : compile cs deg L forms = .ok P) {n : Counts}
    (hn : countsOf cs deg = .ok n) (y : Fr p) {vs ws : List (Fr p)}
    (hv : vs.length = P.gates.length) (hw : ws.length = n.total) :
    ∀ t ∈ refGroups y ((P.gates.map fun g => g.target.key (selectorCols cs)).zip vs ++
        ws.map fun w => (none, w)), match t.1 with
      | none => t.2 = (Accs.zero.foldAll y (P.items vs ++ onMain ws)).main
      | some c => ∃ s e, (selectorCols cs)[s]? = some c ∧ P.tails[s]? = some e ∧
          t.2 = (Accs.zero.foldAll y (P.items vs ++ onMain ws)).bucket s * y ^ e := by
  -- Strategy: `program_closed` gives the batched sums over the targets, `groups_of` the groups.
  obtain ⟨n', code, C, -⟩ := compiled h
  obtain rfl : n = n' := by have := hn.symm.trans C.count; cases this; rfl
  obtain ⟨c1, c2⟩ := program_closed C y hv hw
  have e : (P.gates.map fun g => g.target.key (selectorCols cs)).zip vs ++
      ws.map (fun w => ((none : Option Nat), w)) =
      ((P.gates.map (·.target)).zip vs ++ ws.map fun w => (Target.main, w)).map
        fun t => (t.1.key (selectorCols cs), t.2) := by
    rw [List.map_append, List.map_map, List.zip_map_left, List.zip_map_left, List.map_map]; rfl
  rw [e]
  refine groups_of y ((List.nodup_range).filter _) (fun i hi s hs => ?_) ?_ c1 c2
  · rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨g, hg, hg'⟩ := List.mem_map.1 (List.of_mem_zip hi).1
      exact gateIds_sel C.gate g hg s (hg'.trans hs)
    · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hi; cases hs
  · rw [C.tail, tails, List.length_map, List.length_range]; rfl

end Midfall.Proofs.Quotient
