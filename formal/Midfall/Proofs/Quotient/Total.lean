import Midfall.Gen.Plan.Quotient.Parts
import Midfall.Proofs.Quotient.Grow
import Midfall.Proofs.Quotient.Run
import Midfall.Proofs.Quotient.Wf

/-!
# Midfall.Proofs.Quotient.Total: the compiler succeeds on a compilable circuit

## Purpose
Coverage of the quotient compiler: under the condition `compilable`, `compile` returns a program,
the interpreter has all its instructions, and the program passes the interpreter's test `Qvm.wf` in
the memory that the generator lays out. So the hypothesis `compile … = .ok P` of the other theorems
can be met, and what is left to show for a key is about addresses. Layer: `Proofs`.

## Main definitions
* `AllProved`: every instruction of a code is proved. `InMap`: an address of the data region.

## Main statements
* `compile_total`: `compilable` implies that `compile` succeeds, with proved instructions only.
* `compilable_wf`: and the program is well-formed in the generator's memory.
* `formsOf_ok`: the forms that the generator chooses satisfy the condition on forms.

## Proof strategy
Each gate alone gives code (`provedForm`); in the program it gives like code (`emitC_follows`),
because all constants together are at most 256. The compaction looks at one gate at a time, since
the instruction that ends a gate is not part of a run (`compact_split`), and like code is compacted
alike (`compact_like`). The numbers in the program are below the number of identities. The stack is
not tested by the condition: that the stack discipline holds follows from the run on the abstract
machine (`compile_run`).

## Assumptions
None.

## Not covered
The choice of the forms (`Choice.lean`) can fail, and so can the generation of the native bodies.

## References
`Midfall/Gen/Plan/Quotient/Compilable.lean`; `docs/SKELETON.md` §6.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics.EVM (U256)
open Midfall.Halo2 Midfall.Ir.Qvm Midfall.Gen.Quotient

/-! ### Compaction -/

/-- Every instruction is proved. -/
def AllProved (code : List CInstr) : Prop := ∀ i ∈ code, i.proved = true

/-- An instruction that is not part of a run separates the code before it from the code after. -/
theorem runs_split {i : CInstr} (hi : inRun i = false) (c r : List CInstr) :
    runs (c ++ i :: r) = runs c ++ [i] :: runs r := by
  have h0 : runs (i :: r) = [i] :: runs r := by rw [runs]; simp [hi]
  induction c with
  | nil => exact h0
  | cons j c ih =>
    rw [List.cons_append, runs, ih, runs]
    cases hj : inRun j with
    | false => simp
    | true =>
      cases runs c with
      | nil => simp [hi]
      | cons g gs =>
        cases g with
        | nil => rfl
        | cons k g => simp only [List.cons_append]; split <;> rfl

/-- **The compaction works on the two sides separately.** -/
theorem compact_split {i : CInstr} (hi : inRun i = false) {c r d e : List CInstr}
    (hc : compact c = .ok d) (hr : compact r = .ok e) :
    compact (c ++ i :: r) = .ok (d ++ i :: e) := by
  obtain ⟨ds, h1, h⟩ := bind_ok hc
  cases h
  obtain ⟨es, h2, h⟩ := bind_ok hr
  cases h
  have h3 : compactRun [i] = .ok [i] := by
    have := List.length_filterMap_le asLin [i]
    have := List.length_filterMap_le asProd [i]
    exact ite_eq_left (by simp only [List.length_singleton] at *; omega)
  rw [compact, runs_split hi, List.mapM_append, h1, List.mapM_cons, h3, h2]
  simp [bind, Except.bind, pure, Except.pure]

/-- Like pieces are compacted alike. -/
theorem compactRun_like {g g' d : List CInstr} (h : List.Forall₂ Like g g')
    (hd : compactRun g = .ok d) (hp : AllProved d) :
    ∃ d', compactRun g' = .ok d' ∧ AllProved d' := by
  have hl : (g.filterMap asLin).length = (g'.filterMap asLin).length ∧
      (g.filterMap asProd).length = (g'.filterMap asProd).length := by
    clear hd hp
    induction h with
    | nil => exact ⟨rfl, rfl⟩
    | @cons i j _ _ hij _ ih =>
      have h1 := hij.lin
      have h2 := hij.prod
      constructor <;> simp only [List.filterMap_cons]
      · cases h3 : asLin i <;> cases h4 : asLin j <;> simp_all
      · cases h3 : asProd i <;> cases h4 : asProd j <;> simp_all
  obtain ⟨l1, l2⟩ := hl
  have e1 : (g.filterMap asLin).isEmpty = (g'.filterMap asLin).isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, l1]
  have e2 : (g.filterMap asProd).isEmpty = (g'.filterMap asProd).isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, l2]
  unfold compactRun at hd ⊢
  dsimp only at hd ⊢
  rw [l1, l2, e1, e2] at hd
  split at hd
  · next h4 =>
    cases hd
    refine ⟨g', ite_eq_left h4, fun j hj => ?_⟩
    obtain ⟨i, hi, hij⟩ := forall₂_mem h j hj
    rw [← hij.proved]; exact hp i hi
  next h4 =>
  split at hd <;> [cases hd; skip]
  next h5 =>
  split at hd <;> [(cases hd; cases hp _ (List.mem_singleton_self _)); skip]
  next h6 =>
  split at hd <;> [skip; (cases hd; cases hp _ (List.mem_singleton_self _))]
  next h7 =>
  exact ⟨_, by rw [ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left h7],
    fun i hi => by rw [List.mem_singleton.1 hi]; rfl⟩

/-- **Like code is compacted alike.** -/
theorem compact_like {c c' d : List CInstr} (h : List.Forall₂ Like c c') (hd : compact c = .ok d)
    (hp : AllProved d) : ∃ d', compact c' = .ok d' ∧ AllProved d' := by
  have hr : List.Forall₂ (List.Forall₂ Like) (runs c) (runs c') := by
    clear hd hp
    induction h with
    | nil => exact .nil
    | @cons i j is js hij _ ih =>
      have e : ∀ {i j}, Like i j → inRun i = inRun j := fun h => by rw [inRun, inRun, h.lin, h.prod]
      rw [runs, runs, e hij]
      generalize runs is = gs at ih ⊢
      generalize runs js = gs' at ih ⊢
      cases ih with
      | nil => cases inRun j <;> exact .cons (.cons hij .nil) .nil
      | cons h1 h2 =>
        cases h1 with
        | nil => cases inRun j <;> exact .cons (.cons hij .nil) (.cons .nil h2)
        | cons h3 h4 =>
          cases inRun j with
          | false => exact .cons (.cons hij .nil) (.cons (.cons h3 h4) h2)
          | true =>
            dsimp only
            rw [e h3]
            split
            · exact .cons (.cons hij (.cons h3 h4)) h2
            · exact .cons (.cons hij .nil) (.cons (.cons h3 h4) h2)
  obtain ⟨ds, h1, h⟩ := bind_ok hd
  cases h
  suffices ∃ ds', (runs c').mapM compactRun = .ok ds' ∧ AllProved ds'.flatten by
    obtain ⟨ds', h2, h3⟩ := this
    exact ⟨ds'.flatten, by rw [compact, h2]; rfl, h3⟩
  clear hd h
  generalize runs c = gs at hr h1
  generalize runs c' = gs' at hr
  induction hr generalizing ds with
  | nil => cases h1; exact ⟨[], rfl, by simp [AllProved]⟩
  | cons h3 _ ih =>
    rw [List.mapM_cons] at h1
    obtain ⟨x, h4, h1⟩ := bind_ok h1
    obtain ⟨xs, h5, h1⟩ := bind_ok h1
    cases h1
    obtain ⟨x', h6, h7⟩ := compactRun_like h3 h4 fun i hi => hp i (by simp [hi])
    obtain ⟨xs', h8, h9⟩ := ih xs (fun i hi => hp i (by
      rw [List.flatten_cons]; exact List.mem_append_right _ hi)) h5
    refine ⟨x' :: xs', by rw [List.mapM_cons, h6, h8]; rfl, fun i hi => ?_⟩
    rw [List.flatten_cons] at hi
    exact (List.mem_append.1 hi).elim (h7 i) (h9 i)

/-! ### The gates -/

section
variable {p : ℕ}

/-- **The code of the gates**, from the table `T` and native number `k` on.

    In words: when every gate in bytecode has a proved form, a bucket and a gap that fit, and its
    constants are in a set `U` of at most 256 that also contains the table, then the gates have
    code; and whatever code `r` follows, if it can be compacted into proved instructions, so can the
    whole.

    Used by `compile_total`, with the empty table and the native calls of the two families as `r`.
    -/
theorem gates_total {U : Finset U256} (hU : U.card ≤ 256) :
    ∀ (gs : List (Form × GateId p × Option Nat)) (k : Nat) (T : List U256), T.Nodup →
    (∀ w ∈ T, w ∈ U) → k + gs.length ≤ 65536 →
    (∀ x ∈ gs, x.1 = .bytecode → provedForm x.2.1.expr = true ∧
      (∀ w ∈ constsOf x.2.1.expr, w ∈ U) ∧
      ∃ s, x.2.1.target = .sel s ∧ s ≤ 255 ∧ x.2.2.getD 0 ≤ 65535) →
    ∃ c T', gatesC k gs T = .ok (c, T') ∧ ∀ r e, compact r = .ok e → AllProved e →
      ∃ d, compact (c ++ r) = .ok d ∧ AllProved d := by
  -- Strategy: induction on the gates. For a gate in bytecode: its code alone, then the like code
  -- from `T`, then the compaction, which the gate's last instruction separates from the rest.
  intro gs
  induction gs with
  | nil => exact fun k T _ _ _ _ => ⟨[], T, rfl, fun r e h1 h2 => ⟨e, h1, h2⟩⟩
  | cons x gs ih =>
    obtain ⟨f, g, gap⟩ := x
    intro k T hT hTU hk hg
    obtain ⟨hg1, hg2⟩ := List.forall_mem_cons.1 hg
    rw [List.length_cons] at hk
    have hcons : ∀ {i : CInstr} {d e : List CInstr}, AllProved d → i.proved = true → AllProved e →
        AllProved (d ++ i :: e) := fun h1 h2 h3 j hj => by
      rcases List.mem_append.1 hj with hj | hj
      · exact h1 j hj
      · rcases List.mem_cons.1 hj with rfl | hj
        exacts [h2, h3 j hj]
    cases f with
    | inline => exact ih k T hT hTU (by omega) hg2
    | native =>
      obtain ⟨c, T', h1, h2⟩ := ih (k + 1) T hT hTU (by omega) hg2
      refine ⟨[.base (.native (.ident k))] ++ c, T', ?_, fun r e h3 h4 => ?_⟩
      · rw [gatesC, seqC, nativeC, ite_eq_right (by omega), oneC]
        dsimp only [bind, Except.bind]
        rw [h1]
      · obtain ⟨d, h5, h6⟩ := h2 r e h3 h4
        exact ⟨_, compact_split (c := []) (d := []) rfl rfl h5,
          hcons (d := []) (by simp [AllProved]) rfl h6⟩
    | bytecode =>
      obtain ⟨hf, hc, s, hs, h8, hgap⟩ := hg1 rfl
      -- the gate alone
      unfold provedForm at hf
      unfold constsOf at hc
      split at hf <;> [cases hf; skip]
      next c0 S0 h0 =>
      split at hf <;> [cases hf; skip]
      next d0 hd0 =>
      rw [h0] at hc
      -- the gate from the table `T`
      have hfull : ¬ Full T S0 := Nat.not_lt.2 ((Finset.card_le_card fun w hw => by
        rw [List.mem_toFinset, List.mem_append] at hw
        exact hw.elim (hTU w) (hc w)).trans hU)
      have hb : T.length ≤ 256 := by
        rw [← List.toFinset_card_of_nodup hT]
        exact (Finset.card_le_card fun w hw => hTU w (List.mem_toFinset.1 hw)).trans hU
      obtain ⟨c1, T1, h1, hl, hG⟩ := (emitC_follows _ _).follow
        ⟨List.nil_subset _, List.nodup_nil, hT, hb⟩ h0 hfull
      obtain ⟨d1, hd1, hp1⟩ := compact_like hl hd0 (List.all_eq_true.1 hf)
      -- the rest
      obtain ⟨c2, T2, h2, h3⟩ := ih k T1 hG.below.large
        (fun w hw => (List.mem_append.1 (hG.only hw)).elim (hTU w) (hc w)) (by omega) hg2
      have hi : foldI g.target gap = .ok (.base (.foldSelector s (gap.getD 0))) := by
        have hgap : gap.getD 0 ≤ 65535 := hgap
        rw [hs, foldI]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨c1 ++ [.base (.foldSelector s (gap.getD 0))] ++ c2, T2, ?_, fun r e h4 h5 => ?_⟩
      · rw [gatesC, seqC, identityC, seqC, h1]
        dsimp only [bind, Except.bind]
        rw [hi]
        dsimp only [bind, Except.bind]
        rw [h2]
      · obtain ⟨d2, h6, h7⟩ := h3 r e h4 h5
        refine ⟨_, ?_, hcons (i := .base (.foldSelector s (gap.getD 0))) hp1 rfl h7⟩
        rw [List.append_assoc, List.append_assoc]
        exact compact_split rfl hd1 h6

/-- The gaps are below the number of identities. -/
theorem gaps_lt (ts : List Target) : ∀ (l : Last) (n : Nat), (gaps l n ts).length = ts.length ∧
    ∀ g ∈ gaps l n ts, g.getD 0 < n + ts.length := by
  induction ts with
  | nil => simp [gaps]
  | cons t ts ih =>
    intro l n
    obtain ⟨h1, h2⟩ := ih (l.set t n) (n + 1)
    simp only [gaps, List.length_cons, h1, List.forall_mem_cons, true_and]
    refine ⟨?_, fun g hg => (h2 g hg).trans_le (by omega)⟩
    unfold Last.gap
    split
    · exact Nat.lt_add_left n (Nat.succ_pos _)
    · split <;> simp only [Option.getD_some] <;> omega

/-- **The stack discipline holds** when the code runs on the machine and leaves an empty stack. -/
theorem maxDepth_total [Fact (Nat.Prime p)] (M : Machine p) : ∀ {code : List CInstr} {s s' : St p}
    (n m : Nat), M.run s code = some s' → s'.stack = [] →
    ∃ d, maxDepth n s.stack.length m code = .ok d := by
  intro code
  induction code with
  | nil =>
    intro s s' n m h h'
    cases h
    rw [h', maxDepth]
    exact ⟨m, rfl⟩
  | cons i code ih =>
    intro s s' n m h h'
    rw [run_cons] at h
    obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [maxDepth, M.step_depth h1]
    exact ih _ _ h2 h'

/-- Proved instructions are the interpreter's. -/
theorem toQL_total : ∀ {code : List CInstr}, AllProved code → ∃ prog, toQL code = some prog := by
  intro code
  induction code with
  | nil => exact fun _ => ⟨[], rfl⟩
  | cons i code ih =>
    intro h
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    obtain ⟨prog, h3⟩ := ih h2
    obtain ⟨q, h4⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 h1).2
    exact ⟨q :: prog, by rw [toQL, List.mapM_cons, h4, ← toQL, h3]; rfl⟩

/-- An entry of the list the compiler walks is a gate with its form, and has one of the gaps. -/
theorem mem_zip3 {α β γ : Type} {a : List α} {b : List β} {c : List γ} {x : α × β × γ}
    (h : x ∈ a.zip (b.zip c)) : (x.1, x.2.1) ∈ a.zip b ∧ x.2.2 ∈ c := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hi
  obtain ⟨h2, h3⟩ := List.getElem?_zip_eq_some.1 h2
  exact ⟨List.mem_iff_getElem?.2 ⟨i, List.getElem?_zip_eq_some.2 ⟨h1, h2⟩⟩,
    List.mem_iff_getElem?.2 ⟨i, h3⟩⟩

/-- **The generator's forms are in order**: `formsOf`, whatever gates are chosen as native, gives
    one form for each gate, and the inline gates come first. So this condition of `compilable` holds
    in `quotientProgram`. -/
theorem formsOf_ok (n : Nat) (native : List Nat) :
    (formsOf n native).length = n ∧ inlineFirst (formsOf n native) = true := by
  refine ⟨by simp [formsOf], ?_⟩
  -- What is left after the inline gates at the front starts at number 4 or later.
  have key : ∀ (m k : Nat), inlineFirst ((List.range' k m).map fun i =>
      if i < inlineGates then Form.inline else
        if native.contains i then .native else .bytecode) = true := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro k
      by_cases hk : k < inlineGates
      · rw [List.range'_succ, List.map_cons, ite_eq_left hk]; exact ih (k + 1)
      · refine List.all_eq_true.2 fun x hx => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ((List.dropWhile_sublist _).subset hx)
        rw [ite_eq_right fun h => hk ((List.mem_range'_1.1 hi).1.trans_lt h)]
        split <;> rfl
  have := key n 0
  rwa [← List.range_eq_range'] at this

/-! ### The compiler -/

variable [Fact (Nat.Prime p)]

/-- **The compiler succeeds on a compilable circuit.**

    In words: when the test `compilable` holds for a constraint system `cs` of degree `deg`, with
    the addresses `L` and the gate forms `forms`, then `compile` returns a program, and the
    interpreter has every instruction of it.

    Hypotheses: `hp`: a scalar fits a word (true for the field of BLS12-381). `h`: the condition,
    see `compilable` for its parts; it can be evaluated for a key.

    What it does not say: that the program is right (`compile_correct`), or that `compilable` is
    necessary.

    Used by `compilable_wf`; and for the coverage of the generator. -/
theorem compile_total (hp : p < 2 ^ 256) {cs : ConstraintSystem (Fr p)} {deg : Nat} {L : QLayout}
    {forms : List Form} (h : compilable cs deg L forms = true) :
    ∃ P prog, compile cs deg L forms = .ok P ∧ toQL P.code = some prog := by
  -- Strategy: the parts of `compilable`; the code of the gates by `gates_total`; the stack from the
  -- run on a machine on which every value is zero.
  unfold compilable at h
  split at h <;> [skip; cases h]
  next gates n hg hn =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  let targets := gates.map (·.target) ++ List.replicate n.total .main
  let gs := gaps (fun _ => none) 0 targets
  have hgs := (gaps_lt targets (fun _ => none) 0).2
  have ht : targets.length = gates.length + n.total := by simp [targets]
  obtain ⟨c, T, e1, e2⟩ := gates_total h6 (forms.zip (gates.zip gs)) 0 [] List.nodup_nil (by simp)
    (by simp only [List.length_zip]; omega) fun x hx hb => by
      obtain ⟨m1, m2⟩ := mem_zip3 hx
      have m3 : x.2.1 ∈ inCode forms gates :=
        List.mem_map.2 ⟨_, List.mem_filter.2 ⟨m1, by simpa using hb⟩, rfl⟩
      obtain ⟨h7, h8⟩ := h5 _ m3
      refine ⟨h8, fun w hw => List.mem_toFinset.2 (List.mem_flatMap.2 ⟨_, m3, hw⟩), ?_⟩
      have m4 := hgs _ m2
      cases hs : x.2.1.target with
      | main => exact absurd hs h7
      | sel s =>
        have := gateIds_sel hg _ (List.of_mem_zip m1).2 s hs
        exact ⟨s, rfl, by omega, by omega⟩
  obtain ⟨d, e3, e4⟩ := e2 (tailC n) (tailC n)
    (by unfold tailC; split <;> split <;> rfl)
    (by unfold tailC AllProved; split <;> split <;> simp <;> decide)
  have hd : ∀ i ∈ d, refusal i = none := fun i hi =>
    Option.isNone_iff_eq_none.1 (Bool.and_eq_true_iff.1 (e4 i hi)).1
  let P : Program p := ⟨d, T, gates, gs, tails (selectorCols cs).length targets,
    maxPower gs (tails (selectorCols cs).length targets), forms.count .native, 0⟩
  have C : Compiled cs deg L forms P n c := ⟨hg, hn, h1, h2, rfl, rfl, e1, e3, hd, rfl, rfl⟩
  -- the stack
  obtain ⟨k, hk⟩ : ∃ k, maxDepth 0 0 0 d = .ok k := by
    let ids := nativeItems (forms.zip (P.items (P.gates.map fun g => g.expr.den fun _ => 0)))
    let M : Machine p := ⟨T, fun _ => 0, 0, nativeEffect 0 ids (List.replicate n.perm 0)
      (List.replicate n.lookup 0)⟩
    let O : Operands := ⟨fun _ => True, fun _ => True, fun _ _ => True, fun _ => True⟩
    have hO : ∀ e : QExpr (Fr p), e.AllMem O.mem := fun e => by
      induction e with
      | const => trivial
      | mem m => cases m <;> simp [QExpr.AllMem, Operands.mem, O]
      | add _ _ h h' | mul _ _ h h' => exact ⟨h, h'⟩
      | neg _ h => exact h
    exact maxDepth_total M (s := ⟨[], Accs.zero⟩) 0 0 (compile_run (M := M) (O := O)
      ⟨hp, fun _ _ => trivial⟩ C List.prefix_rfl (fun g _ => hO _) (fun _ _ _ _ _ _ _ _ => trivial)
      List.length_replicate List.length_replicate
      (fun k i hk => ⟨fun _ => trivial, fun A => nativeEffect_ident 0 (List.replicate n.perm 0)
        (List.replicate n.lookup 0) hk A⟩)
      (fun _ => ⟨trivial, fun _ => rfl⟩) (fun _ => ⟨trivial, fun _ => rfl⟩) Accs.zero).2 rfl
  obtain ⟨prog, hprog⟩ := toQL_total e4
  refine ⟨{ P with maxStack := k }, prog, ?_, hprog⟩
  have hf : d.findSome? refusal = none := List.findSome?_eq_none_iff.2 hd
  unfold compile
  simp only [hg, hn, bind, Except.bind, h1, h2, ne_eq, not_true_eq_false, ite_false, Bool.not_true,
    Bool.false_eq_true]
  rw [show gatesC 0 (forms.zip (gates.zip (gaps (fun _ => none) 0 (gates.map (·.target) ++
    List.replicate n.total .main)))) [] = .ok (c, T) from e1]
  dsimp only
  rw [e3]
  dsimp only
  rw [hf]
  dsimp only
  rw [hk]

/-! ### The generator's memory -/

/-- **`q` is the address of a word of the data region**, by the memory map: at or after its start,
    before the selector buckets, and a whole number of words from the start. -/
def InMap (A : QuotientMap) (q : Nat) : Prop :=
  A.dataBase ≤ q ∧ q < A.sel ∧ (q - A.dataBase) % 32 = 0

/-- **A compilable circuit has a well-formed program, when its addresses are right.**

    In words: when the test `compilable` holds, `compile` returns a program `P`, the interpreter has
    it as `prog`; and in the memory that the generator lays out for `P` (`interpCfg`), the program
    passes the interpreter's test `Qvm.wf`, on which acceptance and meaning of the interpreter block
    rest. All sizes are right by construction: `interpCfg` takes them from `P`.

    Hypotheses on the circuit: `hp`: a scalar fits a word. `h`: the test `compilable`.

    Hypotheses on the memory map `A` and the key's other words `K`, in the order of the statement,
    all about addresses and lengths:
    1. The map agrees with the sizes of the program. `quotientParts` tests this and returns an error
       otherwise, so it holds for every plan the generator returns. (`perm` and `ls` are the plans
       of the permutation and lookup identities, whose native code also uses the stack's region.)
    2. Every address that `L` gives is that of a word of the data region. That these addresses are
       below `0x10000` is not asked again: for the gates in the program it follows from
       `compilable`.
    3. So is the address of the challenge `y`.
    4. The stack's region does not end before it starts, and
    5. it ends below `2^32`.
    6. The key's payload has at least one word after the program (the commitments), and
    7. only whole words there.

    What it does not say: what the program computes (`compile_correct`).

    Used by: the coverage of the generator, and the theorems on the quotient block (`loop_sem`,
    `block_sem`), whose hypothesis is `wf cfg prog = true`. -/
theorem compilable_wf (hp : p < 2 ^ 256) {cs : ConstraintSystem (Fr p)} {deg : Nat} {L : QLayout}
    {forms : List Form} (h : compilable cs deg L forms = true) :
    ∃ P prog, compile cs deg L forms = .ok P ∧ toQL P.code = some prog ∧
      ∀ (A : QuotientMap) (K : KeyWords) (perm : PermPlan) (ls : List LookupPlan),
        checkMap (interpCfg P A K) P.bytes.length (sizesOf P perm ls) A = .ok () →
        Places L (InMap A) → InMap A A.y → A.stack ≤ A.top → A.top < 2 ^ 32 →
        32 ≤ K.tail.size → K.tail.size % 32 = 0 → wf (interpCfg P A K) prog = true := by
  -- Strategy: `compile_wf`; its hypotheses on sizes hold by the definition of `interpCfg`, those on
  -- addresses because the map agrees with the sizes (`hA`).
  obtain ⟨P, prog, h1, h2⟩ := compile_total hp h
  refine ⟨P, prog, h1, h2, fun A K perm ls hA hL hy hst htop hK hK' => ?_⟩
  obtain ⟨n, code, C, -⟩ := compiled h1
  have hlen : (encodeProg prog).length = P.bytes.length := by rw [toQL_encode h2]; rfl
  unfold checkMap at hA
  split at hA <;> [cases hA; skip]
  next hf =>
  split at hA <;> [skip; cases hA]
  next hroom =>
  simp only [List.find?_eq_none, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hf
  obtain ⟨m1, m2, -, -, m5⟩ := hf
  have hdat : ∀ q, InMap A q → InData (interpCfg P A K) (encodeProg prog).length q := by
    rintro q ⟨q1, q2, q3⟩
    rw [hlen]
    refine ⟨by rw [m1]; exact q1, by rw [m1]; exact q3, ?_⟩
    rw [m1]
    rw [QCfg.selAddr, m1] at m2
    omega
  refine compile_wf hp h1 h2 (cfg := interpCfg P A K) ?_ ?_ ?_ ?_ le_rfl ?_ le_rfl
  · simp [interpCfg]
  · exact ⟨fun c r a e => hdat a (hL.fixed c r a e), fun c r a e => hdat a (hL.advice c r a e),
      fun c r a e => hdat a (hL.committed c r a e), fun i a e => hdat a (hL.challenge i a e)⟩
  · have hy' := (hdat _ hy).high
    rw [hlen, m1] at hy'
    simp only [QCfg.ok, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨?_, hy'⟩, hK⟩, hK'⟩
    rw [hlen, QCfg.endAddr, m5]
    change A.stack + 32 * ((A.top - A.stack) / 32) < 2 ^ 32
    omega
  · change (selectorCols cs).length ≤ P.tails.length
    simp [C.tail, tails]
  · change P.maxStack ≤ (A.top - A.stack) / 32 + 1
    have : P.maxStack ≤ (sizesOf P perm ls).stack := le_max_left _ _
    omega

end

end Midfall.Proofs.Quotient
