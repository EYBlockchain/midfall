import Midfall.Proofs.Coverage.Sections.Quotient.LookupProducts

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.LookupInputs: the table of the factors

## Purpose
The first part of a chunk's code computes `f_i + β` for each input `i` of the chunk and stores it at
word `i` of the first table. This file proves that the check accepts it, in both forms that the
generator prints. Layer: coverage (SPEC §3).

## Main definitions
* `LkScope`: the scope around a block of a lookup: the tables, `θ` and `β`, and which names are
  still free.

## Main statements
* `inputList_ok`: the inputs one by one.
* `sharedLoop_ok`: after the shared prefix, the loop over the last words.
* `inputs_ok`: **the table of the factors is accepted.**

## Proof strategy
The lines come from the emitter, so `compress_wf` gives their conditions; the scope as a whole plays
the part of the names bound before them. Each store makes one more word of the first table
meaningful, so the states of `Frame.lean`, with a prefix of the stack, are enough.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
What the code computes: only that the check accepts it (acceptance, not meaning).

## References
`Midfall/Ir/Blocks/Quotient/Lookup.lean` (`inputsPC`); Rust `quotient.rs:1629-1650`,
`yul_emit.rs:119-183`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient

/-- **The scope around a block of a lookup**: the tables, the two challenges, no name of the
    emitter, and none of the names the block declares. -/
structure LkScope (G : Folding) (m : MainMap) (M : Nat) (ns : List String)
    (K : List (String × U256)) : Prop where
  /-- The registers and the tables. -/
  tabs : Tabs G m M ns K
  /-- The challenge `θ`. -/
  theta : "q_lookup_theta" ∈ ns
  /-- The challenge `β`. -/
  beta : "q_lookup_beta" ∈ ns
  /-- No name of the emitter. -/
  nostep : ∀ x ∈ ns, stepName x = false
  /-- The names to be declared. -/
  fresh : ∀ x ∈ lkLocal, x ∉ ns

section
variable {L : Layout} {R : Room} {X : DSet} {F : Fns} {fs : Option (List String)}
  {ns : List String} {K : List (String × U256)} {M : Nat} {m : MainMap}
  {G : Folding}

/-- Names of the emitter keep the local names free. -/
theorem LkScope.fresh_append (T : LkScope G m M ns K) {xs : List String}
    (hx : ∀ x ∈ xs, stepName x = true) : ∀ x ∈ lkLocal, x ∉ xs ++ ns := by
  intro x hl hc
  rcases List.mem_append.mp hc with hc | hc
  · have h1 := hx x hc
    have h2 : ∀ y ∈ lkLocal, stepName y = false := by decide
    rw [h2 x hl] at h1; cases h1
  · exact T.fresh x hl hc

/-- The tables' scope with more names. -/
theorem Tabs.append (T : Tabs G m M ns K) (xs : List String) : Tabs G m M (xs ++ ns) K :=
  ⟨T.around.append xs, T.f, T.pre, T.suf⟩

/-! ### Input by input -/

variable {N : String → EvalWord → Prop} {P : NativePlan}

/-- **The inputs one by one.** `n` are the lines so far, whose names are in scope with those of the
    surrounding block; the first `i` words of the table are written. -/
theorem inputList_ok (E : Env L P.toMainMap R X P.fold) (T : LkScope P.fold P.toMainMap M ns K)
    (H : NamesFit R N) : ∀ (inputs : List (List NExpr)) (i : Nat) (n : Names),
      NamesWf R N ns n → i + inputs.length ≤ R.nst →
      (∀ es ∈ inputs, ∀ e ∈ es, e.All fun k i rot w => N (colVar k i rot) w) →
      Calls5 F P.toMainMap P.fold (inputListPC P i inputs n) →
      ∃ xs, (∀ x ∈ xs, stepName x = true) ∧
        Acc (qC L F) fs (GS L R X ((n.lines.map QStep.dst).reverse ++ ns) K i)
          (toACodeL (inputListPC P i inputs n)) (GS L R X (xs ++ ns) K (i + inputs.length))
  | [], i, n, hn, _, _, _ => ⟨(n.lines.map QStep.dst).reverse,
      fun x hx => hn.wf.names x (List.mem_reverse.mp hx), Acc.nil (SLe.refl _ _)⟩
  | es :: rest, i, n, hn, hi, he, hc => by
      -- Strategy: the emitter only adds lines (`Gave.pre`); the new ones are accepted after the
      -- old ones (`StepsWf.drop`); then the store; then the other inputs.
      have G := compress_wf H T.nostep P.pow5 T.theta es hn (acc := none) (by simp)
        fun e hm => eval_words P.pow5 (he es List.mem_cons_self e hm)
      obtain ⟨ts, hts⟩ := G.pre
      set v := compress P.pow5 "q_lookup_theta" es none n with hv
      have hcode : inputListPC P i (es :: rest) n = P.steps ts ++
          PCode.store (padd (pv "q_lookup_f") (pm (32 * i))) "stack" i
          (.op3 .addmod (pv v.1) (pv "q_lookup_beta") (pv "r")) ::
            inputListPC P (i + 1) rest v.2 := by
        rw [inputListPC, ← hv, ← hts, List.drop_left]
      rw [hcode] at hc ⊢
      rw [calls_append, calls_cons] at hc
      simp only [List.length_cons] at hi ⊢
      have hw := G.next.wf
      rw [← hts] at hw
      have hnames : ((ts.map QStep.dst).reverse ++ ((n.lines.map QStep.dst).reverse ++ ns)) =
          (v.2.lines.map QStep.dst).reverse ++ ns := by
        rw [← hts, List.map_append, List.reverse_append, List.append_assoc]
      have L1 := lines_ok (fs := fs) (d := i) E (T.tabs.around.append _) hw.drop (by omega) hc.1
      rw [hnames] at L1
      obtain ⟨xs, hx, A⟩ := inputList_ok E T H rest (i + 1) v.2 G.next (by omega)
        (fun es' hm => he es' (List.mem_cons_of_mem _ hm)) hc.2.2
      refine ⟨xs, hx, ?_⟩
      rw [toACodeL_append, show i + (rest.length + 1) = i + 1 + rest.length by omega]
      refine Acc.append L1 (Acc.cons (stack_put E ?_ ?_ ?_ (by omega)) A)
      · have := (T.tabs.around.keys _ (look_mem T.tabs.f)).1
        simp [PExpr.toAExpr, AExpr.ok, this]
      · simp only [Holds, PExpr.toAExpr, AExpr.stat, T.tabs.f, Op2.eval, bv_add]
        congr 2
      · have h1 : v.1 ∈ (v.2.lines.map QStep.dst).reverse ++ ns := by
          rw [List.mem_append, List.mem_reverse]; exact G.live.symm
        have h2 := List.mem_append_right (v.2.lines.map QStep.dst).reverse T.beta
        have h3 := List.mem_append_right (v.2.lines.map QStep.dst).reverse T.tabs.around.hr
        simp only [PExpr.toAExpr, AExpr.ok, decide_eq_true h1, decide_eq_true h2,
          decide_eq_true h3, Bool.and_self]

/-! ### A shared prefix -/

/-- **What `sharedBase` finds**: at least three inputs, and the last expression of input `i` is a
    query whose word is at `base + 32 i`. -/
theorem sharedBase_spec {inputs : List (List NExpr)} {base : Nat}
    (hb : sharedBase inputs = some base) : 3 ≤ inputs.length ∧
      ∀ i < inputs.length, ∃ es ∈ inputs, ∃ e ∈ es, e.addr? = some (base + 32 * i) := by
  simp only [sharedBase, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some',
    Option.pure_def, Option.some.injEq, exists_and_left, exists_const, List.all_eq_true,
    List.mem_range, beq_iff_eq] at hb
  obtain ⟨es, -, ⟨h3, -⟩, -, b, -, hall, rfl⟩ := hb
  refine ⟨h3, fun i hi => ?_⟩
  obtain ⟨e, ⟨es, hes, hl⟩, ha⟩ := hall i hi
  exact ⟨es, List.mem_of_getElem? hes, e, List.mem_of_getLast? hl, ha⟩

/-- A query's word, when it has an address printed as a number, is a data word. -/
theorem addr_data (H : NamesFit R N) {e : NExpr}
    (he : e.All fun k i rot w => N (colVar k i rot) w) {a : Nat} (ha : e.addr? = some a) :
    DataAt R a := by
  cases e with
  | col k i rot w =>
    cases w with
    | «at» b => cases k <;> simp_all [NExpr.addr?] <;> exact H.dat he
    | sym s b => cases k <;> simp [NExpr.addr?] at ha
  | _ => simp [NExpr.addr?] at ha

/-- **The loop over the last words**: iteration `j` stores `u + mload(base + 32 j) + β`. -/
theorem sharedLoop_ok (E : Env L P.toMainMap R X P.fold) (T : Tabs P.fold P.toMainMap M ns K)
    (hbt : "q_lookup_beta" ∈ ns) (hf : ∀ x ∈ lkLocal, x ∉ ns) {u : String} (hu : u ∈ ns)
    {k base : Nat} (hk : k ≤ R.nst) (hd : ∀ j < k, DataAt R (base + 32 * j)) :
    Acc1 (qC L F) fs (GS L R X ns K 0)
      (cloopPC k "q_lookup_shared_i" (pd k) fun i =>
       [.letE "q_lookup_shared_off" (.op2 .shl (pd 5) (pv "q_lookup_shared_i")),
        .letE "q_lookup_shared_tail" (.load (padd (pm base) (pv "q_lookup_shared_off")) "data"
          (dataIx P.dataBase (base + 32 * i))),
        .letE "q_lookup_shared_compressed"
          (.op3 .addmod (pv u) (pv "q_lookup_shared_tail") (pv "r")),
        .store (padd (pv "q_lookup_f") (pv "q_lookup_shared_off")) "stack" i
          (.op3 .addmod (pv "q_lookup_shared_compressed") (pv "q_lookup_beta") (pv "r"))]).toACode
      (GS L R X ns K k) := by
  -- Strategy: `count_ok`; the byte offset is known in the body, so both addresses are.
  have hsm := E.small
  have hi := hf "q_lookup_shared_i" (by decide)
  refine count_ok (v := fun j => j) (fun j => Dg L R X j) T.around hi (E.free (by decide))
    ⟨rfl, rfl⟩ (fun j hj => ⟨?_, ?_⟩) (fun j hj => ⟨?_, ?_⟩) (fun _ => rfl) fun j hj => ?_
  · simp [PExpr.toAExpr, AExpr.ok]
  · simp only [PExpr.toAExpr, AExpr.stat, look_head]
    rw [lt_eval_ofNat j k (by omega) (by omega)]
  · simp [PExpr.toAExpr, AExpr.ok]
  · simp only [PExpr.toAExpr, AExpr.stat, look_head, Op2.eval, bv_add]
  have S1 := T.around.known hi (BitVec.ofNat 256 j)
  have n1 : "q_lookup_shared_off" ∉ "q_lookup_shared_i" :: ns := by
    simpa using hf "q_lookup_shared_off" (by decide)
  have S2 := S1.known n1 (BitVec.ofNat 256 (32 * j))
  have n2 : "q_lookup_shared_tail" ∉ "q_lookup_shared_off" :: "q_lookup_shared_i" :: ns := by
    simpa using hf "q_lookup_shared_tail" (by decide)
  have S3 := S2.cons "q_lookup_shared_tail"
  have n3 : "q_lookup_shared_compressed" ∉
      "q_lookup_shared_tail" :: "q_lookup_shared_off" :: "q_lookup_shared_i" :: ns := by
    simpa using hf "q_lookup_shared_compressed" (by decide)
  have hd' := hd j hj
  have hF : "q_lookup_f" ∈ ns := (T.around.keys _ (look_mem T.f)).1
  refine Acc1.block_to ["q_lookup_shared_compressed", "q_lookup_shared_tail", "q_lookup_shared_off"]
    (T' := GS L R X ("q_lookup_shared_compressed" :: "q_lookup_shared_tail" ::
      "q_lookup_shared_off" :: "q_lookup_shared_i" :: ns)
      (("q_lookup_shared_off", BitVec.ofNat 256 (32 * j)) ::
        ("q_lookup_shared_i", BitVec.ofNat 256 j) :: K) (j + 1))
    (Acc.cons (Acc1.letE_known (v := BitVec.ofNat 256 (32 * j)) (by simp [PExpr.toAExpr, AExpr.ok])
      ?_ n1 (E.free (by decide)))
    (Acc.cons (Acc1.letE_new S2 (ok_load ?_ ?_ ?_ ?_) n2 (E.free (by decide)))
    (Acc.cons (Acc1.letE_new S3 ?_ n3 (E.free (by decide)))
    (Acc.cons (stack_put E ?_ ?_ ?_ (by omega)) (Acc.nil (SLe.refl _ _))))))
    rfl rfl rfl rfl (fun p hp => ⟨(S1.keys p hp).1, ?_⟩) (DLe.refl _ _)
  · simp only [PExpr.toAExpr, AExpr.stat, look_head, Op2.eval,
      toNat_ofNat_small (show 5 < 2 ^ 32 by decide), bv_shl]
    rw [show j * 2 ^ 5 = 32 * j by omega]
  · simp [PExpr.toAExpr, AExpr.ok]
  · simp only [PExpr.toAExpr, AExpr.stat, look_head, Op2.eval, bv_add]
    rw [Layout.addr, E.dat, ← E.base]
    exact congrArg (fun a => some (BitVec.ofNat 256 a)) hd'.2.symm
  · rw [E.dat, ← E.base]; exact hd'.1
  · rw [← E.base]; exact E.has_data hd'.1 (by omega)
  · simp [PExpr.toAExpr, AExpr.ok, hu, T.around.hr]
  · simp [PExpr.toAExpr, AExpr.ok, hF]
  · have := look_skip (x := "q_lookup_shared_off") (v := BitVec.ofNat 256 (32 * j)) (by decide)
      (look_skip (x := "q_lookup_shared_i") (v := BitVec.ofNat 256 j) (by decide) T.f)
    simp only [Holds, PExpr.toAExpr, AExpr.stat, this, look_head, Op2.eval, bv_add]
    congr 2
  · simp [PExpr.toAExpr, AExpr.ok, hbt, T.around.hr]
  · exact look_skip (fun e => n1 (e ▸ (S1.keys p hp).1)) (S1.keys p hp).2

/-- **The table of the factors is accepted**, in either form. After it the first `k` words of the
    stack region are written, and only names of the emitter have been added to the scope. -/
theorem inputs_ok (E : Env L P.toMainMap R X P.fold) (T : LkScope P.fold P.toMainMap M ns K)
    (H : NamesFit R N) {inputs : List (List NExpr)} (hk : inputs.length ≤ R.nst)
    (he : ∀ es ∈ inputs, ∀ e ∈ es, e.All fun k i rot w => N (colVar k i rot) w)
    (hc : Calls5 F P.toMainMap P.fold (inputsPC P inputs)) :
    ∃ xs, (∀ x ∈ xs, stepName x = true) ∧
      Acc (qC L F) fs (GS L R X ns K 0) (toACodeL (inputsPC P inputs))
        (GS L R X (xs ++ ns) K inputs.length) := by
  -- Strategy: without a shared prefix, `inputList_ok` from no line. With one, the lines of the
  -- prefix and its product with `θ`, then the loop.
  unfold inputsPC at hc ⊢
  split at hc
  · next base hb =>
    obtain ⟨h3, hl⟩ := sharedBase_spec hb
    have hd : ∀ j < inputs.length, DataAt R (base + 32 * j) := fun j hj => by
      obtain ⟨es, hes, e, hee, ha⟩ := hl j hj
      exact addr_data H (he es hes e hee) ha
    have hhead : ∀ e ∈ (inputs.headD []).dropLast, (e.eval P.pow5).Words N := by
      intro e hm
      cases inputs with
      | nil => simp at h3
      | cons es rest =>
        exact eval_words _ (he es List.mem_cons_self e (List.mem_of_mem_dropLast hm))
    rw [sharedPrefixPC] at hc ⊢
    have G := compress_wf H T.nostep P.pow5 T.theta _ (NamesWf.empty ns) (acc := none) (by simp)
      hhead
    set v := compress P.pow5 "q_lookup_theta" ((inputs.headD []).dropLast) none {}
    have G' := G.trans (fresh_wf H T.nostep G.next (.mul · (.nm v.1) "q_lookup_theta")
      (fun _ => rfl) (fun _ y hy => by
        simp only [QStep.reads, QArg.reads, List.mem_append, List.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact G.live
        · exact .inl T.theta) (by simp) (by simp [QStep.helper]))
    set u := v.2.fresh (.mul · (.nm v.1) "q_lookup_theta")
    have hx : ∀ x ∈ (u.2.lines.map QStep.dst).reverse, stepName x = true :=
      fun x hx => G'.next.wf.names x (List.mem_reverse.mp hx)
    refine ⟨_, hx, ?_⟩
    rw [toACodeL_append]
    refine Acc.append (lines_ok E T.tabs.around G'.next.wf (Nat.zero_le _)
      (calls_append.mp hc).1) (Acc.cons (sharedLoop_ok E (T.tabs.append _)
        (List.mem_append_right _ T.beta) (T.fresh_append hx) ?_ hk hd) (Acc.nil (SLe.refl _ _)))
    · rw [List.mem_append, List.mem_reverse]; exact G'.live.symm
  · next hb =>
    obtain ⟨xs, hx, A⟩ := inputList_ok E T H inputs 0 {} (NamesWf.empty ns)
      (by omega) he hc
    exact ⟨xs, hx, by simpa using A⟩

end

end Midfall.Proofs.Coverage.Qvm
