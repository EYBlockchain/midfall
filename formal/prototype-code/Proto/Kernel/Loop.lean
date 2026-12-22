import Proto.Kernel.StraightHolds
import Proto.Engine.LoopTriple

/-!
# Proto.Kernel.Loop: the `Loop` kernel

## Purpose
PLAN §5.6 kernel `Loop`: a counted loop `for {} c {} { body }` whose body is a straight line,
the same text at every iteration; only the slots the IR names depend on the iteration `i`. The
loop's meaning is the fold of the body's meaning over `i < n`; one theorem, proved once, says the
code meets it.

## Main definitions
* `Loop.sem`: the fold of `Straight.sem` over the iterations, dropping the body's `let`s.
* `LPost`: the loop's post-condition, decided by `Loop.sem`.
* `Loop.Facts`: the static facts about the IR value (per-iteration static states, condition,
  footprints) — all decided on the IR, no `wp`.

## Main statements
* `Straight.sem_KOk`: the statically known values at the end of a line are true.
* `Loop.triple`: the `Loop` kernel.

## Proof strategy
`Triple.loop` with the invariant "the meaning from the start equals the meaning of the
remaining `n - i` iterations from the current variables and store; names, known values and the
kernel invariant hold for the static state `S i`". One iteration is `Straight.triple` for
`body i` (the code is `body 0`'s, by `hemit`). The condition's value comes from its static value.

## Assumptions
None. Restrictions: empty `init` and `post`; the static states `S i` are part of the IR value.

## References
PLAN §5.6; SPEC §5.6.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge

/-- Known values at the end of a well-formed line are true of its final variables.
    *Proof:* induction on the line, as in `Straight.triple` (`kset_ok`). -/
theorem Straight.sem_KOk (L : Layout) (cd : List UInt8) : ∀ (ss : List SStmt) (S : SState)
    (V : List (String × U256)) (σ : Store) (V' : List (String × U256)) (σ' : Store),
    Straight.wf L S ss = true → V.map Prod.fst = S.ns → KOk S.K V →
    Straight.sem cd ss V σ = .next V' σ' → KOk (Straight.fin L S ss).K V' := by
  intro ss; induction ss with
  | nil => intro S V σ V' σ' _ _ hK h; cases h; exact hK
  | cons s ss ih =>
      intro S V σ V' σ' hwf hns hK h
      simp only [Straight.wf, Bool.and_eq_true] at hwf
      obtain ⟨hc, hrest⟩ := hwf
      cases s with
      | letE x e =>
          refine ih _ _ _ _ _ hrest (by simp [SStmt.next, hns]) ?_ h
          refine kset_ok hK (fun w hw => (WExpr.stat_sound hK cd σ e w hw).symm) ?_ ?_
          · simp [look_cons]
          · intro y hxy; simp [look_cons, hxy]
      | assign x e =>
          simp only [SStmt.check, Bool.and_eq_true, decide_eq_true_eq] at hc
          refine ih _ _ _ _ _ hrest (by simp [SStmt.next, vset_names, hns]) ?_ h
          refine kset_ok hK (fun w hw => (WExpr.stat_sound hK cd σ e w hw).symm) ?_ ?_
          · exact look_vset_same V x _ (hns ▸ hc.2)
          · intro y hxy; exact look_vset_ne V x y _ hxy
      | mstore => exact ih _ _ _ _ _ hrest hns hK h
      | guard c =>
          simp only [Straight.sem] at h
          split at h
          · cases h
          · exact ih _ _ _ _ _ hrest hns hK h

/-- Dropping a line's `let`s: names and lookups of the outer variables. -/
theorem drop_lets {Vb : List (String × U256)} {lets ns : List String}
    (h : Vb.map Prod.fst = lets ++ ns) :
    (Vb.drop lets.length).map Prod.fst = ns ∧
      ∀ x, x ∉ lets → look (Vb.drop lets.length) x = look Vb x := by
  refine ⟨by rw [List.map_drop, h]; simp, fun x hx => ?_⟩
  have ht : (Vb.take lets.length).map Prod.fst = lets := by rw [List.map_take, h]; simp
  conv => rhs; rw [← List.take_append_drop lets.length Vb]
  rw [look_append_of_not_mem (by rw [ht]; exact hx)]

/-- **Meaning of the loop**: `k` iterations left, at iteration `i`; each runs `body i` and drops
    the variables it declared (the block's `restore`). -/
def Loop.sem (cd : List UInt8) (body : Nat → List SStmt) :
    Nat → Nat → List (String × U256) → Store → KRes
  | 0, _, V, σ => .next V σ
  | k + 1, i, V, σ =>
      match Straight.sem cd (body i) V σ with
      | .next V' σ' => Loop.sem cd body k (i + 1) (V'.drop (V'.length - V.length)) σ'
      | .reject => .reject

/-- **Static facts of a loop IR value.** For every iteration `i`, the static state `S i` at the
    head; all are checks on the IR, not facts about runs. -/
structure Loop.Facts (L : Layout) (c : WExpr) (body : Nat → List SStmt) (n : Nat)
    (S : Nat → SState) (FP : Nat → Ivs) : Prop where
  /-- The body's text does not depend on `i`. -/
  emit : ∀ i, Straight.emit L (body i) = Straight.emit L (body 0)
  /-- The bound names do not change. -/
  ns : ∀ i, (S i).ns = (S 0).ns
  /-- Each body is well formed at its head state. -/
  wf : ∀ i < n, Straight.wf L (S i) (body i) = true
  /-- Known values at `i + 1` are outer variables known at the end of body `i`. -/
  K : ∀ i < n, ∀ x v, look (S (i + 1)).K x = some v →
    x ∈ (S i).ns ∧ look (Straight.fin L (S i) (body i)).K x = some v
  /-- Meaningful slots at `i + 1` are meaningful at the end of body `i`. -/
  D : ∀ i < n, ∀ y ∈ (S (i + 1)).D, y ∈ (Straight.fin L (S i) (body i)).D
  /-- The footprint grows by the body's. -/
  fp : ∀ i < n, FP (i + 1) = FP i ++ Straight.fp L (body i)
  /-- The condition is well scoped and statically `i < n`. -/
  cond : ∀ i ≤ n, c.ok L (S i).ns (S i).D = true ∧ c.stat (S i).K = some (b2w (decide (i < n)))

/-- **Loop post-condition**, decided by `Loop.sem`. -/
def LPost (L : Layout) (st0 : EvmState) (body : Nat → List SStmt) (n : Nat) (S : Nat → SState)
    (FP : Nat → Ivs) (V : List (String × U256)) (σ : Store) (Vy : List (String × U256))
    (st' : EvmState) (o : Outcome) : Prop :=
  match Loop.sem st0.env.calldata body n 0 V σ with
  | .next V' σ' => o = .normal ∧ Vy = V' ∧ KInv L st0 (S n).D σ' (FP n) st'
  | .reject => o = .halt ∧ Rejected st'

/-- **The `Loop` kernel.** Reading guide:
    * Statement: for a loop IR value with its static facts, from any state with the names
      `(S 0).ns`, the known values `(S 0).K` true, and the kernel invariant at `S 0`, every run of
      `for {} c {} { body 0 }` ends as `Loop.sem` says, and such a run exists.
    * Hypotheses: `hF` — every per-iteration fact (scoping, addresses, the condition counting to
      `n`, footprints) is a static fact about the IR value; none mentions a run.
    * Does not say: anything about `init`/`post` (must be empty).
    * Used in: `Proto.Kernel.Instances` (the evaluation loop). -/
theorem Loop.triple (L : Layout) (O : Oracles) (funs : FunEnv (YD O)) (st0 : EvmState)
    (c : WExpr) (body : Nat → List SStmt) (n : Nat) (S : Nat → SState) (FP : Nat → Ivs)
    (hF : Loop.Facts L c body n S FP) (V : List (String × U256)) (σ : Store) (st : EvmState)
    (hns : V.map Prod.fst = (S 0).ns) (hK : KOk (S 0).K V) (hI : KInv L st0 (S 0).D σ (FP 0) st) :
    Triple O funs V st [.forLoop [] (c.toYul L) [] (Straight.emit L (body 0))]
      (LPost L st0 body n S FP V σ) := by
  -- Strategy: `Triple.loop` with the invariant described in the module header.
  -- (1) the invariant is insensitive to `activeWords`; (2) the condition's value is its static
  -- value `b2w (i < n)`; (3) one iteration is `Straight.triple` for `body i`; its normal end
  -- gives the invariant at `i + 1` (names and known values survive dropping the body's `let`s,
  -- by `drop_lets` and `Straight.sem_KOk`), its rejection is the loop's; (4) the exit is at
  -- `i = n`, where the remaining meaning is `next`.
  let Inv : Nat → VEnv (YD O) → EvmState → Prop := fun i Vi sti =>
    i ≤ n ∧ ∃ σi, Loop.sem st0.env.calldata body n 0 V σ = Loop.sem st0.env.calldata body (n - i) i Vi σi ∧
      Vi.map Prod.fst = (S i).ns ∧ KOk (S i).K Vi ∧ KInv L st0 (S i).D σi (FP i) sti
  have hlen : ∀ i (Vi : List (String × U256)), Vi.map Prod.fst = (S i).ns →
      Vi.length = V.length := by
    intro i Vi h
    rw [← List.length_map (f := Prod.fst), h, hF.ns i, ← hns, List.length_map]
  refine Triple.loop n Inv ?_ ?_ ?_ ?_ ⟨Nat.zero_le _, σ, rfl, hns, hK, hI⟩
  · -- Step 1.
    rintro i Vi sti sti' ⟨hi, σi, hm, hn, hk, hI'⟩ hs
    exact ⟨hi, σi, hm, hn, hk, hI'.same hs⟩
  · -- Step 2.
    rintro i Vi sti ⟨hi, σi, _, hn, hk, hI'⟩
    obtain ⟨hok, hst⟩ := hF.cond i hi
    have hns' : ∀ x ∈ (S i).ns, ∃ v, look Vi x = some v :=
      fun x hx => look_some_of_mem Vi x (hn ▸ hx)
    have hv := WExpr.wpVal (hoist (YD O) [] :: funs) L σi (S i).D (S i).ns Vi sti hns' hI'.1 c hok
    rw [WExpr.stat_sound hk _ σi c _ hst] at hv
    refine ⟨_, _, hv, ?_⟩
    by_cases h : i < n <;> simp [h, b2w]
  · -- Step 3.
    rintro i Vi sti hlt ⟨hi, σi, hm, hn, hk, hI'⟩
    have T := Straight.triple L O (hoist (YD O) (Straight.emit L (body 0)) :: hoist (YD O) [] :: funs)
      st0 (body i) (S i) (FP i) Vi σi sti (hF.wf i hlt) hn hk hI'
    rw [hF.emit i] at T
    refine T.conseq ?_
    intro Vb stb o hq
    simp only [KPost] at hq
    have hrem : n - i = (n - (i + 1)) + 1 := by omega
    cases hs : Straight.sem st0.env.calldata (body i) Vi σi with
    | reject =>
        rw [hs] at hq
        obtain ⟨rfl, hrej⟩ := hq
        show LPost L st0 body n S FP V σ _ stb .halt
        simp only [LPost]
        rw [hm, hrem]
        simp only [Loop.sem, hs]
        exact ⟨trivial, hrej⟩
    | next Vb' σb =>
        rw [hs] at hq
        obtain ⟨rfl, rfl, hIb⟩ := hq
        have hnames := Straight.sem_names L _ (body i) (S i) _ σi _ _ hn hs
        rw [Straight.fin_ns] at hnames
        have hfresh := Straight.lets_fresh L (body i) (S i) (hF.wf i hlt)
        obtain ⟨hdn, hdl⟩ := drop_lets hnames
        have hk' := Straight.sem_KOk L _ (body i) (S i) Vi σi _ _ (hF.wf i hlt) hn hk hs
        have hlenb : Vb.length - Vi.length = (Straight.lets (body i)).length := by
          rw [← List.length_map (f := Prod.fst) (as := Vb), hnames, ← List.length_map (as := Vi), hn]
          simp
        have hres : restore Vi Vb = Vb.drop (Straight.lets (body i)).length := by
          simp only [restore]; rw [hlenb]
        show Inv (i + 1) (restore Vi Vb) stb
        rw [hres]
        refine ⟨hlt, σb, ?_, ?_, ?_, ?_⟩
        · rw [hm, hrem]; simp only [Loop.sem, hs]; rw [hlenb]
        · rw [hdn, hF.ns (i + 1), hF.ns i]
        · intro x v hx
          obtain ⟨hxn, hxk⟩ := hF.K i hlt x v hx
          rw [hdl x (fun h => hfresh x h hxn)]
          exact hk' x v hxk
        · refine ⟨fun r j hj => hIb.1 r j (hF.D i hlt _ hj), ?_, hIb.2.2⟩
          rw [hF.fp i hlt]; exact hIb.2.1
  · -- Step 4.
    rintro i Vi sti ⟨hi, σi, hm, hn, hk, hI'⟩ hnlt
    have hin : i = n := by omega
    subst hin
    have hr : restore V Vi = Vi := by
      simp only [restore]; rw [hlen i Vi hn]; simp
    show LPost L st0 body i S FP V σ (restore V Vi) sti .normal
    simp only [LPost]
    rw [hm, Nat.sub_self]
    simp only [Loop.sem]
    exact ⟨trivial, hr, hI'⟩

end Proto
