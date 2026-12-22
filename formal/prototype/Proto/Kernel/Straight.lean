import Proto.Kernel.Expr

/-!
# Proto.Kernel.Straight: the `Straight` kernel

## Purpose
PLAN §5.6 kernel `Straight`: a line of `let`, assignment, `mstore` to a named slot, and
`if iszero(c) { revert(0, 0) }`, as an IR value with one emitter, one meaning (a fold), one
computable well-formedness check, and one theorem proved once by induction on the line. A block
built from such a line needs no lowering proof of its own.

## Main definitions
* `SStmt`: the four statements. `Straight.emit`: the emitter.
* `KRes`, `Straight.sem`: the meaning, on variables `V` and store `σ`.
* `SState`, `SStmt.check`, `SStmt.next`, `Straight.wf`: the static check, carrying the bound
  names `ns`, the statically known variable values `K`, and the meaningful slots `D`.
* `Straight.fp`: the footprint (the 32 bytes of each `mstore`).
* `KInv`, `KPost`: the kernel's representation invariant and post-condition.

## Main statements
* `Straight.triple`: for every well-formed line, from any state satisfying the invariant, every
  run of the emitted code ends as the meaning says, and such a run exists.

## Proof strategy
Induction on the line, generalising the static state, footprint, variables, store and machine
state. Each statement is one `wp` lemma (`wpS_let`, `wpS_assign`, `wpS_mstore`, `wpS_guard`)
whose value comes from the one expression lemma `WExpr.wpVal`; the induction hypothesis is the
continuation (`Triple.cons_wp`). The address of an `mstore` is the slot's address because the
static evaluator says so (`WExpr.stat_sound`) — a check on the IR value, not a `wp` fact.

## Assumptions
None. Restrictions (checked by `wf`): no shadowing (`let x` needs `x` fresh, as Yul requires);
assignments only to bound names; every `mstore` address statically known and equal to the
named slot's address; every memory read meaningful.

## References
PLAN §5.6; SPEC §5.3, §5.7.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge Proto.WpTac

section Lemmas
variable {O : Oracles} {funs : FunEnv (YD O)}

/-- `revert(0, 0)` as a statement. -/
def revertStmt : Stmt Op := .exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])

/-- The state `revert(0, 0)` leaves: halted with revert and empty data. -/
def revertSt (st : EvmState) : EvmState :=
  { touchMemory st 0 0 with halted := some (.revert, []) }

/-- The state `mstore(p, v)` leaves. -/
def mstoreSt (st : EvmState) (p : Nat) (v : U256) : EvmState :=
  { touchMemory st p 32 with memory := storeWord st.memory p v }

/-- Leaving a block that declared nothing restores the same environment. -/
theorem restore_self (V : VEnv (YD O)) : restore V V = V := by simp [restore]

/-- The block `{ revert(0, 0) }` halts exactly with revert and empty data, at any fuel ≥ 8.
    (Fuel is peeled by `obtain`; `wp_run` executes the rest with symbolic `V`, `st`.) -/
theorem wpS_revertBlock (V : VEnv (YD O)) (st : EvmState)
    {Q : VEnv (YD O) → EvmState → Outcome → Prop} (h : Q V (revertSt st) .halt) :
    ∀ m, 8 ≤ m → wpS (YD O) (BO O) (C0 O) m funs V st (.block [revertStmt]) Q := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
  simp only [revertStmt]
  wp_run
  rw [restore_self]; exact h

/-- `let x := e`, given the value of `e`. -/
theorem wpS_let {V : VEnv (YD O)} {d : Nat} {st : EvmState} {x : String} {e : Expr Op} {v : U256}
    (hv : WpVal funs V d st e v) {Q : VEnv (YD O) → EvmState → Outcome → Prop}
    (hQ : ∀ st', Same st st' → Q ((x, v) :: V) st' .normal) :
    wpS (YD O) (BO O) (C0 O) (d + 1) funs V st (.letDecl [x] (some e)) Q :=
  hv d (Nat.le_refl _) st (Same.refl st) _ (fun st' hs => ⟨rfl, hQ st' hs⟩)

/-- `x := e`, given the value of `e`. -/
theorem wpS_assign {V : VEnv (YD O)} {d : Nat} {st : EvmState} {x : String} {e : Expr Op}
    {v : U256} (hv : WpVal funs V d st e v) {Q : VEnv (YD O) → EvmState → Outcome → Prop}
    (hQ : ∀ st', Same st st' → Q (vset V x v) st' .normal) :
    wpS (YD O) (BO O) (C0 O) (d + 1) funs V st (.assign [x] e) Q :=
  hv d (Nat.le_refl _) st (Same.refl st) _ (fun st' hs => ⟨rfl, by rw [← vset_eq] at hQ; exact hQ st' hs⟩)

/-- `mstore(a, e)`, given the values of `a` and `e`. -/
theorem wpS_mstore {V : VEnv (YD O)} {da de : Nat} {st : EvmState} {a e : Expr Op} {va ve : U256}
    (ha : WpVal funs V da st a va) (he : WpVal funs V de st e ve)
    {Q : VEnv (YD O) → EvmState → Outcome → Prop}
    (hQ : ∀ st', Same st st' → Q V (mstoreSt st' va.toNat ve) .normal) :
    wpS (YD O) (BO O) (C0 O) (max (max 1 de + 1) da + 3) funs V st
      (.exprStmt (.builtin .mstore [a, e])) Q := by
  refine wpS_exprStmt ?_
  refine wpE_builtin_of_args (WpArgs.cons ha (WpArgs.cons he (WpArgs.nil st))) ?_ _ (by omega)
  intro st1 hs1
  exact ⟨[], _, rfl, hQ st1 hs1⟩

/-- `if iszero(c) { revert(0, 0) }`, given the value `w` of `c`: continue if `w ≠ 0`, halt with
    revert and empty data if `w = 0`. -/
theorem wpS_guard {V : VEnv (YD O)} {d : Nat} {st : EvmState} {c : Expr Op} {w : U256}
    (hv : WpVal funs V d st c w) {Q : VEnv (YD O) → EvmState → Outcome → Prop}
    (h1 : w ≠ 0 → ∀ st', Same st st' → Q V st' .normal)
    (h2 : w = 0 → ∀ st', Same st st' → Q V (revertSt st') .halt) :
    wpS (YD O) (BO O) (C0 O) (d + 9 + 1) funs V st
      (.cond (.builtin .iszero [c]) [revertStmt]) Q := by
  have hz : WpVal funs V (max 1 d + 1 + 1) st (.builtin .iszero [c]) (b2w (decide (w = 0))) :=
    WpVal.builtin (WpArgs.cons hv (WpArgs.nil st)) (fun st' hs => ⟨st', hs, rfl⟩)
  rw [wpS]
  refine hz (d + 9) (by omega) st (Same.refl st) _ ?_
  intro st' hs
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · refine h1 ?_ st' hs
    have := b2w_eq_zero (by rwa [zeroW] at h0)
    exact of_decide_eq_false this
  · refine wpS_revertBlock V st' (h2 ?_ st' hs) _ (by omega)
    exact of_decide_eq_true (b2w_ne_zero (by rwa [zeroW] at h0))

end Lemmas

/-! ### The IR -/

/-- Statements of a straight line. -/
inductive SStmt
  /-- `let x := e`. -/
  | letE (x : String) (e : WExpr)
  /-- `x := e`, to a bound variable (a local, or a long-lived variable such as a cursor). -/
  | assign (x : String) (e : WExpr)
  /-- `mstore(a, e)`, where the IR names the slot `r[i]` that the address `a` must land on. The
      slot is not printed; it is what the meaning and the check speak about. -/
  | mstore (a : WExpr) (r : RegionName) (i : Nat) (e : WExpr)
  /-- `if iszero(c) { revert(0, 0) }`. -/
  | guard (c : WExpr)
  deriving DecidableEq, Repr

/-- **Emitter** of one statement. -/
def SStmt.emit (L : Layout) : SStmt → Stmt Op
  | .letE x e => .letDecl [x] (some (e.toYul L))
  | .assign x e => .assign [x] (e.toYul L)
  | .mstore a _ _ e => .exprStmt (.builtin .mstore [a.toYul L, e.toYul L])
  | .guard c => .cond (.builtin .iszero [c.toYul L]) [revertStmt]

/-- **Emitter** of a line. -/
def Straight.emit (L : Layout) (ss : List SStmt) : List (Stmt Op) := ss.map (SStmt.emit L)

/-- Result of the kernel meaning. -/
inductive KRes
  /-- Normal end with variables `V` and store `σ`. -/
  | next (V : List (String × U256)) (σ : Store)
  /-- A guard failed. -/
  | reject

/-- **Meaning** of a line: a left fold. `let` binds, assignment updates, `mstore` sets the named
    slot, a guard on 0 rejects. -/
def Straight.sem (cd : List UInt8) : List SStmt → List (String × U256) → Store → KRes
  | [], V, σ => .next V σ
  | .letE x e :: ss, V, σ => Straight.sem cd ss ((x, e.eval cd V σ) :: V) σ
  | .assign x e :: ss, V, σ => Straight.sem cd ss (vset V x (e.eval cd V σ)) σ
  | .mstore _ r i e :: ss, V, σ => Straight.sem cd ss V (σ.set (.mem r i) (e.eval cd V σ))
  | .guard c :: ss, V, σ => if c.eval cd V σ = 0 then .reject else Straight.sem cd ss V σ

/-- Static state of the check. -/
structure SState where
  /-- Names bound, innermost first. -/
  ns : List String
  /-- Variable values known statically. -/
  K  : List (String × U256)
  /-- Meaningful memory slots. -/
  D  : List Slot

/-- Known values after `x` gets a value statically known as `o` (or unknown). -/
def kset (K : List (String × U256)) (x : String) (o : Option U256) : List (String × U256) :=
  (match o with | some v => [(x, v)] | none => []) ++ K.filter (fun p => decide (p.1 ≠ x))

/-- The check on one statement. -/
def SStmt.check (L : Layout) (S : SState) : SStmt → Bool
  | .letE x e => e.ok L S.ns S.D && decide (x ∉ S.ns)
  | .assign x e => e.ok L S.ns S.D && decide (x ∈ S.ns)
  | .mstore a r i e => a.ok L S.ns S.D && e.ok L S.ns S.D && (Slot.mem r i).valid L
      && decide (a.stat S.K = some (BitVec.ofNat 256 (L.addr r i)))
  | .guard c => c.ok L S.ns S.D

/-- The static state after one statement. -/
def SStmt.next (L : Layout) (S : SState) : SStmt → SState
  | .letE x e => ⟨x :: S.ns, kset S.K x (e.stat S.K), S.D⟩
  | .assign x e => ⟨S.ns, kset S.K x (e.stat S.K), S.D⟩
  | .mstore _ r i _ =>
      ⟨S.ns, S.K, S.D.filter (fun y => y.disjointB L [(L.addr r i, 32)]) ++ [.mem r i]⟩
  | .guard _ => S

/-- **Well-formedness** of a line, computable. -/
def Straight.wf (L : Layout) : SState → List SStmt → Bool
  | _, [] => true
  | S, s :: ss => s.check L S && Straight.wf L (s.next L S) ss

/-- The static state at the end of a line. -/
def Straight.fin (L : Layout) : SState → List SStmt → SState
  | S, [] => S
  | S, s :: ss => Straight.fin L (s.next L S) ss

/-- Footprint of a line: the 32 bytes of each `mstore`. -/
def Straight.fp (L : Layout) : List SStmt → Ivs
  | [] => []
  | .mstore _ r i _ :: ss => (L.addr r i, 32) :: Straight.fp L ss
  | _ :: ss => Straight.fp L ss

/-- **Kernel invariant**: memory holds `σ` on `D`; memory is unchanged since `st0` outside `FP`;
    not halted; same call environment as `st0`. -/
def KInv (L : Layout) (st0 : EvmState) (D : List Slot) (σ : Store) (FP : Ivs) (st : EvmState) :
    Prop :=
  (∀ r i, Slot.mem r i ∈ D → loadWord st.memory (L.addr r i) = σ (.mem r i)) ∧
  Unchanged FP st0.memory st.memory ∧ st.halted = none ∧ st.env = st0.env

/-- **Kernel post-condition** of a line, decided by its meaning. -/
def KPost (L : Layout) (st0 : EvmState) (S : SState) (ss : List SStmt) (FP : Ivs)
    (V : List (String × U256)) (σ : Store) (Vy : List (String × U256)) (st' : EvmState)
    (o : Outcome) : Prop :=
  match Straight.sem st0.env.calldata ss V σ with
  | .next V' σ' => o = .normal ∧ Vy = V' ∧
      KInv L st0 (Straight.fin L S ss).D σ' (FP ++ Straight.fp L ss) st'
  | .reject => o = .halt ∧ Rejected st'

/-! ### Static facts -/

/-- Lookup in a filtered list of known values. -/
theorem look_filter_ne (K : List (String × U256)) (x y : String) :
    look (K.filter (fun p => decide (p.1 ≠ x))) y = if x = y then none else look K y := by
  induction K with
  | nil => simp [look]
  | cons p K ih =>
      obtain ⟨z, w⟩ := p
      by_cases hz : z = x
      · subst hz
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ite_false, ih, look_cons]
        by_cases h : z = y <;> simp [h]
      · simp only [List.filter_cons, ne_eq, hz, not_false_eq_true, decide_true, ite_true,
          look_cons, ih]
        by_cases h : z = y
        · subst h; simp [Ne.symm hz]
        · by_cases h' : x = y <;> simp [h, h']

/-- Lookup in `kset`. -/
theorem look_kset (K : List (String × U256)) (x y : String) (o : Option U256) :
    look (kset K x o) y = if x = y then o else look K y := by
  cases o with
  | none => simpa [kset] using look_filter_ne K x y
  | some v =>
      simp only [kset, List.singleton_append, look_cons, look_filter_ne]
      by_cases h : x = y <;> simp [h]

/-- Known values stay true after `x` is set to `v`, when what `kset` records about `x` is `v`. -/
theorem kset_ok {K V V' : List (String × U256)} {x : String} {o : Option U256} {v : U256}
    (hK : KOk K V) (ho : ∀ w, o = some w → w = v) (hx : look V' x = some v)
    (hy : ∀ y, x ≠ y → look V' y = look V y) : KOk (kset K x o) V' := by
  intro y w h
  rw [look_kset] at h
  by_cases hxy : x = y
  · subst hxy; simp only [ite_true] at h; rw [ho w h]; exact hx
  · simp only [hxy, ite_false] at h; rw [hy y hxy]; exact hK y w h

/-! ### Machine facts -/

/-- The invariant survives a step that changes only `activeWords`. -/
theorem KInv.same {L : Layout} {st0 : EvmState} {D : List Slot} {σ : Store} {FP : Ivs}
    {st st' : EvmState} (h : KInv L st0 D σ FP st) (hs : Same st st') : KInv L st0 D σ FP st' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨m, e, ha⟩ := hs
  exact ⟨fun r i hr => by rw [m]; exact h1 r i hr, fun a ha' => by rw [m]; exact h2 a ha',
    by rw [ha]; exact h3, by rw [e]; exact h4⟩

/-- The invariant after `mstore` at slot `r[i]`: the slot holds the value, slots disjoint from it
    keep theirs, the footprint grows by its 32 bytes. -/
theorem KInv.store {L : Layout} {st0 : EvmState} {D : List Slot} {σ : Store} {FP : Ivs}
    {st : EvmState} (h : KInv L st0 D σ FP st) {r : RegionName} {i : Nat}
    (hv : i < (L.region r).words) (v : U256) :
    KInv L st0 (D.filter (fun y => y.disjointB L [(L.addr r i, 32)]) ++ [.mem r i])
      (σ.set (.mem r i) v) (FP ++ [(L.addr r i, 32)]) (mstoreSt st (L.addr r i) v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hlt := L.addr_lt hv
  refine ⟨?_, ?_, h3, h4⟩
  · intro r' i' hm
    rcases List.mem_append.mp hm with hf | hs
    · rw [List.mem_filter] at hf
      obtain ⟨hD, hdis⟩ := hf
      simp only [Slot.disjointB, Slot.bytes, List.all_cons, List.all_nil, Bool.and_true,
        ivDisjoint, Bool.or_eq_true, decide_eq_true_eq] at hdis
      have hne : Slot.mem r' i' ≠ Slot.mem r i := by
        intro he; cases he; omega
      simp only [mstoreSt, Store.set, if_neg hne]
      rw [Word.loadWord_storeWord_disjoint _ _ _ _ (by omega)]
      exact h1 r' i' hD
    · simp only [List.mem_singleton, Slot.mem.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp [mstoreSt, Store.set, Word.loadWord_storeWord_same]
  · intro a ha
    simp only [mstoreSt]
    rw [storeWord_outside _ _ _ _ (fun h' => ha ⟨(L.addr r i, 32), by simp, h'⟩)]
    exact h2 a (fun ⟨iv, hiv, h5⟩ => ha ⟨iv, List.mem_append_left _ hiv, h5⟩)

/-! ### The kernel theorem -/

/-- Fuel for one statement. -/
def SStmt.fuel : SStmt → Nat
  | .letE _ e | .assign _ e => e.depth + 1
  | .mstore a _ _ e => max (max 1 e.depth + 1) a.depth + 3
  | .guard c => c.depth + 10

/-- **The `Straight` kernel.** Reading guide:
    * Statement: for every line `ss` that passes `Straight.wf` from the static state `S`, from
      any machine state satisfying the invariant (`KInv`) whose variables `V` have the names
      `S.ns` and satisfy the known values `S.K`, every run of `Straight.emit L ss` ends as the
      meaning `Straight.sem` says (`KPost`), and such a run exists.
    * Hypotheses: `hwf` (scoping, freshness, address checks — all decided on the IR value);
      `hns` (the names are exactly those bound; needed so every name read is bound); `hK` (the
      known values are true; needed for the `mstore` address check); `hI` (memory holds `σ` on
      `S.D`).
    * Does not say: anything about a line that fails `wf` (e.g. an `mstore` whose address is
      not statically the slot's address).
    * Used in: `Straight.holds`, and per iteration in the loop kernel. -/
theorem Straight.triple (L : Layout) (O : Oracles) (funs : FunEnv (YD O)) (st0 : EvmState) :
    ∀ (ss : List SStmt) (S : SState) (FP : Ivs) (V : List (String × U256)) (σ : Store)
      (st : EvmState),
      Straight.wf L S ss = true → V.map Prod.fst = S.ns → KOk S.K V → KInv L st0 S.D σ FP st →
      Triple O funs V st (Straight.emit L ss) (KPost L st0 S ss FP V σ) := by
  -- Strategy: induction on the line, everything else generalised. For `s :: ss`:
  -- (1) the value lemma `WExpr.wpVal` (anchored at the current state) gives each expression's
  --     value, with calldata rewritten to `st0`'s (the invariant keeps the call environment);
  -- (2) one `wp` lemma for `s`, whose normal continuation is the induction hypothesis from
  --     `s.next L S`, the meaning's next variables/store, and the next state;
  -- (3) the continuation's post-condition is the line's, because `sem`, `fin` and `fp` unfold
  --     by one step (only the footprint needs `List.append_assoc`);
  -- (4) a failing guard: the meaning rejects and the run halts with revert and empty data.
  intro ss
  induction ss with
  | nil =>
      intro S FP V σ st _ _ _ hI
      exact Triple.nil ⟨rfl, rfl, by simpa [Straight.fin, Straight.fp] using hI⟩
  | cons s ss ih =>
      intro S FP V σ st hwf hns hK hI
      simp only [Straight.wf, Bool.and_eq_true] at hwf
      obtain ⟨hc, hrest⟩ := hwf
      -- Step 1.
      have hns' : ∀ x ∈ S.ns, ∃ v, look V x = some v :=
        fun x hx => look_some_of_mem V x (hns ▸ hx)
      have hcd : st.env.calldata = st0.env.calldata := by rw [hI.2.2.2]
      have hval : ∀ e : WExpr, e.ok L S.ns S.D = true →
          WpVal funs V e.depth st (e.toYul L) (e.eval st0.env.calldata V σ) := by
        intro e he; rw [← hcd]; exact WExpr.wpVal funs L σ S.D S.ns V st hns' hI.1 e he
      cases s with
      | letE x e =>
          -- Step 2 (`let`): a fresh name is bound; known values updated by `kset`.
          simp only [SStmt.check, Bool.and_eq_true, decide_eq_true_eq] at hc
          refine Triple.cons_wp _ (wpS_let (hval e hc.1) fun st' hs => ⟨?_⟩)
          refine ih _ FP _ σ st' hrest (by simp [SStmt.next, hns]) ?_ (hI.same hs)
          refine kset_ok hK (fun w hw => (WExpr.stat_sound hK st0.env.calldata σ e w hw).symm) ?_ ?_
          · simp [look_cons]
          · intro y hxy; simp [look_cons, hxy]
      | assign x e =>
          -- Step 2 (assignment): the bound name is updated in place.
          simp only [SStmt.check, Bool.and_eq_true, decide_eq_true_eq] at hc
          refine Triple.cons_wp _ (wpS_assign (hval e hc.1) fun st' hs => ⟨?_⟩)
          refine ih _ FP _ σ st' hrest (by simp [SStmt.next, vset_names, hns]) ?_ (hI.same hs)
          refine kset_ok hK (fun w hw => (WExpr.stat_sound hK st0.env.calldata σ e w hw).symm) ?_ ?_
          · exact look_vset_same V x _ (hns ▸ hc.2)
          · intro y hxy; exact look_vset_ne V x y _ hxy
      | mstore a r i e =>
          -- Step 2 (`mstore`): the address is the slot's (static check), the slot gets the value.
          simp only [SStmt.check, Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨ha, he⟩, hvalid⟩, hstat⟩ := hc
          have hvi : i < (L.region r).words := by simpa [Slot.valid] using hvalid
          have hlt := L.addr_lt hvi
          have haddr := WExpr.stat_sound hK st0.env.calldata σ a _ hstat
          refine Triple.cons_wp _ (wpS_mstore (hval a ha) (hval e he) fun st' hs => ⟨?_⟩)
          rw [haddr, toNat_ofNat_small (by omega)]
          refine (ih _ (FP ++ [(L.addr r i, 32)]) V _ _ hrest hns hK
            ((hI.same hs).store hvi _)).conseq ?_
          -- Step 3: only the footprint needs re-association.
          intro Vy st'' o hq
          simp only [KPost, Straight.sem, Straight.fin, Straight.fp] at hq ⊢
          split at hq
          · simpa [List.append_assoc] using hq
          · exact hq
      | guard c =>
          -- Step 2 (guard), and step 4 for its failing branch.
          simp only [SStmt.check] at hc
          refine Triple.cons_wp _ (wpS_guard (hval c hc) (fun hw st' hs => ⟨?_⟩) ?_)
          · refine (ih S FP V σ st' hrest hns hK (hI.same hs)).conseq ?_
            intro Vy st'' o hq
            simp only [KPost, Straight.sem, ite_cond_eq_false _ _ (eq_false hw), Straight.fin, Straight.fp] at hq ⊢
            exact hq
          · intro hw st' _
            simp only [KPost, Straight.sem, if_pos hw]
            refine ⟨?_, ?_⟩ <;> first | trivial | rfl

end Proto
