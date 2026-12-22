import Proto.Kernel.Straight

/-!
# Proto.Kernel.StraightHolds: every straight line is a block

## Purpose
Turns the kernel theorem `Straight.triple` into the block contract `Holds` of SPEC §5.3, once for
all lines: the code is the line in a Yul block `{ … }` (so its `let`s go out of scope), the
specification (`Straight.spec`) is computed from the line — reads, writes, needs and meaning —
and `Straight.holds` proves the contract. A block written as a line needs no proof of its own.

## Main definitions
* `WExpr.loads`, `WExpr.vars`, `SStmt.loads`, `SStmt.vars`: what a line reads.
* `Straight.memReads`, `Straight.memWrites`, `Straight.assigned`, `Straight.lets`.
* `Store.withVars`: the store whose variable slots are read from an environment.
* `Straight.spec K0 ss`: the computed `BlockSpec`; `K0` are variable values the line may rely on
  (the `pre` of the block).

## Main statements
* `Straight.sem_names`, `Straight.fin_ns`, `Straight.lets_fresh`, `Straight.sem_look`,
  `Straight.sem_store`: what the meaning does to names, variables and slots.
* `Straight.holds`: for every line and every `K0`, `Holds L [{ line }] (Straight.spec K0 ss)`.

## Proof strategy
`Straight.holds`: enter the block (`Triple.block_cons`), apply `Straight.triple` from the static
state `⟨Γ, K0, memReads⟩`, and translate `KPost` into `BlockPost`: the environment after the
block is the long-lived variables only (the `let`s are fresh and dropped by `restore`), so it is
`envOf` of the new store; the written slots read back because `wf` put them in the final `D`;
memory outside the footprint is unchanged. The frame of the meaning is three small inductions.

## Assumptions
None. Restriction: the long-lived variables are the fixed list `Γ = [r, proof_cptr]`.

## References
PLAN §5.6, SPEC §5.3.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge

/-! ### What a line reads and writes -/

/-- Memory slots an expression reads. -/
def WExpr.loads : WExpr → List Slot
  | .lit _ | .var _ => []
  | .load r i => [.mem r i]
  | .cd a => a.loads
  | .add a b | .lt a b | .addmod a b | .mulmod a b => a.loads ++ b.loads

/-- Variables an expression reads (`addmod`/`mulmod` also read `r`). -/
def WExpr.vars : WExpr → List String
  | .lit _ | .load _ _ => []
  | .var x => [x]
  | .cd a => a.vars
  | .add a b | .lt a b => a.vars ++ b.vars
  | .addmod a b | .mulmod a b => a.vars ++ b.vars ++ ["r"]

/-- Memory slots a statement reads. -/
def SStmt.loads : SStmt → List Slot
  | .letE _ e | .assign _ e | .guard e => e.loads
  | .mstore a _ _ e => a.loads ++ e.loads

/-- Variables a statement reads. -/
def SStmt.vars : SStmt → List String
  | .letE _ e | .assign _ e | .guard e => e.vars
  | .mstore a _ _ e => a.vars ++ e.vars

/-- Memory slots a line reads. -/
def Straight.memReads (ss : List SStmt) : List Slot := ss.flatMap SStmt.loads

/-- Memory slots a line writes, in order. -/
def Straight.memWrites : List SStmt → List Slot
  | [] => []
  | .mstore _ r i _ :: ss => .mem r i :: Straight.memWrites ss
  | _ :: ss => Straight.memWrites ss

/-- Variables a line assigns. -/
def Straight.assigned : List SStmt → List String
  | [] => []
  | .assign x _ :: ss => x :: Straight.assigned ss
  | _ :: ss => Straight.assigned ss

/-- Variables a line declares, innermost (last) first. -/
def Straight.lets : List SStmt → List String
  | [] => []
  | .letE x _ :: ss => Straight.lets ss ++ [x]
  | _ :: ss => Straight.lets ss

/-! ### Static facts -/

/-- The final bound names are the line's `let`s in front of the initial names. -/
theorem Straight.fin_ns (L : Layout) : ∀ (ss : List SStmt) (S : SState),
    (Straight.fin L S ss).ns = Straight.lets ss ++ S.ns := by
  intro ss; induction ss with
  | nil => intro S; rfl
  | cons s ss ih =>
      intro S; cases s <;> simp [Straight.fin, Straight.lets, ih, SStmt.next]

/-- `let`s of a well-formed line are fresh. -/
theorem Straight.lets_fresh (L : Layout) : ∀ (ss : List SStmt) (S : SState),
    Straight.wf L S ss = true → ∀ x ∈ Straight.lets ss, x ∉ S.ns := by
  intro ss; induction ss with
  | nil => intro S _ x hx; cases hx
  | cons s ss ih =>
      intro S hwf x hx
      simp only [Straight.wf, Bool.and_eq_true] at hwf
      cases s with
      | letE y e =>
          simp only [SStmt.check, Bool.and_eq_true, decide_eq_true_eq] at hwf
          simp only [Straight.lets, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact fun h => ih _ hwf.2 x hx (List.mem_cons_of_mem _ h)
          · exact hwf.1.2
      | assign => exact ih _ hwf.2 x hx
      | mstore => exact ih _ hwf.2 x hx
      | guard => exact ih _ hwf.2 x hx

/-! ### Meaning facts -/

/-- The meaning's final names are the static final names. -/
theorem Straight.sem_names (L : Layout) (cd : List UInt8) : ∀ (ss : List SStmt) (S : SState)
    (V : List (String × U256)) (σ : Store) (V' : List (String × U256)) (σ' : Store),
    V.map Prod.fst = S.ns → Straight.sem cd ss V σ = .next V' σ' →
    V'.map Prod.fst = (Straight.fin L S ss).ns := by
  intro ss; induction ss with
  | nil => intro S V σ V' σ' hn h; cases h; exact hn
  | cons s ss ih =>
      intro S V σ V' σ' hn h
      cases s with
      | letE x e => exact ih _ _ _ _ _ (by simp [SStmt.next, hn]) h
      | assign x e => exact ih _ _ _ _ _ (by simp [SStmt.next, vset_names, hn]) h
      | mstore a r i e => exact ih _ _ _ _ _ hn h
      | guard c =>
          simp only [Straight.sem] at h
          split at h
          · cases h
          · exact ih _ _ _ _ _ hn h

/-- A variable the line neither declares nor assigns keeps its value. -/
theorem Straight.sem_look (cd : List UInt8) (x : String) : ∀ (ss : List SStmt)
    (V : List (String × U256)) (σ : Store) (V' : List (String × U256)) (σ' : Store),
    x ∉ Straight.lets ss → x ∉ Straight.assigned ss → Straight.sem cd ss V σ = .next V' σ' →
    look V' x = look V x := by
  intro ss; induction ss with
  | nil => intro V σ V' σ' _ _ h; cases h; rfl
  | cons s ss ih =>
      intro V σ V' σ' hl ha h
      cases s with
      | letE y e =>
          simp only [Straight.lets, List.mem_append, List.mem_singleton, not_or] at hl
          rw [ih _ _ _ _ hl.1 ha h, look_cons, if_neg (Ne.symm hl.2)]
      | assign y e =>
          simp only [Straight.assigned, List.mem_cons, not_or] at ha
          rw [ih _ _ _ _ hl ha.2 h, look_vset_ne _ _ _ _ (Ne.symm ha.1)]
      | mstore a r i e => exact ih _ _ _ _ hl ha h
      | guard c =>
          simp only [Straight.sem] at h
          split at h
          · cases h
          · exact ih _ _ _ _ hl ha h

/-- The meaning changes no slot but the ones the line writes to memory. -/
theorem Straight.sem_store (cd : List UInt8) : ∀ (ss : List SStmt)
    (V : List (String × U256)) (σ : Store) (V' : List (String × U256)) (σ' : Store),
    Straight.sem cd ss V σ = .next V' σ' → ∀ y, y ∉ Straight.memWrites ss → σ' y = σ y := by
  intro ss; induction ss with
  | nil => intro V σ V' σ' h y _; cases h; rfl
  | cons s ss ih =>
      intro V σ V' σ' h y hy
      cases s with
      | letE => exact ih _ _ _ _ h y hy
      | assign => exact ih _ _ _ _ h y hy
      | mstore a r i e =>
          simp only [Straight.memWrites, List.mem_cons, not_or] at hy
          rw [ih _ _ _ _ h y hy.2]
          simp [Store.set, hy.1]
      | guard c =>
          simp only [Straight.sem] at h
          split at h
          · cases h
          · exact ih _ _ _ _ h y hy

/-! ### The computed specification -/

/-- The store with the variables `xs` read from `W` (unbound names keep `σ`'s value). -/
def Store.withVars (σ : Store) (W : List (String × U256)) (xs : List String) : Store
  | .var x => if x ∈ xs then (look W x).getD (σ (.var x)) else σ (.var x)
  | s => σ s

/-- The line's static start state: the long-lived names, the values `K0`, the slots it reads. -/
def Straight.start (K0 : List (String × U256)) (ss : List SStmt) : SState :=
  ⟨Γ, K0, Straight.memReads ss⟩

/-- **The computed specification of a line.**

    | slots read | slots written | scratch |
    | --- | --- | --- |
    | memory slots loaded; long-lived variables read | memory slots stored; long-lived variables assigned | none |

    Meaning: run `Straight.sem` from `envOf σ`; on `next V' σ'`, the new store is `σ'` with the
    long-lived variables taken from `V'` after the block's `let`s are dropped. Needs: `wf` from
    the start state, every written slot still meaningful at the end, `K0` only about `Γ`. -/
def Straight.spec (K0 : List (String × U256)) (ss : List SStmt) : BlockSpec where
  sig :=
    { reads := Straight.memReads ss ++ (Γ.filter (fun x => decide (x ∈ ss.flatMap SStmt.vars))).map .var
      writes := Straight.memWrites ss ++ (Γ.filter (fun x => decide (x ∈ Straight.assigned ss))).map .var
      scratch := fun _ => []
      needs := fun L => Straight.wf L (Straight.start K0 ss) ss
        && (Straight.memWrites ss).all (fun y => decide (y ∈ (Straight.fin L (Straight.start K0 ss) ss).D))
        && K0.all (fun p => decide (p.1 ∈ Γ))
      pre := K0.map fun p => (.var p.1, p.2) }
  sem := fun env σ =>
    match Straight.sem env.calldata ss (envOf σ) σ with
    | .next V' σ' => .next (σ'.withVars (V'.drop (V'.length - Γ.length))
        (Γ.filter (fun x => decide (x ∈ Straight.assigned ss))))
    | .reject => .reject
  frame := by
    intro env σ σ' h y hy
    split at h
    · rename_i V' σ1 hs
      cases h
      simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq, not_or,
        not_exists, not_and] at hy
      have hm := Straight.sem_store _ _ _ _ _ _ hs _ hy.1
      cases y with
      | mem r i => exact hm
      | var x =>
          simp only [Store.withVars]
          by_cases hx : x ∈ Γ.filter (fun x => decide (x ∈ Straight.assigned ss))
          · rw [List.mem_filter, decide_eq_true_eq] at hx
            exact absurd rfl (hy.2 x hx)
          · simp only [hx, ite_false]; exact hm
    · cases h

/-! ### Bridge lemmas -/

/-- A known value is an entry of the list. -/
theorem look_mem {K : List (String × U256)} {x : String} {v : U256} (h : look K x = some v) :
    (x, v) ∈ K := by
  induction K with
  | nil => simp [look] at h
  | cons p K ih =>
      obtain ⟨y, w⟩ := p
      rw [look_cons] at h
      by_cases hy : y = x
      · subst hy; simp only [ite_true, Option.some.injEq] at h; subst h; simp
      · simp only [hy, ite_false] at h; exact List.mem_cons_of_mem _ (ih h)

/-- Lookup in `envOf σ` of a long-lived variable. -/
theorem look_envOf (σ : Store) {x : String} (hx : x ∈ Γ) : look (envOf σ) x = some (σ (.var x)) := by
  simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> rfl

/-- Lookup past a prefix that does not bind `x`. -/
theorem look_append_of_not_mem {A B : List (String × U256)} {x : String}
    (h : x ∉ A.map Prod.fst) : look (A ++ B) x = look B x := by
  induction A with
  | nil => rfl
  | cons p A ih =>
      obtain ⟨y, w⟩ := p
      simp only [List.map_cons, List.mem_cons, not_or] at h
      rw [List.cons_append, look_cons, if_neg (Ne.symm h.1), ih h.2]

/-- Memory writes are memory slots. -/
theorem Straight.var_not_memWrites (x : String) : ∀ ss, Slot.var x ∉ Straight.memWrites ss := by
  intro ss; induction ss with
  | nil => simp [Straight.memWrites]
  | cons s ss ih => cases s <;> simp [Straight.memWrites, ih]

/-- The footprint is the bytes of the memory writes. -/
theorem Straight.fp_eq (L : Layout) : ∀ ss,
    Straight.fp L ss = (Straight.memWrites ss).filterMap (Slot.bytes L) := by
  intro ss; induction ss with
  | nil => rfl
  | cons s ss ih => cases s <;> simp [Straight.fp, Straight.memWrites, ih, Slot.bytes]

/-- The environment after the block is `envOf` of the new store: an environment with the names
    `Γ` whose unassigned variables already hold the store's values. -/
theorem envOf_withVars (σ' : Store) (W : List (String × U256)) (xs : List String)
    (hn : W.map Prod.fst = Γ) (hu : ∀ x ∈ Γ, x ∉ xs → look W x = some (σ' (.var x))) :
    envOf (σ'.withVars W xs) = W := by
  match W, hn with
  | [(x, a), (y, b)], hn =>
      simp only [Γ, List.map_cons, List.map_nil, List.cons.injEq] at hn
      obtain ⟨rfl, rfl, -⟩ := hn
      have ha : look [("r", a), ("proof_cptr", b)] "r" = some a := rfl
      have hb : look [("r", a), ("proof_cptr", b)] "proof_cptr" = some b := rfl
      simp only [envOf, Γ, List.map_cons, List.map_nil, Store.withVars, ha, hb]
      congr 2
      · by_cases h : "r" ∈ xs
        · simp [h]
        · have := hu "r" (by decide) h; rw [ha] at this; simp [h, Option.some.inj this]
      · by_cases h : "proof_cptr" ∈ xs
        · simp [h]
        · have := hu "proof_cptr" (by decide) h; rw [hb] at this; simp [h, Option.some.inj this]

/-! ### The theorem -/

/-- **Every well-formed straight line is a block.** Reading guide:
    * Statement: for every layout, start values `K0` and line `ss`, the code `{ ss }` meets the
      computed specification `Straight.spec K0 ss` (`Holds`): whenever the specification's
      `needs` hold — decided on the IR value — the block lemma holds.
    * Hypotheses: none beyond `Holds`'s. All restrictions are in `needs`.
    * Does not say: anything about a line whose `needs` fail.
    * Used in: `Proto.Kernel.Instances` (the arithmetic and check blocks as IR values). -/
theorem Straight.holds (L : Layout) (K0 : List (String × U256)) (ss : List SStmt) :
    Holds L [.block (Straight.emit L ss)] (Straight.spec K0 ss) := by
  -- Strategy: (1) unpack `needs`, `Rep`; (2) the start invariant of the kernel (known values
  -- from `pre`, memory from `Rep` on the slots read); (3) enter the block and apply
  -- `Straight.triple`; (4) reject: as is; (5) next: the environment after `restore` is the
  -- `Γ` part of the kernel's final environment, which is `envOf` of the new store
  -- (`envOf_withVars`, using freshness and `sem_look`); written slots read back; footprint.
  -- Step 1.
  intro hneeds O funs D σ V st hreads hpre hR
  simp only [Straight.spec, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hneeds
  obtain ⟨⟨hwf, hwD⟩, hKΓ⟩ := hneeds
  obtain ⟨hmem, rfl, hlive⟩ := hR
  -- Step 2.
  have hK : KOk K0 (envOf σ) := by
    intro x v hx
    have hm := look_mem hx
    have h1 := hpre (.var x, v) (List.mem_map.mpr ⟨(x, v), hm, rfl⟩)
    simp only at h1
    rw [← h1]; exact look_envOf σ (hKΓ _ hm)
  have hI : KInv L st (Straight.start K0 ss).D σ [] st :=
    ⟨fun r i h => hmem r i (hreads _ (List.mem_append_left _ h)), fun _ _ => rfl, hlive, rfl⟩
  -- Step 3.
  have T := Straight.triple L O (hoist (YD O) (Straight.emit L ss) :: funs) st ss
    (Straight.start K0 ss) [] (envOf σ) σ st hwf (by simp [envOf, Straight.start, Γ]) hK hI
  refine Triple.block_cons (T.conseq ?_)
  intro Vy st' o hq
  simp only [KPost] at hq
  cases hs : Straight.sem st.env.calldata ss (envOf σ) σ with
  | reject =>
      -- Step 4.
      rw [hs] at hq
      obtain ⟨rfl, hrej⟩ := hq
      show BlockPost L (Straight.spec K0 ss) σ st _ st' .halt
      simp only [BlockPost, Straight.spec, hs]
      exact ⟨trivial, hrej⟩
  | next V' σ' =>
      -- Step 5.
      rw [hs] at hq
      obtain ⟨rfl, rfl, hI'⟩ := hq
      refine Triple.nil ?_
      simp only [BlockPost, Straight.spec, hs]
      refine ⟨trivial, hI'.2.2.1, hI'.2.2.2, ?_, ?_, ?_⟩
      · -- The environment: names, then values.
        have hnames := Straight.sem_names L _ ss (Straight.start K0 ss) _ σ _ _ (by simp [envOf, Straight.start, Γ]) hs
        rw [Straight.fin_ns] at hnames
        have hlen : Vy.length = (Straight.lets ss).length + 2 := by
          rw [← List.length_map (f := Prod.fst), hnames]; simp [Straight.start, Γ]
        have hfresh := Straight.lets_fresh L ss _ hwf
        have hrestore : restore (envOf σ) Vy = Vy.drop (Vy.length - Γ.length) := by
          simp [restore, envOf, Γ]
        rw [hrestore]
        have hk : Vy.length - Γ.length = (Straight.lets ss).length := by simp [Γ, hlen]
        have htake : (Vy.take (Straight.lets ss).length).map Prod.fst = Straight.lets ss := by
          rw [List.map_take, hnames]; simp
        have hdrop : (Vy.drop (Straight.lets ss).length).map Prod.fst = Γ := by
          rw [List.map_drop, hnames]; simp [Straight.start]
        rw [hk]
        refine (envOf_withVars σ' _ _ hdrop ?_).symm
        intro x hx hxa
        have hxl : x ∉ Straight.lets ss := fun h => hfresh x h hx
        have hxa' : x ∉ Straight.assigned ss := by
          intro h; exact hxa (List.mem_filter.mpr ⟨hx, by simpa using h⟩)
        rw [← look_append_of_not_mem (A := Vy.take (Straight.lets ss).length) (by rw [htake]; exact hxl),
          List.take_append_drop, Straight.sem_look _ x ss _ σ _ _ hxl hxa' hs, look_envOf σ hx,
          Straight.sem_store _ ss _ σ _ _ hs _ (Straight.var_not_memWrites x ss)]
      · -- Written slots read back.
        intro r i hw
        rcases List.mem_append.mp hw with h | h
        · exact hI'.1 r i (hwD _ h)
        · simp at h
      · -- Memory outside the footprint is unchanged.
        intro a ha
        refine hI'.2.1 a (fun ⟨iv, hiv, h⟩ => ha ⟨iv, ?_, h⟩)
        simp only [List.nil_append, Straight.fp_eq] at hiv
        simp only [Sig.footprint, List.filterMap_append, List.append_nil, List.mem_append]
        exact Or.inl hiv

end Proto
