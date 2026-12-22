import Midfall.Proofs.Lowering.Sound

/-!
# Midfall.Proofs.Lowering.Block: helper definitions and checked code in one Yul block

## Purpose
The generated main block is one Yul block that holds the definitions of the helper table and the
erasure of the checked code. The definitions are not all at the start: the quotient helpers are
printed in the middle (`templates/partials/verifier/QuotientAndLinearization.yul:47-49`). The
soundness theorem (`holds_of_check`) speaks of the erasure alone, run where the helpers are
already in scope (`FunsOk`). This file joins the two for any block whose top-level definitions
are the table's and whose other statements are the erasure (`Midfall.Ir.IsBlockOf`). Layer: the
lowering proofs (SPEC §3, §5.6).

## Main definitions
* `scopeOf F`: the function scope the table's definitions hoist to.

## Main statements
* `hoist_of_isBlockOf`: a main block hoists exactly the table's scope.
* `FunsOk.of_scope`: in that scope, every helper resolves to its printed declaration.
* `step_stmts_filter`: top-level definitions do nothing when run as statements.
* `step_block`: a main block's statements run exactly as the code's erasure does, with the
  table's scope innermost.
* `isBlockOf_append`, `isBlockOf_concat`: definitions then code is a main block, and main blocks
  concatenate.
* `holds_block`: soundness for the whole block, in any world and any function environment.
* `holds_block_any`: the same in the ordinary world with any gas report, the oracle eliminated;
  `BlockTT`, its post-condition as a definition.
* `block_rejects_iff`, `block_returns_iff`, `block_next`: from a block's triple, the meaning
  rejects iff a run reverts with empty data, returns `w` iff a run returns `w`'s 32 bytes, and
  ends normally only if every run does; in each case every run agrees.
* `sitesL_append`, `loopSites_id`, `sitesL_rangeMap`, `sitesL_rangeFlat`: the site pass of the
  lists builders produce.

## Proof strategy
Yul hoists every definition of a block before it runs the block (`BigStep.lean`, rule `block`,
and `hoist`), and a definition met as a statement changes nothing (rule `funDef`). Both facts are
inductions over the statement list. `holds_block` is then `TT.block` over `holds_of_check`.
The three readings read every run's `Post` (`TT`'s first half) and take the run `TT` provides
(its second half); the returned word is identified from its bytes (`Bytes.wordBytes_inj`).

## Assumptions
None. What it does not say: nothing about definitions nested inside inner blocks (the generator
prints none there; they would be part of the erasure). Nothing about duplicate names in the table:
the first definition wins in the table's lookup and in Yul's search of the hoisted scope alike.

## References
SPEC §12.1 ("Helpers"); PLAN §3 decision 40. Vendored semantics:
`vendor/yul-semantics/YulSemantics/BigStep.lean` (`hoist`, rules `block` and `funDef`).
Used by `Midfall.Proofs.Lowering.Window` (`memorySafe_of`), and by the lowering theorem for the
generator.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul

section
variable {c : ExternalCalls} {g : ExternalGas}

/-- The function scope a helper table's definitions hoist to: each name with its declaration. -/
def scopeOf (F : Fns) : FScope (DG c g) := F.map fun p => (p.1, FnSig.decl p.2)

/-- The table's printed definitions hoist to the table's scope. Used by `hoist_of_isBlockOf`. -/
theorem hoist_emitFns (F : Fns) : hoist (DG c g) (emitFns F) = scopeOf F := by
  induction F with
  | nil => rfl
  | cons p F ih =>
      show hoist (DG c g) (Stmt.funDef p.1 p.2.params p.2.rets p.2.body :: emitFns F) = _
      simp only [hoist, List.filterMap_cons] at ih ⊢
      rw [ih]; rfl

/-- Hoisting sees only the definitions of a statement list. Used by `hoist_of_isBlockOf`. -/
theorem hoist_filter (b : List (Stmt EVM.Op)) :
    hoist (DG c g) b = hoist (DG c g) (b.filter fun s => !notFunDef s) := by
  induction b with
  | nil => rfl
  | cons s b ih =>
      cases s <;> simp_all [hoist, notFunDef]

/-- **What a main block hoists**: the table's scope. Used by `step_block`. -/
theorem hoist_of_isBlockOf {F : Fns} {OT : OTable} {p : List ACode} {b : List (Stmt EVM.Op)}
    (h : IsBlockOf F OT p b) : hoist (DG c g) b = scopeOf F := by
  rw [hoist_filter, h.defs, hoist_emitFns]

/-- The table's lookup and Yul's search of the hoisted scope find the same entry (the first one
    of that name). Used by `FunsOk.of_scope`. -/
theorem find_scopeOf (F : Fns) (f : String) (sig : FnSig) (h : F.lookup f = some sig) :
    (scopeOf (c := c) (g := g) F).find? (fun p => p.1 = f) = some (f, FnSig.decl sig) := by
  -- Induction on the table; at the head, either the name matches or the search moves on.
  induction F with
  | nil => cases h
  | cons p F ih =>
      obtain ⟨k, s⟩ := p
      by_cases hk : f = k
      · subst hk
        simp only [List.lookup, beq_self_eq_true] at h
        cases h
        simp [scopeOf]
      · have hb : (f == k) = false := by simpa using hk
        simp only [List.lookup, hb] at h
        have := ih h
        simp only [scopeOf, List.map_cons, List.find?_cons] at this ⊢
        have hk' : ¬ k = f := fun e => hk e.symm
        simp [hk', this]

/-- **The hoisted scope holds the helpers**: with the table's scope innermost, over any outer
    function environment `funs`, every helper resolves to its printed declaration, and its
    definition site sees the same functions. Used by `holds_block` and by
    `Midfall.Proofs.Lowering.windowUntouched_of_check`. -/
theorem FunsOk.of_scope (F : Fns) (funs : FunEnv (DG c g)) : FunsOk F (scopeOf F :: funs) := by
  intro f sig hf
  refine ⟨scopeOf F :: funs, ?_, fun _ => rfl⟩
  simp only [lookupFun, find_scopeOf (c := c) (g := g) F f sig hf]

/-- **Top-level definitions do nothing as statements**: a statement list runs exactly as the
    list without its definitions does. Used by `step_block`. -/
theorem step_stmts_filter (b : List (Stmt EVM.Op)) (funs : FunEnv (DG c g)) (V : Vars)
    (st : EvmState) (V' : Vars) (st' : EvmState) (o : Outcome) :
    Step (DG c g) funs V st (.stmts b) (.sres V' st' o) ↔
      Step (DG c g) funs V st (.stmts (b.filter notFunDef)) (.sres V' st' o) := by
  -- Induction on the list, generalising the variables and the state; a kept statement takes the
  -- same first step on both sides, a definition steps to the same state normally (rule `funDef`).
  induction b generalizing V st with
  | nil => exact Iff.rfl
  | cons s b ih =>
      by_cases hs : notFunDef s = true
      · -- kept: the same first step, then the tails by induction
        rw [List.filter_cons_of_pos hs]
        constructor
        · intro h
          cases h with
          | seqCons h1 h2 => exact Step.seqCons h1 ((ih _ _).mp h2)
          | seqStop h1 hne => exact Step.seqStop h1 hne
        · intro h
          cases h with
          | seqCons h1 h2 => exact Step.seqCons h1 ((ih _ _).mpr h2)
          | seqStop h1 hne => exact Step.seqStop h1 hne
      · -- a definition: it steps to the same state, normally
        rw [List.filter_cons_of_neg hs]
        cases s <;> simp [notFunDef] at hs
        constructor
        · intro h
          cases h with
          | seqCons h1 h2 => cases h1; exact (ih _ _).mp h2
          | seqStop h1 hne => cases h1; exact absurd rfl hne
        · intro h
          exact Step.seqCons Step.funDef ((ih _ _).mpr h)

/-- **A main block's statements run as the code does, helpers in scope.** Reading guide:
    * Statement: in the scope a main block `b` hoists, over any outer environment `funs`, its
      statement list has exactly the runs of `emitL OT p` in the scope `scopeOf F`.
    * Hypotheses: `h`, that `b` is a main block for `F` and `p`.
    * It does not say: anything about the block as a statement (`.block b` adds the hoisting and
      the restoring of the variables; `holds_block` handles both).
    * Why: `hoist_of_isBlockOf` and `step_stmts_filter`.
    * Used by `holds_block` and by the memory-window theorems
      (`Midfall.Proofs.Lowering.windowUntouched_of_check`). -/
theorem step_block {F : Fns} {OT : OTable} {p : List ACode} {b : List (Stmt EVM.Op)}
    (h : IsBlockOf F OT p b) (funs : FunEnv (DG c g)) (V : Vars) (st : EvmState) (Vb : Vars)
    (st' : EvmState) (o : Outcome) :
    Step (DG c g) (hoist (DG c g) b :: funs) V st (.stmts b) (.sres Vb st' o) ↔
      Step (DG c g) (scopeOf F :: funs) V st (.stmts (emitL OT p)) (.sres Vb st' o) := by
  rw [hoist_of_isBlockOf h, step_stmts_filter, h.code]

end

/-- **Definitions first, then the code: the simplest main block.** Used as a test of the
    definition, and by a generator that prints every helper at the start. -/
theorem isBlockOf_append (F : Fns) (OT : OTable) (p : List ACode) :
    IsBlockOf F OT p (emitFns F ++ emitL OT p) := by
  -- The definitions are all definitions, the erasure none (`emitL_noFun`); filter each half.
  have h1 : ∀ s ∈ emitFns F, notFunDef s = false := by
    intro s hs
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hs
    rfl
  have h2 : ∀ s ∈ emitL OT p, notFunDef s = true := emitL_noFun OT p
  constructor
  · rw [List.filter_append, List.filter_eq_self.mpr (fun s hs => by simp [h1 s hs]),
      List.filter_eq_nil_iff.mpr (fun s hs => by simp [h2 s hs]), List.append_nil]
  · rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun s hs => by simp [h1 s hs]),
      List.filter_eq_self.mpr (fun s hs => h2 s hs), List.nil_append]

/-- Erasure of a concatenation is the concatenation of the erasures. Used by
    `isBlockOf_concat`. -/
theorem emitL_append (OT : OTable) (p q : List ACode) :
    emitL OT (p ++ q) = emitL OT p ++ emitL OT q := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.cons_append, emitL, ih, List.append_assoc]

/-- **Main blocks concatenate**: two main blocks, one after the other, are a main block for the
    concatenated table and code. This is how the generator places the quotient helpers after the
    first part of the code. -/
theorem isBlockOf_concat {F₁ F₂ : Fns} {OT : OTable} {p₁ p₂ : List ACode}
    {b₁ b₂ : List (Stmt EVM.Op)} (h₁ : IsBlockOf F₁ OT p₁ b₁) (h₂ : IsBlockOf F₂ OT p₂ b₂) :
    IsBlockOf (F₁ ++ F₂) OT (p₁ ++ p₂) (b₁ ++ b₂) :=
  ⟨by rw [List.filter_append, h₁.defs, h₂.defs]; simp [emitFns],
   by rw [List.filter_append, h₁.code, h₂.code, emitL_append]⟩

/-- **Soundness for a main block.** Reading guide:
    * Statement: let the check accept `p` from `S` outside any function, with call sites
      `0 … n-1`, and let `b` be a main block for the table `C.F` and the code `p`. From a state
      the invariant describes, the Yul block `b` ends, in every run, as the meaning of `p` says
      at some admissible oracle (`PostW`, on the block's inner variables `Vb`; the caller sees
      `restore V Vb`), with memory outside the layout's footprint as it was; and such a run
      exists.
    * Hypotheses: as `holds_of_check`, without `FunsOk`: the block brings its own helpers, in
      whatever function environment `funs` it runs. `hb` is the shape of the block.
    * It does not say: anything about a block that is not of that shape.
    * Used by: the lowering theorem for the generator (the main block of the shell). -/
theorem holds_block (W : World) (C : Ctx) (hO : OpaqueOk W C.L C.OT) (p : List ACode)
    (b : List (Stmt EVM.Op)) (hb : IsBlockOf C.F C.OT p b)
    (S : SState) (R : CRes) (h : checkL C none S 0 p = .ok R) (n : Nat) (hs : sitesL p 0 = some n)
    (env : ExecEnv) (funs : FunEnv (DG W.calls W.gas)) (V : Vars) (σ : Store)
        (st : EvmState)
    (ω : Oracle) (hω : W.Adm ω) (hI : Inv C.L env S σ V st) :
    TT funs V st (.stmt (.block b)) (fun V' st' o =>
      ∃ Vb, V' = restore V Vb ∧
        PostW W C.L env none S.ns.length (fun ω' => semL C env ω' p V σ) R 0 n ω Vb st' o ∧
        MemKeep C.L st.memory st'.memory) := by
  -- Strategy: `TT.block`, then move both halves of the triple across `step_block`.
  have T := holds_of_check W C hO p S R h n hs env (scopeOf C.F :: funs)
    (FunsOk.of_scope C.F funs) V σ st ω hω hI
  refine TT.block ⟨fun Vb st' o hr => ?_, ?_⟩
  · exact ⟨Vb, rfl, T.1 _ _ _ ((step_block hb funs V st Vb st' o).mp hr)⟩
  · obtain ⟨Vb, st', o, hr, hq⟩ := T.2
    exact ⟨Vb, st', o, (step_block hb funs V st Vb st' o).mpr hr, Vb, rfl, hq⟩

/-! ### The ordinary world of the statements, and what a run ends in

`Contract.Accepts` (`Midfall.Spec.Shell`) runs the printed contract in the ordinary world with
any gas report (`World.ordinaryAny P`). The three readings below turn the `Post` of a meaning
into statements about runs: when the meaning rejects, when it returns a word, when it ends
normally. -/

/-- **Soundness for a main block, ordinary world, any gas report**: every run of the printed block
    ends as `Post` of the meaning at the oracle `Oracle.ordinary P` says, memory outside the
    layout's footprint kept, and such a run exists.

    Hypotheses: as `holds_block` at `World.ordinaryAny P` (`hO` the hand-proved blocks, `hb` the
    block is the table's definitions and the erasure of `p`, `h` the check, `hs` the site pass,
    `hI` the invariant at the start).

    What it does not say: anything about the may-fail world (`holds_mayFail`), or about a block
    whose check fails.

    Proof: `holds_block`, whose post-condition names an admissible oracle; in the ordinary world
    that oracle is `Oracle.ordinary P`.

    Used by the composition of the slice (`Midfall.Examples.slP_holds`). -/
theorem holds_block_any (P : Precompiles) (C : Ctx)
    (hO : OpaqueOk (World.ordinaryAny P) C.L C.OT) (p : List ACode) (b : List (Stmt EVM.Op))
    (hb : IsBlockOf C.F C.OT p b) (S : SState) (R : CRes) (h : checkL C none S 0 p = .ok R)
    (n : Nat) (hs : sitesL p 0 = some n) (env : ExecEnv)
    (funs : FunEnv (DG (ordinaryCalls P) ExternalGas.any)) (V : Vars) (σ : Store)
    (st : EvmState) (hI : Inv C.L env S σ V st) :
    TT funs V st (.stmt (.block b)) (fun V' st' o => ∃ Vb, V' = restore V Vb ∧
      Post C.L env none S.ns.length (semL C env (Oracle.ordinary P) p V σ) R Vb st' o ∧
      MemKeep C.L st.memory st'.memory) :=
  (holds_block (World.ordinaryAny P) C hO p b hb S R h n hs env funs V σ st (Oracle.ordinary P)
    rfl hI).conseq fun _ _ _ ⟨Vb, hV, ⟨ω', hω', _, hq⟩, hm⟩ => by
      have hω'' : ω' = Oracle.ordinary P := hω'
      subst hω''; exact ⟨Vb, hV, hq, hm⟩

section Dirs
variable {P : Precompiles} {funs : FunEnv (DG (ordinaryCalls P) ExternalGas.any)} {V : Vars}
  {st : EvmState} {b : List (Stmt EVM.Op)} {L : Layout} {env : ExecEnv} {n0 : Nat} {m : Res}
  {R : CRes}

/-- The triple of a main block `b` in the ordinary world: every run ends as `Post` of the meaning
    `m` says (with the check's result `R`, `n0` names in scope), memory outside the footprint
    kept, and a run exists. What `holds_block_any` gives. -/
abbrev BlockTT (P : Precompiles) (funs : FunEnv (DG (ordinaryCalls P) ExternalGas.any)) (V : Vars)
    (st : EvmState) (b : List (Stmt EVM.Op)) (L : Layout) (env : ExecEnv) (n0 : Nat) (m : Res)
    (R : CRes) : Prop :=
  TT funs V st (.stmt (.block b)) (fun V' st' o => ∃ Vb, V' = restore V Vb ∧
      Post L env none n0 m R Vb st' o ∧ MemKeep L st.memory st'.memory)

/-- **Reject, both directions**: the meaning is `.reject` if and only if some run of the block
    halts reverted with empty data; and when the meaning rejects, every run does.

    Hypothesis: `T`, the block's triple (`holds_block_any`).

    What it does not say: anything about gas or about runs that do not end (a `TT` triple speaks
    of the runs that end, and says one exists).

    Used by the slice (`Midfall.Examples.slP_rejects_iff`). -/
theorem block_rejects_iff (T : BlockTT P funs V st b L env n0 m R) :
    (m = .reject ↔ ∃ V' st', Step (DG (ordinaryCalls P) ExternalGas.any) funs V st
        (.stmt (.block b)) (.sres V' st' .halt) ∧ Rejected st') ∧
    (m = .reject → ∀ V' st' o, Step (DG (ordinaryCalls P) ExternalGas.any) funs V st
      (.stmt (.block b)) (.sres V' st' o) → o = .halt ∧ Rejected st') := by
  -- Strategy: `T.2` gives a run, `T.1` reads every run's `Post`; each meaning other than
  -- `.reject` gives a `Post` that excludes a revert with empty data.
  refine ⟨⟨fun hm => ?_, fun ⟨V', st', hr, hrj⟩ => ?_⟩, fun hm V' st' o hr => ?_⟩
  · obtain ⟨V', st', o, hr, Vb, _, hp, _⟩ := T.2
    rw [hm] at hp; obtain ⟨rfl, hrj⟩ := hp; exact ⟨V', st', hr, hrj⟩
  · obtain ⟨Vb, _, hp, _⟩ := T.1 _ _ _ hr
    revert hp
    cases m with
    | next => rintro ⟨h, _⟩; cases h
    | «leave» => rintro ⟨h, _⟩; cases h
    | reject => intro _; rfl
    | returned => rintro ⟨_, h, _⟩; rw [hrj] at h; cases h
  · obtain ⟨Vb, _, hp, _⟩ := T.1 _ _ _ hr
    rw [hm] at hp; exact hp

/-- **Return, both directions**: the meaning is `.returned w σ'` for some store `σ'` if and only
    if some run of the block halts returning the 32 bytes of `w`; and then every run does.

    Hypothesis: `T`, the block's triple.

    What it does not say: anything about a return of other than 32 bytes (the code type returns
    one word).

    Proof: as `block_rejects_iff`; the returned word is identified from its bytes by
    `wordBytes_inj`.

    Used by the slice (`Midfall.Examples.slP_returns_iff`). -/
theorem block_returns_iff (T : BlockTT P funs V st b L env n0 m R) (w : U256) :
    ((∃ σ', m = .returned w σ') ↔ ∃ V' st' o, Step (DG (ordinaryCalls P) ExternalGas.any) funs
      V st (.stmt (.block b)) (.sres V' st' o) ∧ st'.halted = some (.ret, Bytes.wordBytes w)) ∧
    ((∃ σ', m = .returned w σ') → ∀ V' st' o, Step (DG (ordinaryCalls P) ExternalGas.any) funs V
      st (.stmt (.block b)) (.sres V' st' o) → st'.halted = some (.ret, Bytes.wordBytes w)) := by
  -- Strategy: `T.2` gives a run, `T.1` reads every run's `Post`; `wordBytes_inj` identifies the
  -- returned word from the returned bytes.
  refine ⟨⟨fun ⟨σ', hm⟩ => ?_, fun ⟨V', st', o, hr, hd⟩ => ?_⟩, fun ⟨σ', hm⟩ V' st' o hr => ?_⟩
  · obtain ⟨V', st', o, hr, Vb, _, hp, _⟩ := T.2
    rw [hm] at hp; exact ⟨V', st', o, hr, hp.2.1⟩
  · obtain ⟨Vb, _, hp, _⟩ := T.1 _ _ _ hr
    revert hp
    cases m with
    | next => rintro ⟨_, _, S', _, _, hI⟩; rw [hI.2.2.2.2.1] at hd; cases hd
    | «leave» => rintro ⟨_, _, S', _, h, _⟩; cases h
    | reject => rintro ⟨_, h⟩; rw [Rejected, hd] at h; cases h
    | returned w' σ' =>
        rintro ⟨_, h, _⟩; rw [hd] at h
        exact ⟨σ', by rw [Bytes.wordBytes_inj (Prod.mk.inj (Option.some.inj h)).2]⟩
  · obtain ⟨Vb, _, hp, _⟩ := T.1 _ _ _ hr
    rw [hm] at hp; exact hp.2.1

/-- **Normal end**: if the meaning ends normally at `(V₁, σ₁)`, every run of the block ends
    normally, with the caller's variables restored from `V₁`, at a static state the check
    computed with the invariant; and a run exists. Used to continue after a block. -/
theorem block_next (T : BlockTT P funs V st b L env n0 m R) {V₁ : Vars} {σ₁ : Store}
    (hm : m = .next V₁ σ₁) :
    (∀ V' st' o, Step (DG (ordinaryCalls P) ExternalGas.any) funs V st (.stmt (.block b))
      (.sres V' st' o) → o = .normal ∧ V' = restore V V₁ ∧ ∃ S', R.nx = some S' ∧
        Inv L env S' σ₁ V₁ st') ∧
    ∃ V' st' o, Step (DG (ordinaryCalls P) ExternalGas.any) funs V st (.stmt (.block b))
      (.sres V' st' o) := by
  refine ⟨fun V' st' o hr => ?_, ?_⟩
  · obtain ⟨Vb, hV, hp, _⟩ := T.1 _ _ _ hr
    rw [hm] at hp
    obtain ⟨h1, h2, S', h3, _, h4⟩ := hp
    subst h2; exact ⟨h1, hV, S', h3, h4⟩
  · obtain ⟨V', st', o, hr, _⟩ := T.2
    exact ⟨V', st', o, hr⟩
end Dirs

/-! ### The site pass of lists built by builders -/

/-- **Sites of a concatenation**: the site pass of `a ++ b` is that of `a`, then of `b` from where
    `a` ended. Used by every composition's site fact. -/
theorem sitesL_append : ∀ (a b : List ACode) (n : Nat),
    sitesL (a ++ b) n = (sitesL a n).bind (sitesL b)
  | [], b, n => by simp [sitesL]
  | x :: a, b, n => by
      simp only [List.cons_append, sitesL]
      cases x.sites n with
      | none => rfl
      | some m => exact sitesL_append a b m

/-- A loop whose iterations make no call keeps the counter. Used by the advice loop's site fact. -/
theorem loopSites_id (fb fp : Nat → Nat → Option Nat) (hb : ∀ i n, fb i n = some n)
    (hp : ∀ i n, fp i n = some n) : ∀ k i n, loopSites fb fp k i n = some n
  | 0, _, _ => rfl
  | k + 1, i, n => by simp only [loopSites, hb, hp]; exact loopSites_id fb fp hb hp k (i + 1) n

/-- An unrolled block (one statement per index) whose statements make no call keeps the counter.
    Used by the `x4` block's site fact. -/
theorem sitesL_rangeMap (g : Nat → ACode) (hg : ∀ k n, (g k).sites n = some n) :
    ∀ m n, sitesL ((List.range m).map g) n = some n
  | 0, _ => rfl
  | m + 1, n => by
      rw [List.range_succ, List.map_append, sitesL_append, sitesL_rangeMap g hg m n]
      simp [sitesL, hg]

/-- An unrolled block of groups (several statements per index) that make no call keeps the
    counter. Used by the `x4` block's site fact (truncated variant). -/
theorem sitesL_rangeFlat (g : Nat → List ACode) (hg : ∀ k n, sitesL (g k) n = some n) :
    ∀ m n, sitesL ((List.range m).flatMap g) n = some n
  | 0, _ => rfl
  | m + 1, n => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, sitesL_append,
        sitesL_rangeFlat g hg m n]
      exact hg m n

end Midfall.Proofs.Lowering
