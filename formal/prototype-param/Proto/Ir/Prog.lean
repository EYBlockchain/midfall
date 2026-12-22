import Proto.Blocks.ReadEvals

/-!
# Proto.Ir.Prog: programs as lists of blocks, and the sequencing theorem

## Purpose
SPEC §5.5 (sequencing is generic) and §6 (the program): a program is a list of blocks; its code
is the concatenation of the blocks' code; its meaning runs the blocks' meanings in order. One
computable check, `Prog.wf`, decides whether every block reads only meaningful slots and gets
the cursor values it requires. Layer: program IR.

## Main definitions
* `Blk`: the three block families; `Blk.emit`, `Blk.spec`.
* `Prog`, `Prog.emit`, `Prog.run` (the meaning).
* `Known`, `Sat`, `Known.after`: slot values known statically (the cursors), and their update.
* `Prog.wf`: the computable well-formedness check. `Prog.outD`: the meaningful slots at the end.
* `ProgPost`: the program's post-condition, decided by `Prog.run`.

## Main statements
* `Blk.holds`: every block meets its contract (dispatch to the three block lemmas).
* `Prog.holds`: a well-formed program's code meets the program's meaning.

## Proof strategy
`Prog.holds` is by induction on the program, generalising the meaningful slots `D`, the known
values `K`, the store and the machine state. One step: `Triple.append` splits the code into the
first block and the rest; the first block's `Holds` gives its post-condition; if the meaning
rejects, the run halted and so did the program; otherwise the generic frame lemma `rep_after`
re-establishes `Rep` on `after D`, `frame` and `post_ok` re-establish the known values, and the
induction hypothesis finishes.

## Assumptions
None.

## References
SPEC §5.5, §6, §10. Differences: `Known` (static cursor values) is not in SPEC §5.5; it is what
lets `readEvals` require `proof_cptr = cptr` while `Prog.wf` stays a Boolean function.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM

/-- A block of the program IR. -/
inductive Blk
  /-- `dst := e` (block family 1). -/
  | arith (dst : RegionName × Nat) (e : FExpr)
  /-- Read the calldata word at `off`, require it below `r`, store it at `dst` (family 2). -/
  | check (off : Nat) (dst : RegionName × Nat)
  /-- Read `n` evaluations from calldata at cursor `cptr` into region `reg` (family 3). -/
  | readEvals (reg : RegionName) (n cptr : Nat)
  deriving DecidableEq, Repr

/-- The code of a block: its family's emitter. -/
def Blk.emit (L : Layout) : Blk → Block Op
  | .arith dst e => arithCode L dst e
  | .check off dst => checkCode L off dst
  | .readEvals reg n _ => readEvalsCode L reg n

/-- The specification of a block: its family's specification. -/
def Blk.spec : Blk → BlockSpec
  | .arith dst e => arithSpec dst e
  | .check off dst => checkSpec off dst
  | .readEvals reg n cptr => readEvalsSpec reg n cptr

/-- **Every block meets its contract**, for every layout. A dispatch: one case per family.
    *Used in:* `Prog.holds`. -/
theorem Blk.holds (L : Layout) : ∀ b : Blk, Holds L (b.emit L) b.spec
  | .arith dst e => arith_holds L dst e
  | .check off dst => check_holds L off dst
  | .readEvals reg n cptr => readEvals_holds L reg n cptr

/-- A program: blocks run in order. -/
abbrev Prog := List Blk

/-- The code of a program: the blocks' code, concatenated. -/
def Prog.emit (L : Layout) : Prog → Block Op
  | [] => []
  | b :: rest => b.emit L ++ Prog.emit L rest

/-- **The meaning of a program**: the blocks' meanings in order; the first rejection rejects. -/
def Prog.run (env : ExecEnv) : Store → Prog → Result
  | σ, [] => .next σ
  | σ, b :: rest =>
      match b.spec.sem env σ with
      | .next σ' => Prog.run env σ' rest
      | .reject => .reject

/-- Slot values known statically (static cursors). -/
abbrev Known := List (Slot × U256)

/-- The store satisfies the known values. -/
def Sat (K : Known) (σ : Store) : Prop := ∀ p ∈ K, σ p.1 = p.2

/-- Known values after a block: those on slots it does not write, plus its guaranteed `post`. -/
def Known.after (s : Sig) (K : Known) : Known :=
  K.filter (fun p => decide (p.1 ∉ s.writes)) ++ s.post

/-- **Well-formedness**, computable: each block's layout needs hold, its reads are meaningful
    (in `D`), and its required values are known; then the rest is well formed from `after D`.
    This is where overlapping regions are policed: a slot whose bytes a block overwrote without
    writing it drops out of `D`, and a later read of it makes `wf` false. -/
def Prog.wf (L : Layout) : List Slot → Known → Prog → Bool
  | _, _, [] => true
  | D, K, b :: rest =>
      b.spec.sig.needs L
      && b.spec.sig.reads.all (fun x => decide (x ∈ D))
      && b.spec.sig.pre.all (fun p => decide (p ∈ K))
      && Prog.wf L (b.spec.sig.after L D) (Known.after b.spec.sig K) rest

/-- The meaningful slots after the whole program. -/
def Prog.outD (L : Layout) : List Slot → Prog → List Slot
  | D, [] => D
  | D, b :: rest => Prog.outD L (b.spec.sig.after L D) rest

/-- The post-condition of a program, decided by its meaning: on `next σ'` the run ends normally,
    with the same call environment, representing `σ'` on `outD`; on `reject` it halts with revert
    and empty data. -/
def ProgPost (L : Layout) (p : Prog) (D : List Slot) (σ : Store) (st : EvmState)
    (V' : List (String × U256)) (st' : EvmState) (o : Outcome) : Prop :=
  match Prog.run st.env σ p with
  | .next σ' => o = .normal ∧ st'.env = st.env ∧ Rep L (Prog.outD L D p) σ' V' st'
  | .reject => o = .halt ∧ Rejected st'

/-- **Sequencing theorem (SPEC §5.5).** Reading guide:
    * Statement: for a well-formed program, from any machine state representing `σ` on `D`
      with the known values `K` true of `σ`, every run of the program's code ends as the
      program's meaning dictates (`ProgPost`), and such a run exists.
    * Hypotheses: `Prog.wf L D K p` (checked by computation, see `Proto.Ir.Examples`);
      `Sat K σ` (the cursors have their static values); `Rep L D σ V st`.
    * Does not say: anything when `wf` is false (e.g. `badProg`): such programs may compute
      garbage, and the theorem gives no guarantee.
    * Where to check: `ProgPost` is the only place the code and the meaning meet.
    * Used in: `lowering`. -/
theorem Prog.holds (L : Layout) : ∀ (p : Prog) (D : List Slot) (K : Known),
    Prog.wf L D K p = true →
    ∀ (O : Oracles) (funs : FunEnv (YD O)) (σ : Store) (V : VEnv (YD O)) (st : EvmState),
      Sat K σ → Rep L D σ V st →
      Triple O funs V st (Prog.emit L p) (ProgPost L p D σ st) := by
  -- Strategy: induction on `p`, with `D`, `K`, `σ`, `V`, `st` generalised (stated under the `∀`).
  -- (1) nil: the empty code ends normally where it started.
  -- (2) cons: `Triple.append` with the first block's `Holds` lemma;
  --   (2a) its normal ending: the meaning cannot have rejected, so it is `next σ1`; `rep_after`
  --        gives `Rep` on `after D`; `frame`/`post_ok` give `Sat (Known.after …) σ1`; apply the
  --        induction hypothesis and translate its post-condition;
  --   (2b) its abnormal ending: the meaning rejected, so the program's meaning rejects.
  intro p
  induction p with
  | nil =>
      -- Step 1.
      intro D K _ O funs σ V st _ hR
      exact Triple.nil ⟨rfl, rfl, hR⟩
  | cons b rest ih =>
      -- Step 2.
      intro D K hwf O funs σ V st hK hR
      simp only [Prog.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      obtain ⟨⟨⟨hneeds, hreads⟩, hpre⟩, hrest⟩ := hwf
      have hpreσ : ∀ p ∈ b.spec.sig.pre, σ p.1 = p.2 := fun p hp => hK p (hpre p hp)
      refine Triple.append (b.holds L hneeds O funs D σ V st hreads hpreσ hR) ?_ ?_
      · -- Step 2a.
        intro V1 st1 hpost
        cases hs : b.spec.sem st.env σ with
        | reject =>
            simp only [BlockPost, hs] at hpost
            exact absurd hpost.1 (by decide)
        | next σ1 =>
            obtain ⟨_, he, hR1⟩ := rep_after hR hs hpost
            have hK1 : Sat (Known.after b.spec.sig K) σ1 := by
              intro q hq
              rcases List.mem_append.mp hq with h | h
              · rw [List.mem_filter, decide_eq_true_eq] at h
                rw [b.spec.frame _ _ _ hs _ h.2]
                exact hK q h.1
              · exact b.spec.post_ok _ _ _ hpreσ hs q h
            refine (ih _ _ hrest O funs σ1 V1 st1 hK1 hR1).conseq ?_
            intro V' st' o hq
            simp only [ProgPost, Prog.run, hs, Prog.outD]
            simp only [ProgPost, he] at hq
            cases hr : Prog.run st.env σ1 rest with
            | next σ' =>
                simp only [hr] at hq
                exact hq
            | reject =>
                simp only [hr] at hq
                exact hq
      · -- Step 2b.
        intro V1 st1 o ho hpost
        cases hs : b.spec.sem st.env σ with
        | reject =>
            simp only [BlockPost, hs] at hpost
            simp only [ProgPost, Prog.run, hs]
            exact hpost
        | next σ1 =>
            simp only [BlockPost, hs] at hpost
            exact absurd hpost.1 ho

end Proto
