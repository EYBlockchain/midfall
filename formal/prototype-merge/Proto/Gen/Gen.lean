import Proto.Ir.Examples

/-!
# Proto.Gen.Gen: a toy certified generator, its lowering theorem, and coverage

## Purpose
SPEC §9 in miniature: a generator `gen : Input → Except GenErr Artifacts` that builds a layout
and a three-block program from an input, refuses inputs it cannot handle, and emits code. The
lowering theorem says the emitted code, run on the Yul semantics, ends as the program's meaning
says, in both directions; the coverage theorem says which inputs are accepted.

## Main definitions
* `Input`: number of evaluations, calldata cursor, and the base addresses of three regions.
* `Artifacts`: layout, program, code. `GenErr`: why an input is refused.
* `Input.layout`, `Input.prog`: the layout and program for an input.
* `gen`: checks bounds, builds the layout, runs `Prog.wf`, emits.
* `Result.outcome`, `initStore`: the outcome a meaning dictates, and the start store.
* `Supported`: a sufficient condition for `gen` to succeed.

## Main statements
* `gen_ok`: what a successful `gen` returned.
* `lowering`: for an accepted input, a run of the code ending with outcome `o` exists if and only
  if `o` is the outcome of the program's meaning; and every run ends with that outcome.
* `coverage`: every supported input is accepted.

## Proof strategy
`lowering`: `gen_ok` recovers `Prog.wf = true`; `Prog.holds` gives a `Triple` for the code;
its all-runs half gives "a run ending in `o` ⇒ `o` is the meaning's outcome", its existence half
the converse. `coverage`: unfold `Prog.wf` on the concrete program with symbolic addresses
(`simp`), leaving linear arithmetic for `omega`.

## Assumptions
None. The lowering theorem's start state is any non-halted machine with the environment
`r = rv`, `proof_cptr = cptr` (what earlier code would set up); memory is arbitrary.

## References
SPEC §9 (generator facts, lowering, coverage). Weaker than SPEC §9: `lowering` relates outcomes
only (normal vs halt), not the final memory; the full post-condition is in `Prog.holds`.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM

/-- The generator's input (a stand-in for the verifying key and options). -/
structure Input where
  /-- Number of evaluations in the proof. -/
  n         : Nat
  /-- Calldata offset of the first evaluation. -/
  cptr      : Nat
  /-- Base address of the `evals` region (`n` words). -/
  evalsBase : Nat
  /-- Base address of the `tmp` region (1 word). May overlap `evals`. -/
  tmpBase   : Nat
  /-- Base address of the `out` region (1 word). -/
  outBase   : Nat
  deriving DecidableEq, Repr

/-- What the generator returns. -/
structure Artifacts where
  /-- The memory layout. -/
  layout : Layout
  /-- The program IR. -/
  prog   : Prog
  /-- The emitted Yul. -/
  code   : Block Op

/-- Why the generator refuses an input. -/
inductive GenErr
  /-- A region would reach `2^32`. -/
  | tooBig
  /-- `Prog.wf` failed: some block would read a slot an overlapping region destroyed, or the
      cursor would wrap. -/
  | layoutUnsafe
  deriving DecidableEq, Repr

/-- Every region ends below `2^32`. -/
def Input.boundsOK (I : Input) : Prop :=
  I.evalsBase + 32 * I.n < 2 ^ 32 ∧ I.tmpBase + 32 < 2 ^ 32 ∧ I.outBase + 32 < 2 ^ 32

/-- `boundsOK` is decidable (three comparisons). -/
instance (I : Input) : Decidable I.boundsOK := by unfold Input.boundsOK; infer_instance

/-- The regions of an input. -/
def Input.region (I : Input) (r : RegionName) : Region :=
  if r = "evals" then ⟨I.evalsBase, I.n⟩
  else if r = "tmp" then ⟨I.tmpBase, 1⟩
  else if r = "out" then ⟨I.outBase, 1⟩
  else ⟨0, 0⟩

/-- The layout of an input, given the bounds. -/
def Input.layout (I : Input) (h : I.boundsOK) : Layout where
  region := I.region
  bounded := by
    intro r
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Input.region]
    by_cases e1 : r = "evals" <;> by_cases e2 : r = "tmp" <;> by_cases e3 : r = "out" <;>
      simp [e1, e2, e3] <;> omega

/-- The program: read the evaluations, `tmp := evals[0]·evals[1]`, `out := tmp + evals[n-1]`. -/
def Input.prog (I : Input) : Prog :=
  [ .readEvals "evals" I.n I.cptr,
    .arith ("tmp", 0) (.mul (.slot (.mem "evals" 0)) (.slot (.mem "evals" 1))),
    .arith ("out", 0) (.add (.slot (.mem "tmp" 0)) (.slot (.mem "evals" (I.n - 1)))) ]

/-- Slots meaningful at the start. -/
def initD : List Slot := [.var "r", .var "proof_cptr"]
/-- Known at the start: the cursor is `cptr`. -/
def Input.initK (I : Input) : Known := [(.var "proof_cptr", BitVec.ofNat 256 I.cptr)]

/-- **The toy generator.** Refuses with `tooBig` or `layoutUnsafe`; otherwise emits the code of
    the program for the input's layout. The check `Prog.wf` runs inside the generator, so an
    accepted input carries the proof obligation `Prog.holds` needs. -/
def gen (I : Input) : Except GenErr Artifacts :=
  if h : I.boundsOK then
    if Prog.wf (I.layout h) initD I.initK I.prog then
      .ok { layout := I.layout h, prog := I.prog, code := Prog.emit (I.layout h) I.prog }
    else .error .layoutUnsafe
  else .error .tooBig

/-- What an accepted input produced: the bounds held, `Prog.wf` returned true, and the artifacts
    are the input's layout, program and emitted code. *Used in:* `lowering`, `Proto.Checks`. -/
theorem gen_ok {I : Input} {A : Artifacts} (h : gen I = .ok A) :
    ∃ hb : I.boundsOK, Prog.wf (I.layout hb) initD I.initK I.prog = true ∧
      A = { layout := I.layout hb, prog := I.prog, code := Prog.emit (I.layout hb) I.prog } := by
  unfold gen at h
  split at h
  · rename_i hb
    split at h
    · rename_i hw
      cases h
      exact ⟨hb, hw, rfl⟩
    · cases h
  · cases h

/-- The Yul outcome a meaning dictates: `next` ends normally, `reject` halts. -/
def Result.outcome : Result → Outcome
  | .next _ => .normal
  | .reject => .halt

/-- The start store: `r = rv`, `proof_cptr = cptr`, everything else 0 (not meaningful). -/
def initStore (I : Input) (rv : U256) : Store
  | .var "r" => rv
  | .var "proof_cptr" => BitVec.ofNat 256 I.cptr
  | _ => 0

/-- The environment of the start store is the start environment of `lowering`. -/
theorem envOf_initStore (I : Input) (rv : U256) :
    envOf (initStore I rv) = [("r", rv), ("proof_cptr", BitVec.ofNat 256 I.cptr)] := rfl

/-- **Lowering theorem (toy SPEC §9).** Reading guide:
    * Statement: for an input the generator accepts, any oracles and functions, and any
      non-halted start state whose environment holds `r = rv` and `proof_cptr = cptr`, a run of
      the emitted code ending with outcome `o` exists if and only if `o` is the outcome of the
      program's meaning (normal when every evaluation is below `rv`, halt otherwise).
    * Both directions: "⇒" is from the all-runs half of `Prog.holds` (no run ends otherwise),
      "⇐" from its existence half (the code does terminate with that outcome).
    * Hypotheses: `hgen` (the input is accepted); `hlive` (a halted machine runs nothing).
    * Does not say: what memory holds at the end (that is in `Prog.holds` / `ProgPost`), nor
      anything about gas.
    * Worked instance: `Proto.Checks.exRun_normal`, `exRun_reject`, `exRun_not_normal`. -/
theorem lowering {I : Input} {A : Artifacts} (hgen : gen I = .ok A)
    (O : Oracles) (funs : FunEnv (YD O)) (st : EvmState) (hlive : st.halted = none) (rv : U256)
    (o : Outcome) :
    (∃ V' st', ExecStmts (YD O) funs [("r", rv), ("proof_cptr", BitVec.ofNat 256 I.cptr)] st
        A.code V' st' o)
      ↔ o = (Prog.run st.env (initStore I rv) A.prog).outcome := by
  -- Strategy: (1) recover `wf` from `gen`; (2) `Rep` and `Sat` hold at the start (`D` has no
  -- memory slots); (3) `Prog.holds` gives a `Triple`; (4) "⇒" from its first half, by cases on
  -- the meaning; (5) "⇐" from its second half: the witnessed run's outcome is the meaning's.
  -- Step 1.
  obtain ⟨hb, hwf, rfl⟩ := gen_ok hgen
  -- Step 2.
  have hR : Rep (I.layout hb) initD (initStore I rv)
      [("r", rv), ("proof_cptr", BitVec.ofNat 256 I.cptr)] st :=
    ⟨fun r i h => by simp [initD] at h, (envOf_initStore I rv).symm, hlive⟩
  have hK : Sat I.initK (initStore I rv) := by
    intro p hp
    simp only [Input.initK, List.mem_singleton] at hp
    subst hp; rfl
  -- Step 3.
  have T := Prog.holds (I.layout hb) I.prog initD I.initK hwf O funs _ _ st hK hR
  constructor
  · -- Step 4.
    rintro ⟨V', st', hrun⟩
    have hq := T.1 _ _ _ hrun
    simp only [ProgPost] at hq
    cases hr : Prog.run st.env (initStore I rv) I.prog with
    | next σ' => simp only [hr] at hq; exact hq.1
    | reject => simp only [hr] at hq; exact hq.1
  · -- Step 5.
    intro ho
    obtain ⟨V', st', o', hrun, hq⟩ := T.2
    refine ⟨V', st', ?_⟩
    simp only [ProgPost] at hq
    cases hr : Prog.run st.env (initStore I rv) I.prog with
    | next σ' =>
        simp only [hr] at hq ho
        simp only [Result.outcome] at ho
        rw [ho, ← hq.1]; exact hrun
    | reject =>
        simp only [hr] at hq ho
        simp only [Result.outcome] at ho
        rw [ho, ← hq.1]; exact hrun

/-- **Supported inputs**: at least two evaluations, regions below `2^32`, the cursor does not
    wrap, and `tmp` does not overlap `evals[n-1]` (the one evaluation read after `tmp` is
    written). Sufficient for `gen` to succeed; not claimed necessary (e.g. `n = 1` might work). -/
def Supported (I : Input) : Prop :=
  2 ≤ I.n ∧ I.boundsOK ∧ I.cptr + 32 * I.n < 2 ^ 256 ∧
  (I.tmpBase + 32 ≤ I.evalsBase + 32 * (I.n - 1) ∨ I.evalsBase + 32 * (I.n - 1) + 32 ≤ I.tmpBase)

/-- **Coverage.** Every supported input is accepted by the generator.
    * Hypotheses: `Supported I`. Without the overlap clause, `badInput` (in `Proto.Checks`) is
      refused; without `2 ≤ n`, `evals[1]` is not a valid slot.
    * Does not say: that unsupported inputs are refused.
    * Used in: nowhere yet; it is the shape of SPEC §9's coverage statement. -/
theorem coverage (I : Input) (h : Supported I) : ∃ A, gen I = .ok A := by
  -- Strategy: unfold `Prog.wf` on the concrete three-block program (`simp`); what remains is
  -- linear arithmetic on the bases and `n`, plus one interval disjointness (`omega`).
  obtain ⟨hn, hb, hc, hd⟩ := h
  have hwf : Prog.wf (I.layout hb) initD I.initK I.prog = true := by
    simp [Prog.wf, Input.prog, Blk.spec, readEvalsSpec, arithSpec, Sig.after, Known.after,
      FExpr.reads, Slot.valid, Input.layout, Input.region, initD, Input.initK, Sig.footprint,
      Slot.disjointB, Slot.bytes]
    refine ⟨by omega, ⟨⟨by omega, by omega, by decide⟩, by omega, by omega⟩, ⟨by omega, by decide⟩,
      by omega, ?_⟩
    simp only [ivDisjoint, Layout.addr, Input.region, Bool.or_eq_true, decide_eq_true_eq]
    simp
    omega
  refine ⟨{ layout := I.layout hb, prog := I.prog, code := Prog.emit (I.layout hb) I.prog }, ?_⟩
  unfold gen
  rw [dif_pos hb, if_pos hwf]

end Proto
