import Midfall.Proofs.Algebra.Meaning.Quotient.Run
import Midfall.Proofs.Algebra.Stages.EarlyRel
import Midfall.Proofs.Algebra.Stages.Quotient
import Midfall.Proofs.Algebra.Stages.Scope
import Midfall.Proofs.Algebra.Stages.TranscriptRel
import Midfall.Proofs.Code
import Midfall.Proofs.Domain
import Midfall.Proofs.Quotient.Program
import Midfall.Proofs.Quotient.Run

/-!
# Midfall.Proofs.Algebra.Stages.QuotientRel: the quotient block, the relations of its word level

## Purpose
What the statements about the code of the quotient block (`Stages/Quotient/`) are made of: where its
inputs and outputs are in the store, which slots it writes, and one form of statement for every
piece of code that evaluates identities. Layer: algebra (SPEC §10).

The block has five kinds of such pieces: the inline gates, the native gates, the permutation and
lookup bodies, the trash arguments, and the interpreter with its program. All do the same to the
accumulators, so all have the same statement, `AddsTerms`, or `AddsBetween` for a part that declares
variables. The block is a sequence of pieces, and its proof is the composition rules of this file.

The accumulators and the identities are those of the quotient's compiler: `Accs`, `Accs.fold`,
`Item`, `onMain` (`Midfall/Proofs/Quotient/`).

## Main definitions
* `QuotIn`: the inputs in the store: the evaluations, the challenges, three Lagrange values.
* `RepQuot`: the outputs. `quotW`: the slots the block may change; `bodyW`: those before its end;
  `pieceW`: those that one piece may change.
* `AccRep`: the accumulators and the table of powers.
* `AddsTerms`: **a piece of generated code adds the identities `ts`.** `AddsBetween`: a part of such
  a piece does, which may declare variables.
* `natOf`: the store that a native body leaves.

## Main statements
* `QuotIn.of`: the relations of the transcript section and of the Lagrange block give `QuotIn`.
* `quotIn_stable`, `quotIn_stable_body`: a piece does not change the inputs. `pieceW_scratch`: the
  slots that no piece changes are kept slots in the sense of the compiler's theorem.
* `evalAt_read`: the word of an evaluation, by the name of its polynomial.
* `mainFold_adds`: **the line `numer[0] := numer[0]·y + v` adds an identity of the main
  accumulator.**
* `AddsTerms.nil`, `AddsTerms.append`: composition of generated pieces; `AddsBetween.append`,
  `AddsBetween.flatMap`, `AddsBetween.block`: from the parts to a piece.
* `quotW_data`, `quotW_vk`: the block writes one word of the region `data`, and none of the key.

## Proof strategy
The composition rules follow from the definitions: a piece ends normally with the same variables, so
the next one starts from the store it leaves; the inputs are in the region `data`, which no piece
writes.

## Assumptions
None.

## Not covered
The pieces themselves and the end of the block: `Stages/Quotient/`. The loop around the bytecode:
`Stages/QuotientGates.lean`. What the planner gives about the block's numbers:
`Stages/QuotientPlan.lean`.

## References
`Midfall/Ir/Blocks/Quotient/*.lean`; docs/STAGES.md §2.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan ThetaSlot)
open Midfall.Gen.Quotient
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

/-! ### Input and output -/

section Rel
variable {G : Type}

/-- **What the quotient block reads.** `a` is the pair of the proof's typed reads and the Lagrange
    values.

    In words: the evaluations at `x` are in reading order from `REVERSED_EVALS_MPTR` on; the user
    phases' challenges, `θ`, `β`, `γ`, the trash challenge, `y` and `x` are in their words; so are
    `l_0(x)`, `l_last(x)`, the sum of the blinding rows' values, and the evaluation of the public
    inputs. Every word is the canonical representative.

    The constants and the program are not here: the meaning of a read from the region `vk` in the
    interpreter is the annotation, which `QCfg` gives; that memory holds the same payload is the
    subject of the coverage proofs. -/
structure QuotIn (p : Plan) (a : Reads (Fr r) G × Lagr (Fr r)) (σ : Store) : Prop where
  /-- The evaluations at `x`. -/
  evals : ∀ i < p.protocol.evals.length,
    σ (.mem "data" (datIx p (p.evalPtr i))) = wd (a.1.evals.getD i 0)
  /-- The challenges of the user phases, in the order of the squeezes. -/
  user : ∀ i < p.layout.userChallenges, σ (.mem "data" i) = wd (a.1.user.getD i 0)
  /-- `THETA_MPTR`. -/
  theta : σ (.mem "data" (slotIx p .theta)) = wd a.1.theta
  /-- `BETA_MPTR`. -/
  beta : σ (.mem "data" (slotIx p .beta)) = wd a.1.beta
  /-- `GAMMA_MPTR`. -/
  gamma : σ (.mem "data" (slotIx p .gamma)) = wd a.1.gamma
  /-- `TRASH_CHALLENGE_MPTR`. -/
  trash : σ (.mem "data" (slotIx p .trash)) = wd a.1.trash
  /-- `Y_MPTR`. -/
  y : σ (.mem "data" (slotIx p .y)) = wd a.1.y
  /-- `X_MPTR`. -/
  x : σ (.mem "data" (slotIx p .x)) = wd a.1.x
  /-- `L_0_MPTR`. -/
  l0 : σ (.mem "data" (slotIx p .l0)) = wd a.2.l0
  /-- `L_LAST_MPTR`. -/
  lLast : σ (.mem "data" (slotIx p .lLast)) = wd a.2.lLast
  /-- `L_BLIND_MPTR`. -/
  lBlind : σ (.mem "data" (slotIx p .lBlind)) = wd a.2.lBlind
  /-- `INSTANCE_EVAL_MPTR`. -/
  instEval : σ (.mem "data" (slotIx p .instanceEval)) = wd a.2.instEval

/-- **The inputs come from the two sections before**: the transcript section's relation and the
    Lagrange block's give `QuotIn`. Used by the composition of the chain (`chain_refines`). -/
theorem QuotIn.of [One G] {g1 : G1Codec G} {env : ExecEnv} {p : Plan} {rd : Reads (Fr r) G}
    {lg : Lagr (Fr r)} {σ : Store} (h : RepReads g1 env p rd σ) (hl : RepLagr p lg σ) :
    QuotIn p (rd, lg) σ :=
  ⟨h.evals, h.user, h.theta, h.beta, h.gamma, h.trash, h.y, h.x, hl.l0, hl.lLast, hl.lBlind,
    hl.instEval⟩

/-- **What the quotient block leaves**: at `QUOTIENT_EVAL_MPTR` the value that the linearized
    commitment must open to; at `SELECTOR_ACC_MPTR` one word for each simple selector, in the order
    of the selectors' columns. -/
structure RepQuot (p : Plan) (b : Quot (Fr r)) (σ : Store) : Prop where
  /-- `QUOTIENT_EVAL_MPTR`. -/
  eval : σ (.mem "data" (slotIx p .quotientEval)) = wd b.eval
  /-- The buckets. -/
  buckets : ∀ s < p.protocol.selectors.length, σ (.mem "sel" s) = wd (b.buckets.getD s 0)

end Rel

/-! ### The slots written

The three regions `numer`, `sel` and `stack` count as written as a whole. No later section reads
them, except the buckets, which `RepQuot` gives. -/

/-- **The slots that one piece may change**: the main accumulator, the buckets, the stack. -/
def pieceW (k : Slot) : Prop :=
  ∃ i, k = .mem "numer" i ∨ k = .mem "sel" i ∨ k = .mem "stack" i

/-- **The slots that everything but the last lines may change**: those of the pieces, and the powers
    of `y`. -/
def bodyW (k : Slot) : Prop := pieceW k ∨ ∃ i, k = .mem "spow" i

/-- **The slots that the quotient block may change**: those of `bodyW`, and
    `QUOTIENT_EVAL_MPTR`. -/
def quotW (p : Plan) (k : Slot) : Prop := bodyW k ∨ k = .mem "data" (slotIx p .quotientEval)

/-- **The block writes one word of the region `data`**, `QUOTIENT_EVAL_MPTR`. Used by
    `chainFrames` (`Stages/Glue/ChainFrames.lean`): the block keeps what the sections before it have
    left. -/
theorem quotW_data {p : Plan} {i : ℕ} (h : i ≠ slotIx p .quotientEval) :
    ¬ quotW p (.mem "data" i) := by
  simpa [quotW, bodyW, pieceW] using h

/-- The block does not write the key. -/
theorem quotW_vk {p : Plan} (i : ℕ) : ¬ quotW p (.mem "vk" i) := by
  simp [quotW, bodyW, pieceW]

/-- No piece writes the region `data`. -/
theorem pieceW_data (i : Nat) : ¬ pieceW (.mem "data" i) := by simp [pieceW]

/-- No piece writes the table of powers. -/
theorem pieceW_spow (i : Nat) : ¬ pieceW (.mem "spow" i) := by simp [pieceW]

/-- **The slots that no piece writes are kept slots** for the compiler's theorem
    (`compile_correct`). -/
theorem pieceW_scratch : Scratch fun k => ¬ pieceW k where
  words := pieceW_data
  spow := pieceW_spow
  numer i h := h ⟨i, .inl rfl⟩
  sel i h := h ⟨i, .inr (.inl rfl)⟩
  stack i h := h ⟨i, .inr (.inr rfl)⟩

/-- **The inputs survive every write outside the region `data`.** -/
theorem quotIn_stable' {G : Type} (p : Plan) (a : Reads (Fr r) G × Lagr (Fr r)) {W : Slot → Prop}
    (hW : ∀ i, ¬ W (.mem "data" i)) : Stable W (QuotIn p a) := by
  intro σ σ' h i
  have e : ∀ k, σ' (.mem "data" k) = σ (.mem "data" k) := fun k => h _ (hW k)
  constructor
  · exact fun k hk => (e _).trans (i.evals k hk)
  · exact fun k hk => (e _).trans (i.user k hk)
  · exact (e _).trans i.theta
  · exact (e _).trans i.beta
  · exact (e _).trans i.gamma
  · exact (e _).trans i.trash
  · exact (e _).trans i.y
  · exact (e _).trans i.x
  · exact (e _).trans i.l0
  · exact (e _).trans i.lLast
  · exact (e _).trans i.lBlind
  · exact (e _).trans i.instEval

/-- **A piece keeps the inputs.** -/
theorem quotIn_stable {G : Type} (p : Plan) (a : Reads (Fr r) G × Lagr (Fr r)) :
    Stable pieceW (QuotIn p a) :=
  quotIn_stable' p a pieceW_data

/-- **Everything but the last lines keeps the inputs.** -/
theorem quotIn_stable_body {G : Type} (p : Plan) (a : Reads (Fr r) G × Lagr (Fr r)) :
    Stable bodyW (QuotIn p a) :=
  quotIn_stable' p a fun i => by simp [bodyW, pieceW]

/-- **The word of an evaluation of the proof**, by the name of its polynomial: `QuotIn` gives the
    words by position, and a name that the plan lists has one. -/
theorem evalAt_read {G : Type} {p : Plan} {rd : Reads (Fr r) G} {lg : Lagr (Fr r)} {σ : Store}
    (hi : QuotIn p (rd, lg) σ) {s : CommitSlot} {rot : Int} (h : (s, rot) ∈ p.protocol.evals) :
    σ (.mem "data" (datIx p (p.evalAt s rot))) = wd (rd.evalNamed p.protocol s rot) :=
  hi.evals _ (List.idxOf_lt_length_of_mem h)

/-! ### The accumulators and the common form -/

/-- **The accumulators in the store**: the main one and the buckets (`HoldsAccs`), and the powers
    `y^i` for `1 ≤ i < npow`. Word 0 of the table of powers is never read or written. -/
structure AccRep (cfg : QCfg) (y : Fr r) (a : Accs r) (σ : Store) : Prop
    extends HoldsAccs cfg σ a where
  /-- The powers of `y`. -/
  pow : ∀ i, 1 ≤ i → i < cfg.npow → σ (.mem "spow" i) = wd (y ^ i)

/-- **The common form of every piece of generated code**: the piece adds the identities `ts`.

    In words: take any variables in which `r` is the modulus and `y` is the challenge `y`, and any
    store in which the inputs are represented (`In`) and the accumulators have the values `a`. Then
    the piece ends normally with the same variables; the accumulators have the values after the
    identities `ts` in order (`Accs.foldAll`); and only slots of `pieceW` have changed.

    `In` is `QuotIn p (rd, lg)` in all uses. The rules need only that no piece writes a slot it
    looks at. -/
def AddsTerms (cfg : QCfg) (In : Store → Prop) (y : Fr r) (ts : List (Item r)) (m : Meaning) :
    Prop :=
  ∀ (a : Accs r) V σ, look V "r" = some rW → look V "y" = some (wd y) → In σ →
    AccRep cfg y a σ →
    ∃ σ', m V σ = .next V σ' ∧ AccRep cfg y (a.foldAll y ts) σ' ∧ ∀ k, ¬ pieceW k → σ' k = σ k

/-- **The fold into the main accumulator** (`mainFoldPC`), for any piece: it adds one identity with
    the value `v`.

    `he`: the printed expression `e` has the value `v`, also after the first line has changed the
    accumulator. Used for every family: a gate reads `v` from the scratch word, the permutation, the
    lookups and the trash arguments from a variable. -/
theorem mainFold_adds (C : Ctx) (env : ExecEnv) (ω : Oracle) {cfg : QCfg} (M : MainMap) {e : PExpr}
    {y v : Fr r} {a : Accs r} {V : Vars} {σ : Store} (hr : look V "r" = some rW)
    (hy : look V "y" = some (wd y)) (ha : AccRep cfg y a σ)
    (he : ∀ w, e.toAExpr.eval env V (σ.set (.mem "numer" 0) w) = wd v) :
    ∃ σ', semL C env ω (toACodeL (mainFoldPC M e)) V σ = .next V σ' ∧
      AccRep cfg y (a.foldAll y (onMain [v])) σ' ∧ ∀ k, k ≠ .mem "numer" 0 → σ' k = σ k := by
  have hm : σ (.mem "numer" 0) = wd a.main := ha.main
  refine ⟨(σ.set (.mem "numer" 0) (wd (a.main * y))).set (.mem "numer" 0) (wd (a.main * y + v)),
    ?_, ⟨⟨?_, fun s hs => ?_⟩, fun i h1 h2 => ?_⟩, fun k hk => ?_⟩
  · simp [mainFoldPC, advancePC, toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr,
      AExpr.eval, pmulmod, pm, pv, hr, hy, hm, he, wd_mul]
    congr 1
    rw [show (σ.set (.mem "numer" 0) (wd (a.main * y))) (.mem "numer" 0) = wd (a.main * y) by
      simp [Store.set], wd_add]
  · simp only [Store.set, ite_true]; rfl
  · simpa [Accs.foldAll, onMain, Accs.fold, Store.set] using ha.bucket s hs
  · simpa [Store.set] using ha.pow i h1 h2
  · simp [Store.set, hk]

section Rules
variable {cfg : QCfg} {In : Store → Prop} {y : Fr r}

/-- No code adds no identity. -/
theorem AddsTerms.nil (C : Ctx) (env : ExecEnv) (ω : Oracle) :
    AddsTerms cfg In y [] (semL C env ω []) :=
  fun _ _ σ _ _ _ ha => ⟨σ, by simp [semL], ha, fun _ _ => rfl⟩

/-- **Two pieces in a row add the identities of the first, then those of the second.** -/
theorem AddsTerms.append (hs : Stable pieceW In) {ts us : List (Item r)} {m₁ m₂ : Meaning}
    (h₁ : AddsTerms cfg In y ts m₁) (h₂ : AddsTerms cfg In y us m₂) :
    AddsTerms cfg In y (ts ++ us) (seqM m₁ m₂) := by
  intro a V σ hr hy hi ha
  obtain ⟨σ₁, e₁, a₁, f₁⟩ := h₁ a V σ hr hy hi ha
  obtain ⟨σ₂, e₂, a₂, f₂⟩ := h₂ _ V σ₁ hr hy (hs σ σ₁ f₁ hi) a₁
  refine ⟨σ₂, by simp only [seqM, e₁, e₂], ?_, fun k hk => (f₂ k hk).trans (f₁ k hk)⟩
  simpa only [foldAll_append] using a₂

end Rules

/-! ### The common form inside a piece

The pieces of the block are not all statements with their own scope: the block itself, and the
bodies for the permutation and the lookups, declare variables that later lines read. The next form
is `AddsTerms` with a condition on the variables before and after. -/

/-- **A part of a body adds the identities `ts`**, between two conditions on the variables.

    In words: from variables with `I`, a store with the inputs `In` and accumulators `a`, the part
    ends normally with variables that satisfy `O`, a store with `Out`, and the accumulators after
    `ts`; only slots of `W` have changed. `Out` is what the part leaves for the next one (a table in
    the scratch memory), `fun _ => True` when there is nothing. -/
def AddsBetween (cfg : QCfg) (W : Slot → Prop) (In Out : Store → Prop) (y : Fr r)
    (ts : List (Item r)) (I O : Vars → Prop) (m : Meaning) : Prop :=
  ∀ (a : Accs r) V σ, I V → In σ → AccRep cfg y a σ →
    ∃ V' σ', m V σ = .next V' σ' ∧ O V' ∧ Out σ' ∧ AccRep cfg y (a.foldAll y ts) σ' ∧
      ∀ k, ¬ W k → σ' k = σ k

/-- **The variables inside the block**: new ones in front of `V0`, and still `r` is the modulus and
    `y` the challenge, whose word is `y`. -/
def Inner (V0 : Vars) (y : U256) (V : Vars) : Prop :=
  (∃ A, V = A ++ V0) ∧ look V "r" = some rW ∧ look V "y" = some y

/-- **`V` is `V1` with new variables in front that hide none of the names `xs`.** The lines of an
    expression declare `var0`, `a_3`, …; the lines after them still read the variables of the
    body. -/
def Above (xs : List String) (V1 V : Vars) : Prop :=
  ∃ A : Vars, V = A ++ V1 ∧ ∀ e ∈ A, e.1 ∉ xs

/-- **The registers before the inline gates**, in front of `V0`: the addresses of the program and
    of the constants, and `y`, whose word is `y` (`qRegsPC`). -/
def regVars (cfg : QCfg) (y : U256) (V0 : Vars) : Vars :=
  [("q_program_mptr", BitVec.ofNat 256 cfg.progAddr),
    ("q_const_mptr", BitVec.ofNat 256 cfg.constAddr), ("y", y)] ++ V0

section Between
variable {cfg : QCfg} {W W₁ W₂ : Slot → Prop} {In In₂ Mid Out : Store → Prop} {y : Fr r}
  {ts us : List (Item r)} {I J O : Vars → Prop} {m m₁ m₂ : Meaning}

/-- **Two parts in a row.** The second may read what the first left (`Mid`) and the inputs, which
    the first does not write. -/
theorem AddsBetween.append (h₁ : AddsBetween cfg W₁ In Mid y ts I J m₁)
    (h₂ : AddsBetween cfg W₂ In₂ Out y us J O m₂) (hs : Stable W₁ In)
    (hi : ∀ σ, In σ → Mid σ → In₂ σ) :
    AddsBetween cfg (fun k => W₁ k ∨ W₂ k) In Out y (ts ++ us) I O (seqM m₁ m₂) := by
  intro a V σ hI hin ha
  obtain ⟨V₁, σ₁, e₁, hJ, hm, a₁, f₁⟩ := h₁ a V σ hI hin ha
  obtain ⟨V₂, σ₂, e₂, hO, ho, a₂, f₂⟩ := h₂ _ V₁ σ₁ hJ (hi σ₁ (hs σ σ₁ f₁ hin) hm) a₁
  refine ⟨V₂, σ₂, by simp only [seqM, e₁, e₂], hO, ho, ?_, fun k hk =>
    (f₂ k fun h => hk (.inr h)).trans (f₁ k fun h => hk (.inl h))⟩
  simpa only [foldAll_append] using a₂

/-- More slots, weaker conditions. -/
theorem AddsBetween.mono {W' : Slot → Prop} {Out' : Store → Prop} {I' O' : Vars → Prop}
    (h : AddsBetween cfg W In Out y ts I O m) (hW : ∀ k, W k → W' k) (hI : ∀ V, I' V → I V)
    (hO : ∀ V, O V → O' V) (ho : ∀ σ, Out σ → Out' σ) :
    AddsBetween cfg W' In Out' y ts I' O' m := by
  intro a V σ hV hin ha
  obtain ⟨V', σ', e, h1, h2, h3, h4⟩ := h a V σ (hI V hV) hin ha
  exact ⟨V', σ', e, hO V' h1, ho σ' h2, h3, fun k hk => h4 k fun h => hk (hW k h)⟩

/-- **A piece that keeps the variables**, from given variables. -/
theorem AddsTerms.at (h : AddsTerms cfg In y ts m) {V1 : Vars} (hr : look V1 "r" = some rW)
    (hy : look V1 "y" = some (wd y)) :
    AddsBetween cfg pieceW In (fun _ => True) y ts (· = V1) (· = V1) m := by
  intro a V σ hV hin ha
  subst hV
  obtain ⟨σ', e, h1, h2⟩ := h a _ σ hr hy hin ha
  exact ⟨_, σ', e, rfl, trivial, h1, h2⟩

/-- **A piece that keeps the variables**, inside the block. -/
theorem AddsTerms.inner (h : AddsTerms cfg In y ts m) (V0 : Vars) :
    AddsBetween cfg pieceW In (fun _ => True) y ts (Inner V0 (wd y)) (Inner V0 (wd y)) m := by
  intro a V σ hV hin ha
  obtain ⟨σ', e, h1, h2⟩ := h a V σ hV.2.1 hV.2.2 hin ha
  exact ⟨V, σ', e, hV, trivial, h1, h2⟩

/-- **A list of parts that all keep the same condition on the variables.** -/
theorem AddsBetween.flatMap (hs : Stable W In) {A : Type} (C : Ctx) (env : ExecEnv) (ω : Oracle)
    (c : A → List ACode) (t : A → List (Item r)) :
    ∀ xs : List A,
      (∀ x ∈ xs, AddsBetween cfg W In (fun _ => True) y (t x) I I (semL C env ω (c x))) →
      AddsBetween cfg W In (fun _ => True) y (xs.flatMap t) I I (semL C env ω (xs.flatMap c))
  | [], _ => fun _ V σ hV _ ha => ⟨V, σ, by simp [semL], hV, trivial, ha, fun _ _ => rfl⟩
  | x :: xs, h => by
      rw [List.flatMap_cons, List.flatMap_cons, semL_seqM]
      exact ((h x (by simp)).append
        (AddsBetween.flatMap hs C env ω c t xs fun z hz => h z (by simp [hz])) hs
        fun _ hi _ => hi).mono (fun _ hk => hk.elim id id) (fun _ hV => hV) (fun _ hV => hV)
        fun _ hσ => hσ

/-- **A body in braces is a piece**: what it declares is forgotten at its end. -/
theorem AddsBetween.block (C : Ctx) (env : ExecEnv) (ω : Oracle) {cs : List ACode}
    (hW : ∀ k, W k → pieceW k)
    (h : ∀ V0, look V0 "r" = some rW → look V0 "y" = some (wd y) →
      AddsBetween cfg W In Out y ts (· = V0) (fun V => ∃ A, V = A ++ V0) (semL C env ω cs)) :
    AddsTerms cfg In y ts (semL C env ω [.block cs]) := by
  intro a V σ hr hy hin ha
  obtain ⟨V', σ', e, ⟨A, rfl⟩, -, h1, h2⟩ := h V hr hy a V σ rfl hin ha
  refine ⟨σ', ?_, h1, fun k hk => h2 k fun h => hk (hW k h)⟩
  rw [semL_single, ACode.sem, e, blockRes_next]
  simp [restoreV]

end Between

/-! ### The native bodies -/

section Native
variable (C : Ctx) (env : ExecEnv) (ω : Oracle)

/-- **The store that a native body leaves**, called with `q_pc` at byte `off` from the store `σ`:
    the store at the end of the body's meaning. If the body does not end normally it is `σ`; the
    statements show that this does not occur. `V0` are the variables outside the block, `y` is the
    word of the challenge.

    `Qvm.run` takes the native bodies as functions on stores, and `loop_sem` asks that the bodies
    compute them from *every* store (`NatSem`). A body that reads the inputs adds its identities
    only from a store that has them; so the statements take this function and ask for the bodies'
    meaning only along the run. -/
def natOf (cfg : QCfg) (len : Nat) (nb : NK → List PCode) (y : U256) (V0 : Vars) (n : NK)
    (off : Nat) (σ : Store) : Store :=
  match semL C env ω (toACodeL (nb n)) (natV n ++ Vq cfg len ⟨off, 0, false⟩ 0 y V0) σ with
  | .next _ σ' => σ'
  | _ => σ

end Native

end Midfall.Proofs.Algebra.Stages
