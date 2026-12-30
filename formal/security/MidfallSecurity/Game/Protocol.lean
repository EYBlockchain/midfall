import MidfallSecurity.Core.Count
import MidfallSecurity.Game.Chain

/-!
# Game.Protocol: a generic chained-hash protocol with an algebraic layer

## What this file is
The record `ChainProtocol` (brief G: "a generic chained-hash protocol record"): `k` rounds, the
block each round absorbs, an abstract acceptance predicate, explanations (the algebraic model's
coefficients) with their validity under the setup secret, the named extractor, the relation, the
per-round bad sets, the error polynomial of the pairing step. Its laws `ChainProtocol.Laws` are
the deterministic facts T4 consumes: T3 for the record (`core`), the pairing step (`pairing`),
representation uniqueness (`diff_root`), injectivity of the blocks, the bad-set counts.

## What it is for
`Game/Experiment.lean` states T4 for any record with `Laws`. The Reference instance (layers A to
F supply each law) is not in this file.

## Where it sits
Imports `Core/Count.lean` (`AtMost`) and `Game/Chain.lean`.

## The main declarations
`ChainProtocol`, `ChainProtocol.query`, `ChainProtocol.Valid`, `ChainProtocol.QValid`,
`ChainProtocol.Laws`, an `example` of `Laws`.

## How to read it
Messages, explanations and challenges are lists: `ms` has `k + 1` entries (round `k` is the
final message, never hashed: the Reference's `pi`), `ch` has `k`. A bad set takes only the prefix
`ms.take (j+1)`, `es.take (j+1)`, `ch.take j`, so it cannot depend on later data (decision S3).

## What it does not do
No probability, no adversary (see `Experiment.lean`). Crude skeleton: one-line docstrings.
-/

set_option autoImplicit false

open Polynomial

namespace Midfall.Security.Game

open Midfall

/-- A chained-hash protocol over the field `F`, with an algebraic layer. -/
structure ChainProtocol (F : Type) [Field F] where
  /-- Statements (public inputs). -/
  S : Type
  /-- Round messages (the items read in one round). -/
  M : Type
  /-- Slot shapes (for the Reference, lists of point/scalar slots). -/
  Shape : Type
  /-- The slot shape carried by a message bundle. -/
  slots : M → Shape
  /-- The slot shape prescribed for each round. -/
  shape : ℕ → Shape
  /-- Explanations of a round message: coefficients over the setup for its group elements. -/
  X : Type
  /-- Witnesses (what the extractor returns). -/
  W : Type
  /-- Number of challenges (squeezes). -/
  k : ℕ
  /-- The bytes absorbed in round `j` before challenge `j`; round 0 also absorbs the statement. -/
  block : ℕ → S → M → Bytes
  /-- The fixed 32 bytes every round-0 block starts with (the key digest `transcriptRepr`). -/
  init : Bytes
  /-- The abstract verifier on the setup secret, messages and challenges (layer A's
      `Abs.Accepts`). Setup secret `τ` first (proposal C34): acceptance and pairing may read
      the key family and SRS of `τ`. -/
  accepts : F → S → List M → List F → Prop
  /-- The named straight-line extractor (decision S7). -/
  extract : S → List M → List X → W
  /-- The relation, at the challenge values (U6). -/
  rel : S → List F → W → Prop
  /-- Bad set of challenge `j`, a function of the prefix only. -/
  bad : ℕ → S → List M → List X → List F → Set F
  /-- The pairing step's error polynomial (layer E's `errPoly`). -/
  errPoly : S → List M → List X → List F → F[X]
  /-- Validity of an explanation under the setup secret `τ`. -/
  valid : F → M → X → Prop
  /-- A non-zero difference of two explanations of one message (representation uniqueness). -/
  diff : M → X → X → F[X]

namespace ChainProtocol

variable {F : Type} [Field F] (P : ChainProtocol F)

/-- The hash input of round `j` with chain state `pre` (empty for `j = 0`, else 32 bytes). -/
def query (j : ℕ) (pre : Bytes) (s : P.S) (m : P.M) : Bytes := pre ++ P.block j s m

/-- Every explanation of the final output is valid under `τ`. -/
def Valid (τ : F) (ms : List P.M) (es : List P.X) : Prop :=
  ms.length = es.length ∧ ∀ (j : ℕ) (hj : j < ms.length) (he : j < es.length), P.valid τ ms[j] es[j]

/-- A hash query's explanation `qx` (one explanation per round reading) explains every message
    the bytes `b` contain under every round's fixed-width layout. -/
def QValid (τ : F) (b : Bytes) (qx : ℕ → P.X) : Prop :=
  ∀ (j : ℕ) (pre : Bytes) (s : P.S) (m : P.M),
    (if j = 0 then pre = ByteArray.empty else pre.size = 32) →
    b = P.query j pre s m → P.valid τ m (qx j)

/-- The deterministic laws T4 needs of a record; `d j` is the count of round `j`, `D` the degree
    bound of the root game. Each field is supplied by another layer for the Reference instance. -/
structure Laws (d : ℕ → ℕ) (D : ℕ) : Prop where
  /-- Blocks are injective between bundles of one slot shape.  The shape premise is necessary:
      a point encoding and several scalar encodings can have the same bytes (proposal C25). -/
  block_inj : ∀ j s s' m m', P.slots m = P.slots m' →
    P.block j s m = P.block j s' m' → m = m' ∧ (j = 0 → s = s')
  /-- Accepted message bundles have the shape prescribed for their rounds. -/
  accepts_shape : ∀ τ s ms ch, P.accepts τ s ms ch →
    ∀ (j : ℕ) (hj : j < ms.length), P.slots ms[j] = P.shape j
  /-- `init` has 32 bytes. -/
  init_size : P.init.size = 32
  /-- Every round-0 block starts with `init`. -/
  init_prefix : ∀ s m, ∃ rest, P.block 0 s m = P.init ++ rest
  /-- T3 for the record (layer F). -/
  core : ∀ τ s ms es ch, ms.length = P.k + 1 → ch.length = P.k → P.Valid τ ms es →
    P.accepts τ s ms ch →
      P.rel s ch (P.extract s ms es)
      ∨ (∃ (j : ℕ) (hj : j < ch.length),
          ch[j] ∈ P.bad j s (ms.take (j + 1)) (es.take (j + 1)) (ch.take j))
      ∨ P.errPoly s ms es ch ≠ 0
  /-- The pairing step (layer E): acceptance with valid explanations makes `τ` a root. -/
  pairing : ∀ τ s ms es ch, P.Valid τ ms es → P.accepts τ s ms ch →
    (P.errPoly s ms es ch).eval τ = 0
  /-- Degree of the error polynomial for valid explanations.  Without the validity premise,
      arbitrary coefficient lists can contain polynomials of any degree. -/
  errDeg : ∀ τ s ms es ch, P.Valid τ ms es → (P.errPoly s ms es ch).natDegree ≤ D
  /-- Representation uniqueness: two different valid explanations give a root of degree `≤ D`. -/
  diff_root : ∀ τ m e e', P.valid τ m e → P.valid τ m e' → e ≠ e' →
    P.diff m e e' ≠ 0 ∧ (P.diff m e e').eval τ = 0 ∧ (P.diff m e e').natDegree ≤ D
  /-- The counts of the bad sets (layers B to E). -/
  bad_count : ∀ j s ms es ch, AtMost (P.bad j s ms es ch) (d j)

end ChainProtocol

/-- The empty protocol: one statement, no round, never accepts. Only shows `Laws` can hold. -/
noncomputable def trivialProtocol (F : Type) [Field F] : ChainProtocol F where
  S := Unit
  M := Unit
  Shape := Unit
  slots := fun _ => ()
  shape := fun _ => ()
  X := Unit
  W := Unit
  k := 0
  block := fun _ _ _ => ByteArray.mk (Array.replicate 32 0)
  init := ByteArray.mk (Array.replicate 32 0)
  accepts := fun _ _ _ _ => False
  extract := fun _ _ _ => ()
  rel := fun _ _ _ => True
  bad := fun _ _ _ _ _ => ∅
  errPoly := fun _ _ _ _ => 0
  valid := fun _ _ _ => True
  diff := fun _ _ _ => 0

/-- `Laws` is satisfiable (by the empty protocol). -/
example (F : Type) [Field F] : (trivialProtocol F).Laws (fun _ => 0) 0 := by
  -- Strategy: every field is trivial for the empty protocol; `init ++ empty` for the prefix.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j s s' m m' _ _; exact ⟨rfl, fun _ => rfl⟩
  · intro τ s ms ch h; exact h.elim
  · rfl
  · intro s m; exact ⟨ByteArray.empty, by simp [trivialProtocol]⟩
  · intro τ s ms es ch _ _ _ h; exact h.elim
  · intro τ s ms es ch _ h; exact h.elim
  · intro τ s ms es ch _; simp [trivialProtocol]
  · intro τ m e e' _ _ h; exact (h rfl).elim
  · intro j s ms es ch; exact atMost_empty 0

end Midfall.Security.Game
