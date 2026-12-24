import MidfallSecurity.Game.Protocol
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.Pi

/-!
# Game.Experiment: T4 in counting form over finite answer tables

## What this file is
The knowledge-soundness experiment of SECURITY-SPEC §7.4 for a `ChainProtocol`, stated without a
probability library (brief G: "if VCVio blocks a statement, give it as a count over finite oracle
tables"). The random oracle is lazy: the `t`-th fresh hash query is answered by `a t`, where
`a : Fin T → H256` ranges over all `2 ^ (256 T)` tables. The setup secret `τ` ranges over `F`. A
probability is a count divided by `|F| · 2 ^ (256 T)`.

## What it is for
T4 (`ks_count`) and its three error terms: bad challenges (`card_badHit_le`), chain collisions
(`card_coll_le`), the root game of a named reduction (`reduce`). `ks_bound` assembles them.

## Where it sits
Imports `Game/Protocol.lean`. Nothing imports it yet; the Reference instance is open.

## The main declarations
`Strat` (a deterministic adversary as a query tree), `Strat.Bounded`, `LazyState`, `infoOf` (the
round and prefix of a query reconstructed from the chain), `ask`, `runStrat`, `chainLazy`,
`outcome`, `Algebraic`, `Win`, `BadHit`, `Coll`, `RootEvent`, `candidate`, `reduce`, `rootWins`,
`ks_count`, `card_badHit_le`, `card_coll_le`, `ks_bound`.

## How to read it
An adversary query is bytes with an explanation per round reading (`ℕ → X`): the algebraic model
applied to hash queries, a byte string containing group elements by each round's layout. When a
query is answered fresh, its round and prefix are rebuilt from the answers seen so far (`infoOf`),
and the answer is checked against that round's bad set (`hits`): the bad set is fixed before the
answer is drawn, so each hit has `≤ d · mult` answers out of `2 ^ 256`.

## What it does not do
No VCVio. Adversaries are deterministic (a randomised one is an average of these). Crude skeleton.
-/

set_option autoImplicit false

open Polynomial

namespace Midfall.Security.Game

open Midfall Classical

/-- A deterministic adversary: a tree of hash queries, each answered by a digest. -/
inductive Strat (Qry Out : Type) where
  | done : Out → Strat Qry Out
  | query : Qry → (H256 → Strat Qry Out) → Strat Qry Out

/-- The adversary makes at most `Q` hash queries on every path. -/
inductive Strat.Bounded {Qry Out : Type} : Strat Qry Out → ℕ → Prop
  | done (o : Out) (n : ℕ) : Strat.Bounded (.done o) n
  | query (q : Qry) (k : H256 → Strat Qry Out) (n : ℕ) (h : ∀ d, Strat.Bounded (k d) n) :
      Strat.Bounded (.query q k) (n + 1)

variable {F : Type} [Field F] (P : ChainProtocol F) (toF : H256 → F)

/-- The round, statement and prefix of a hash query, as the chain determines them. -/
structure Info where
  /-- Round. -/
  j : ℕ
  /-- Statement. -/
  s : P.S
  /-- Messages of rounds `0..j`. -/
  ms : List P.M
  /-- Explanations of rounds `0..j`, as given at query time. -/
  es : List P.X
  /-- Challenges of rounds `0..j-1`. -/
  chs : List F

/-- The lazy oracle's state, with the bookkeeping of the analysis. -/
structure LazyState where
  /-- Answered queries. -/
  cache : List (Bytes × H256) := []
  /-- Number of fresh answers drawn. -/
  fresh : ℕ := 0
  /-- The query answered by each fresh index, in order. -/
  freshQ : List Bytes := []
  /-- Reconstructed info of each fresh query, keyed by its answer. -/
  tbl : List (H256 × Info P) := []
  /-- Fresh indices whose answer fell in the bad set of the query's reconstructed prefix. -/
  hits : List ℕ := []
  /-- Every query with its explanation, adversary's then verifier's, in order. -/
  log : List (Bytes × (ℕ → P.X)) := []

/-- The info of query `b`: a child of the earliest query whose digest prefixes it, else a root. -/
noncomputable def infoOf (tbl : List (H256 × Info P)) (b : Bytes) (qx : ℕ → P.X) :
    Option (Info P) :=
  match tbl.find? (fun e => decide (∃ rest, b = wordToBytesBE e.1 ++ rest)) with
  | some (h, i) =>
      if hm : ∃ m, b = P.query (i.j + 1) (wordToBytesBE h) i.s m then
        some ⟨i.j + 1, i.s, i.ms ++ [hm.choose], i.es ++ [qx (i.j + 1)], i.chs ++ [toF h]⟩
      else none
  | none =>
      if hr : ∃ s m, b = P.block 0 s m then
        some ⟨0, hr.choose, [hr.choose_spec.choose], [qx 0], []⟩
      else none

/-- One query to the lazy oracle with answers `a`, with the bookkeeping. -/
noncomputable def ask (a : ℕ → H256) (st : LazyState P) (b : Bytes) (qx : ℕ → P.X) :
    H256 × LazyState P :=
  match st.cache.lookup b with
  | some h => (h, { st with log := st.log ++ [(b, qx)] })
  | none =>
      let h := a st.fresh
      let inf := infoOf P toF st.tbl b qx
      let hit : Prop := ∃ i, inf = some i ∧ toF h ∈ P.bad i.j i.s i.ms i.es i.chs
      (h, { cache := st.cache ++ [(b, h)], fresh := st.fresh + 1, freshQ := st.freshQ ++ [b],
            tbl := st.tbl ++ (inf.map (fun i => (h, i))).toList,
            hits := if hit then st.hits ++ [st.fresh] else st.hits,
            log := st.log ++ [(b, qx)] })

/-- Run an adversary against the lazy oracle. -/
noncomputable def runStrat {Out : Type} (a : ℕ → H256) :
    Strat (Bytes × (ℕ → P.X)) Out → LazyState P → Out × LazyState P
  | .done o, st => (o, st)
  | .query (b, qx) k, st => runStrat a (k (ask P toF a st b qx).1) (ask P toF a st b qx).2

/-- The verifier's chain on the final output: one query per round, the final explanation attached. -/
noncomputable def chainLazy (a : ℕ → H256) (s : P.S) :
    ℕ → Bytes → List (P.M × P.X) → LazyState P → List F × LazyState P
  | _, _, [], st => ([], st)
  | j, pre, (m, e) :: rest, st =>
      let r := ask P toF a st (P.query j pre s m) (fun _ => e)
      let t := chainLazy a s (j + 1) (wordToBytesBE r.1) rest r.2
      (toF r.1 :: t.1, t.2)

/-- What one run produces. -/
structure Outcome where
  /-- Statement. -/
  s : P.S
  /-- Messages, `k + 1` of them if well formed. -/
  ms : List P.M
  /-- Final explanations. -/
  es : List P.X
  /-- The challenges of the verifier's chain. -/
  ch : List F
  /-- Number of adversary queries (a prefix of `st.log`). -/
  nAdv : ℕ
  /-- Final state. -/
  st : LazyState P

/-- The extension of a finite answer table by `0`. -/
def ext {T : ℕ} (a : Fin T → H256) (n : ℕ) : H256 := if h : n < T then a ⟨n, h⟩ else 0

/-- Run the adversary, then the verifier's chain, against the answers `a`. -/
noncomputable def outcome (A : Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) {T : ℕ}
    (a : Fin T → H256) : Outcome P :=
  let r := runStrat P toF (ext a) A {}
  let (s, ms, es) := r.1
  let c := chainLazy P toF (ext a) s 0 ByteArray.empty ((ms.zip es).take P.k) r.2
  ⟨s, ms, es, c.1, r.2.log.length, c.2⟩

/-- Algebraic adversary: under every secret and table, every query explanation and the final
    explanations are valid. -/
def Algebraic {Setup : Type} (mkSetup : F → Setup)
    (A : Setup → Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) (T : ℕ) : Prop :=
  ∀ (τ : F) (a : Fin T → H256), let o := outcome P toF (A (mkSetup τ)) a
    P.Valid τ o.ms o.es ∧ ∀ e ∈ o.st.log.take o.nAdv, P.QValid τ e.1 e.2

/-- The adversary wins: the verifier accepts and the extracted witness fails the relation. -/
def Win (o : Outcome P) : Prop :=
  o.ms.length = P.k + 1 ∧ P.accepts o.s o.ms o.ch ∧ ¬ P.rel o.s o.ch (P.extract o.s o.ms o.es)

/-- Some fresh answer fell in the bad set fixed before it. -/
def BadHit (o : Outcome P) : Prop := o.st.hits ≠ []

/-- Chain bookkeeping fails: two equal fresh answers, an answer encoding to `init`, or a query
    prefixed by the digest of a later fresh query. -/
def Coll {T : ℕ} (a : Fin T → H256) (o : Outcome P) : Prop :=
  (∃ i j : Fin T, i < j ∧ a i = a j) ∨ (∃ i : Fin T, wordToBytesBE (a i) = P.init) ∨
  (∃ (i j : ℕ) (hi : i < o.st.freshQ.length), i < j ∧ j < T ∧
    ∃ rest, o.st.freshQ[i] = wordToBytesBE (ext a j) ++ rest)

/-- The first explanation logged with bytes `b`. -/
def firstExpl (log : List (Bytes × (ℕ → P.X))) (b : Bytes) : Option (ℕ → P.X) :=
  (log.find? (fun e => decide (e.1 = b))).map (·.2)

/-- The verifier's `j`-th query on the outcome. -/
def vQuery (o : Outcome P) (j : ℕ) : Bytes :=
  ((o.st.log.drop o.nAdv).map (·.1)).getD j ByteArray.empty

/-- A verifier query whose first query-time explanation for its round differs from the final
    one: `(j, m, e, qx)` with `m = ms[j]`, `e = es[j]`. -/
def MismatchAt (o : Outcome P) (t : ℕ × P.M × P.X × (ℕ → P.X)) : Prop :=
  o.ms[t.1]? = some t.2.1 ∧ o.es[t.1]? = some t.2.2.1 ∧
    firstExpl P o.st.log (vQuery P o t.1) = some t.2.2.2 ∧ t.2.2.2 t.1 ≠ t.2.2.1

/-- Some verifier query has a mismatched explanation. -/
def Mismatch (o : Outcome P) : Prop := ∃ t, MismatchAt P o t

/-- Root event: the error polynomial is non-zero, or a query-time explanation of a verifier
    query differs from the final one. -/
def RootEvent (o : Outcome P) : Prop :=
  P.errPoly o.s o.ms o.es o.ch ≠ 0 ∨ Mismatch P o

/-- The reduction's output: the error polynomial if the run accepts and it is non-zero, else the
    difference of the first mismatched explanations, else `0`. -/
noncomputable def candidate (o : Outcome P) : F[X] :=
  if P.accepts o.s o.ms o.ch ∧ P.errPoly o.s o.ms o.es o.ch ≠ 0 then P.errPoly o.s o.ms o.es o.ch
  else if h : Mismatch P o then
    P.diff h.choose.2.1 (h.choose.2.2.2 h.choose.1) h.choose.2.2.1
  else 0

/-- The named reduction: run the adversary once on the setup with its own coins `a` as the lazy
    oracle's answers, and read the candidate. It never uses `τ`. -/
noncomputable def reduce {Setup : Type}
    (A : Setup → Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) {T : ℕ}
    (setup : Setup) (a : Fin T → H256) : F[X] :=
  candidate P (outcome P toF (A setup) a)

/-- The root game won by `B` at secret `τ` and coins `a`: a non-zero polynomial of degree at
    most `D` with root `τ`. -/
def rootWins {Setup : Type} (mkSetup : F → Setup) (D : ℕ) {T : ℕ}
    (B : Setup → (Fin T → H256) → F[X]) (τ : F) (a : Fin T → H256) : Prop :=
  B (mkSetup τ) a ≠ 0 ∧ (B (mkSetup τ) a).natDegree ≤ D ∧ (B (mkSetup τ) a).eval τ = 0

variable [Fintype F] [DecidableEq F]

/-- **T4, counting form: the win set is covered by the three error events.**
    * In words: every (secret, table) on which an algebraic adversary wins is one where a fresh
      answer hit its bad set, the chain bookkeeping failed, or the named reduction wins the root
      game.
    * Hypotheses: `hL` the record's laws (T3 for the record, pairing step, uniqueness, injectivity);
      `hA` the adversary is algebraic; `hQ` at most `Q` queries, `T = Q + k` fresh answers suffice.
    * Does not say: that the events are rare (`card_badHit_le`, `card_coll_le`), nor that the root
      game is hard (that is the term).
    * Proof: pointwise. On a win, `core` gives a bad challenge or `errPoly ≠ 0`. `errPoly ≠ 0` with
      acceptance: `candidate` is it, and `pairing` gives the root. A bad challenge `j`: the verifier's
      query `j` was first answered fresh at some index; outside `Coll`, `infoOf` rebuilt round `j`
      with the final prefix (induction on `j`, using `block_inj`, `init_prefix`), unless a
      query-time explanation differs from the final one (then `candidate` is a `diff`, root by
      `diff_root`); so that index is in `hits`. -/
theorem ks_count {d : ℕ → ℕ} {D Q : ℕ} (hL : P.Laws d D) {Setup : Type} (mkSetup : F → Setup)
    (A : Setup → Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X))
    (hA : Algebraic P toF mkSetup A (Q + P.k)) (hQ : ∀ x, (A x).Bounded Q) :
    (Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
        Win P (outcome P toF (A (mkSetup ω.1)) ω.2))).card
      ≤ (Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
          BadHit P (outcome P toF (A (mkSetup ω.1)) ω.2))).card
        + (Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
          Coll P ω.2 (outcome P toF (A (mkSetup ω.1)) ω.2))).card
        + (Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
          rootWins mkSetup D (reduce P toF A) ω.1 ω.2)).card := by
  -- Strategy: `Finset.card_le_card` of the filter into the union of the three, then
  -- `Finset.card_union_le` twice; the inclusion is the pointwise argument of the docstring
  -- (the deterministic chain-bookkeeping lemma), the bulk of the work.
  sorry

/-- **Bad hits are rare.**
    * In words: at most `|F| · T · dmax · mult · 2^(256(T-1))` pairs (secret, table) have a hit.
    * Hypotheses: `hb` every bad set has `≤ dmax` elements; `hf` every fibre of `toF` has `≤ mult`
      digests (`mult = digestMult p = 3` for BLS12-381); `hQ` the query bound.
    * Does not say: which round is hit.
    * Proof: union over the fresh index `t < T`; for fixed `τ` and `a` off `t`, the bad set at `t` is
      a function of `a 0, …, a (t-1)` (fixed before `a t`), and `a t` lies in its preimage under
      `toF`, of size `≤ dmax · mult` (`AtMost.preimage`). -/
theorem card_badHit_le {dmax mult Q : ℕ} {Setup : Type} (mkSetup : F → Setup)
    (A : Setup → Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X))
    (hb : ∀ j s ms es ch, AtMost (P.bad j s ms es ch) dmax)
    (hf : ∀ c : F, AtMost {h : H256 | toF h = c} mult) (hQ : ∀ x, (A x).Bounded Q) :
    (Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
        BadHit P (outcome P toF (A (mkSetup ω.1)) ω.2))).card
      ≤ Fintype.card F * ((Q + P.k) * (dmax * mult) * 2 ^ (256 * (Q + P.k - 1))) := by
  -- Strategy: `hits ⊆` fresh indices; per index, count tables by `Fintype.card_pi` with the
  -- coordinate `t` restricted to the preimage of the bad set; sum with `Finset.card_biUnion_le`.
  sorry

/-- **Chain collisions are rare.**
    * In words: at most `|F| · T² · 2^(256(T-1))` pairs have a collision, an answer equal to `init`,
      or a query prefixed by a later answer.
    * Hypotheses: `hQ` (so `freshQ` has at most `T` entries, the `i`-th fixed by `a 0..a (i-1)`).
    * Does not say: anything about the adversary's success.
    * Proof: three unions over pairs `i < j` (or single `i`), each event pins `a j` (or `a i`) to one
      value fixed by the other coordinates; `T(T-1)/2 + T + T(T-1)/2 ≤ T²`. -/
theorem card_coll_le {Q : ℕ} (hinit : P.init.size = 32) {Setup : Type} (mkSetup : F → Setup)
    (A : Setup → Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X))
    (hQ : ∀ x, (A x).Bounded Q) :
    (Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
        Coll P ω.2 (outcome P toF (A (mkSetup ω.1)) ω.2))).card
      ≤ Fintype.card F * ((Q + P.k) * (Q + P.k) * 2 ^ (256 * (Q + P.k - 1))) := by
  -- Strategy: `Finset.card_union_le`; for each pair, `Fintype.card_pi` with one coordinate fixed.
  sorry

/-- **T4, the bound.** Divided by `|F| · 2^(256 T)`, this reads
    `Pr[win] ≤ (Q+k)·dmax·mult / 2^256 + (Q+k)² / 2^256 + Pr[root game won by reduce A]`.
    * Hypotheses: as `ks_count`, `card_badHit_le`, `card_coll_le` (one line each there).
    * Does not say: that the root game is hard, nor the value of `dmax` for the deployed key
      (it contains `batchErr`, SECURITY-SPEC §10.1).
    * Proof: `ks_count`, then the two counts, by `Nat.add_le_add`. [proved] -/
theorem ks_bound {d : ℕ → ℕ} {D Q dmax mult : ℕ} (hL : P.Laws d D) {Setup : Type}
    (mkSetup : F → Setup) (A : Setup → Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X))
    (hA : Algebraic P toF mkSetup A (Q + P.k)) (hQ : ∀ x, (A x).Bounded Q)
    (hb : ∀ j s ms es ch, AtMost (P.bad j s ms es ch) dmax)
    (hf : ∀ c : F, AtMost {h : H256 | toF h = c} mult) :
    (Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
        Win P (outcome P toF (A (mkSetup ω.1)) ω.2))).card
      ≤ Fintype.card F * ((Q + P.k) * (dmax * mult) * 2 ^ (256 * (Q + P.k - 1)))
        + Fintype.card F * ((Q + P.k) * (Q + P.k) * 2 ^ (256 * (Q + P.k - 1)))
        + (Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
          rootWins mkSetup D (reduce P toF A) ω.1 ω.2)).card := by
  -- Strategy: chain the three lemmas.
  refine (ks_count P toF hL mkSetup A hA hQ).trans ?_
  gcongr
  · exact card_badHit_le P toF mkSetup A hb hf hQ
  · exact card_coll_le P toF hL.init_size mkSetup A hQ

end Midfall.Security.Game
