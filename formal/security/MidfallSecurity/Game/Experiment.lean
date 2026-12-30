import MidfallSecurity.Game.Protocol
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.Pi
import MidfallSecurity.Game.TableCount
import MidfallSecurity.Game.Bytes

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
      if hm : ∃ m, P.slots m = P.shape (i.j + 1) ∧
          b = P.query (i.j + 1) (wordToBytesBE h) i.s m then
        some ⟨i.j + 1, i.s, i.ms ++ [hm.choose], i.es ++ [qx (i.j + 1)], i.chs ++ [toF h]⟩
      else none
  | none =>
      if hr : ∃ s m, P.slots m = P.shape 0 ∧ b = P.block 0 s m then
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

/-- The adversary wins at setup secret `τ`: the verifier accepts and the extracted witness
    fails the relation. Proposal C34: acceptance is evaluated at the sampled secret `τ`. -/
def Win (τ : F) (o : Outcome P) : Prop :=
  o.ms.length = P.k + 1 ∧ P.accepts τ o.s o.ms o.ch ∧ ¬ P.rel o.s o.ch (P.extract o.s o.ms o.es)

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
    one: `(j, m, e, qx)` with `j < k` (a round the verifier hashes), `m = ms[j]`, `e = es[j]`.
    The bound `j < k` is proposal C11 (2026-12-27): without it `vQuery` reads the empty string at
    `j = k`, an adversary that hashed the empty string with an invalid explanation makes a
    spurious witness, and `candidate`'s choice among witnesses decides the root game. -/
def MismatchAt (o : Outcome P) (t : ℕ × P.M × P.X × (ℕ → P.X)) : Prop :=
  t.1 < P.k ∧ o.ms[t.1]? = some t.2.1 ∧ o.es[t.1]? = some t.2.2.1 ∧
    firstExpl P o.st.log (vQuery P o t.1) = some t.2.2.2 ∧ t.2.2.2 t.1 ≠ t.2.2.1

/-- Some verifier query has a mismatched explanation. -/
def Mismatch (o : Outcome P) : Prop := ∃ t, MismatchAt P o t

/-- Root event: the error polynomial is non-zero, or a query-time explanation of a verifier
    query differs from the final one. -/
def RootEvent (o : Outcome P) : Prop :=
  P.errPoly o.s o.ms o.es o.ch ≠ 0 ∨ Mismatch P o

/-- The reduction's output: the error polynomial if it is non-zero, else the difference of the
    first mismatched explanations, else `0`. It reads no setup secret and no acceptance bit: on
    a winning outcome acceptance holds, so the branch agrees with the accepted-run candidate;
    keeping the reduction independent of `τ` is needed since `rootWins` calls it on `mkSetup τ`. -/
noncomputable def candidate (o : Outcome P) : F[X] :=
  if P.errPoly o.s o.ms o.es o.ch ≠ 0 then P.errPoly o.s o.ms o.es o.ch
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

/-! ## Helpers of T4: the run as one strategy, and its bookkeeping

Everything below up to `ks_count` is new (2026-12-27, layer G, wave 2). The cut of the three
open lemmas into these helpers is in `docs/security/G-games.md` §8. -/

/-- **Sequential composition of adversaries**: run `S`, then `f` applied to its output. -/
def Strat.bind {Qry A B : Type} : Strat Qry A → (A → Strat Qry B) → Strat Qry B
  | .done o, f => f o
  | .query q k, f => .query q (fun d => Strat.bind (k d) f)

/-- **The verifier's chain as a strategy**: the queries `chainLazy` makes, in the same order and
    with the same explanations, so that the whole of `outcome` is one `runStrat`. -/
def chainStrat (s : P.S) :
    ℕ → Bytes → List (P.M × P.X) → Strat (Bytes × (ℕ → P.X)) (List F)
  | _, _, [] => .done []
  | j, pre, (m, e) :: rest =>
      .query (P.query j pre s m, fun _ => e)
        (fun h => Strat.bind (chainStrat s (j + 1) (wordToBytesBE h) rest)
          (fun l => .done (toF h :: l)))

/-- **The whole run of `outcome`**: the adversary, then the verifier's chain on its output. -/
def fullStrat (A : Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) :
    Strat (Bytes × (ℕ → P.X)) (List F) :=
  Strat.bind A (fun out =>
    chainStrat P toF out.1 0 ByteArray.empty ((out.2.1.zip out.2.2).take P.k))

/-- **Running a composition is running one part, then the other.**
    * In words: the run of `S.bind f` is the run of `S`, then the run of `f` of its output from
      the state `S` left.
    * Hypotheses: none.
    * Does not say: anything about the oracle.
    * Proof: induction on `S`, generalising the state. -/
theorem runStrat_bind {A B : Type} (a : ℕ → H256) (S : Strat (Bytes × (ℕ → P.X)) A)
    (f : A → Strat (Bytes × (ℕ → P.X)) B) (st : LazyState P) :
    runStrat P toF a (Strat.bind S f) st
      = runStrat P toF a (f (runStrat P toF a S st).1) (runStrat P toF a S st).2 := by
  -- Strategy: induction on `S`, generalising the state; a `done` leaf is `f o` itself.
  induction S generalizing st with
  | done o => rfl
  | query q k ih =>
    obtain ⟨b, qx⟩ := q
    simp only [Strat.bind, runStrat]
    exact ih _ _

/-- **`chainLazy` is the run of `chainStrat`.**
    * In words: the verifier's chain computed directly and as a strategy give the same challenges
      and the same final state.
    * Hypotheses: none.
    * Does not say: anything about acceptance.
    * Proof: induction on the list of messages, generalising round, prefix and state;
      `runStrat_bind` for the continuation. -/
theorem chainLazy_eq_runStrat (a : ℕ → H256) (s : P.S) (j : ℕ) (pre : Bytes)
    (l : List (P.M × P.X)) (st : LazyState P) :
    chainLazy P toF a s j pre l st = runStrat P toF a (chainStrat P toF s j pre l) st := by
  -- Strategy: induction on the messages; one query, then the continuation by `runStrat_bind`.
  induction l generalizing j pre st with
  | nil => rfl
  | cons me rest ih =>
    obtain ⟨m, e⟩ := me
    simp only [chainLazy, chainStrat, runStrat, runStrat_bind]
    rw [← ih]

/-- **The final state of `outcome` is the final state of one run.**
    * In words: the state an outcome ends in is the state `fullStrat` ends in, from the empty
      state, with the extended table `ext a`.
    * Hypotheses: none.
    * Does not say: anything about the outcome's other fields.
    * Proof: unfold `outcome`, `fullStrat`; `runStrat_bind`, `chainLazy_eq_runStrat`. -/
theorem outcome_st (A : Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) {T : ℕ}
    (a : Fin T → H256) :
    (outcome P toF A a).st = (runStrat P toF (ext a) (fullStrat P toF A) {}).2 := by
  -- Strategy: unfold both sides; the adversary's run is shared, the chain is `chainLazy`.
  simp only [outcome, fullStrat, runStrat_bind]
  rcases runStrat P toF (ext a) A {} with ⟨⟨s, ms, es⟩, st⟩
  simp only [chainLazy_eq_runStrat]

/-- **A query bound is monotone.**
    * In words: at most `n` queries is at most `m` queries when `n ≤ m`.
    * Hypotheses: `hnm`.
    * Does not say: anything else.
    * Proof: induction on the derivation of `Bounded`. -/
theorem Strat.Bounded.mono {Qry Out : Type} {S : Strat Qry Out} {n m : ℕ} (h : S.Bounded n)
    (hnm : n ≤ m) : S.Bounded m := by
  -- Strategy: induction on `h`, generalising `m`; a query node needs `m = m' + 1`.
  induction h generalizing m with
  | done o n => exact .done o m
  | query q k n hk ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .query q k m' (fun d => ih d (by omega))

/-- **Query bounds add under composition.**
    * In words: `S` with at most `n` queries followed by `f` with at most `m` makes at most
      `n + m`.
    * Hypotheses: `hS`, `hf`.
    * Does not say: anything else.
    * Proof: induction on the derivation of `hS`; `Strat.Bounded.mono` at the leaves. -/
theorem Strat.Bounded.bind {Qry A B : Type} {S : Strat Qry A} {f : A → Strat Qry B} {n m : ℕ}
    (hS : S.Bounded n) (hf : ∀ o, (f o).Bounded m) : (Strat.bind S f).Bounded (n + m) := by
  -- Strategy: induction on `hS`; at a leaf, `hf` raised to `n + m` by `mono`.
  induction hS with
  | done o n => exact (hf o).mono (by omega)
  | query q k n hk ih =>
    rw [Nat.add_right_comm]
    exact .query q _ (n + m) ih

/-- **The chain makes one query per message.**
    * In words: `chainStrat` on `l` makes at most `l.length` queries.
    * Hypotheses: none.
    * Does not say: that the queries are fresh.
    * Proof: induction on `l`; `Strat.Bounded.bind` with a `done` leaf. -/
theorem chainStrat_bounded (s : P.S) (j : ℕ) (pre : Bytes) (l : List (P.M × P.X)) :
    (chainStrat P toF s j pre l).Bounded l.length := by
  -- Strategy: induction on `l`; each message is one query followed by a `done` leaf.
  induction l generalizing j pre with
  | nil => exact .done _ _
  | cons me rest ih =>
    obtain ⟨m, e⟩ := me
    exact .query _ _ _ (fun h => by
      have := (ih (j + 1) (wordToBytesBE h)).bind (f := fun l => Strat.done (toF h :: l)) (m := 0)
        (fun _ => .done _ _)
      simpa using this)

/-- **The whole run makes at most `Q + k` queries.**
    * In words: an adversary with at most `Q` queries, followed by the verifier's chain on at most
      `k` messages, makes at most `Q + k` queries.
    * Hypotheses: `hA`.
    * Does not say: how many are fresh (at most as many).
    * Proof: `Strat.Bounded.bind`, `chainStrat_bounded`, `List.length_take_le`. -/
theorem fullStrat_bounded {A : Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)} {Q : ℕ}
    (hA : A.Bounded Q) : (fullStrat P toF A).Bounded (Q + P.k) := by
  -- Strategy: `Q` for the adversary plus at most `k` messages for the chain.
  exact hA.bind (fun _ => (chainStrat_bounded P toF _ _ _ _).mono (List.length_take_le _ _))

/-- One oracle call of the analysis: `st'` is the state after asking some query in `st`. -/
def AskStep (a : ℕ → H256) (st st' : LazyState P) : Prop :=
  ∃ b qx, st' = (ask P toF a st b qx).2

/-- **A run is a sequence of oracle calls.**
    * In words: the final state of a run is reached from the initial one by oracle calls.
    * Hypotheses: none.
    * Does not say: which calls.
    * Proof: induction on `S`. -/
theorem runStrat_reach {Out : Type} (a : ℕ → H256) (S : Strat (Bytes × (ℕ → P.X)) Out)
    (st : LazyState P) :
    Relation.ReflTransGen (AskStep P toF a) st (runStrat P toF a S st).2 := by
  -- Strategy: induction on `S`; each query is one `AskStep` in front.
  induction S generalizing st with
  | done o => exact .refl
  | query q k ih =>
    obtain ⟨b, qx⟩ := q
    exact .head ⟨b, qx, rfl⟩ (ih _ _)

/-- What every reachable state keeps: one recorded query per fresh index, and every hit is an
    index already drawn. -/
def Tidy (st : LazyState P) : Prop :=
  st.freshQ.length = st.fresh ∧ ∀ t ∈ st.hits, t < st.fresh

/-- **A cached query**: its answer is the cached one, and only the log grows.
    * Hypotheses: `hc`, the query is in the cache.
    * Does not say: anything about a fresh query (`ask_of_lookup_none`).
    * Proof: unfold `ask`. -/
theorem ask_of_lookup_some (a : ℕ → H256) (st : LazyState P) (b : Bytes) (qx : ℕ → P.X)
    {h : H256} (hc : st.cache.lookup b = some h) :
    ask P toF a st b qx = (h, { st with log := st.log ++ [(b, qx)] }) := by
  -- The cached branch of the match.
  simp [ask, hc]

/-- **A fresh query**: its answer is `a st.fresh`, and every list of the bookkeeping grows by one
    entry (the table by the reconstructed info, if any; the hits by the current index if the
    answer lies in that info's bad set).
    * Hypotheses: `hc`, the query is not in the cache.
    * Does not say: anything about a cached query (`ask_of_lookup_some`).
    * Proof: unfold `ask`. -/
theorem ask_of_lookup_none (a : ℕ → H256) (st : LazyState P) (b : Bytes) (qx : ℕ → P.X)
    (hc : st.cache.lookup b = none) :
    ask P toF a st b qx = (a st.fresh,
      { cache := st.cache ++ [(b, a st.fresh)], fresh := st.fresh + 1,
        freshQ := st.freshQ ++ [b],
        tbl := st.tbl ++ ((infoOf P toF st.tbl b qx).map (fun i => (a st.fresh, i))).toList,
        hits := if (∃ i, infoOf P toF st.tbl b qx = some i ∧
            toF (a st.fresh) ∈ P.bad i.j i.s i.ms i.es i.chs) then st.hits ++ [st.fresh]
          else st.hits,
        log := st.log ++ [(b, qx)] }) := by
  -- The fresh branch of the match.
  simp only [ask, hc]

/-- **One oracle call extends the state.**
    * In words: the fresh count grows by at most one, `freshQ` grows at the end, and a new hit is
      the current fresh index.
    * Hypotheses: none.
    * Does not say: anything about the cache.
    * Proof: the two branches of `ask`. -/
theorem ask_extends (a : ℕ → H256) (st : LazyState P) (b : Bytes) (qx : ℕ → P.X) :
    st.fresh ≤ (ask P toF a st b qx).2.fresh ∧ (ask P toF a st b qx).2.fresh ≤ st.fresh + 1 ∧
      (∃ l, (ask P toF a st b qx).2.freshQ = st.freshQ ++ l) ∧
      ∃ l, (ask P toF a st b qx).2.hits = st.hits ++ l ∧ ∀ x ∈ l, st.fresh ≤ x := by
  -- Strategy: case on the cache; on a fresh answer, case on the hit.
  cases hc : st.cache.lookup b with
  | some h =>
    rw [ask_of_lookup_some P toF a st b qx hc]
    exact ⟨le_rfl, Nat.le_succ _, ⟨[], by simp⟩, [], by simp, by simp⟩
  | none =>
    rw [ask_of_lookup_none P toF a st b qx hc]
    refine ⟨Nat.le_succ _, le_rfl, ⟨[b], rfl⟩, ?_⟩
    dsimp only
    split_ifs
    · exact ⟨[st.fresh], rfl, by simp⟩
    · exact ⟨[], by simp, by simp⟩

/-- **One oracle call keeps a state tidy.**
    * Hypotheses: `hs`.
    * Does not say: anything else.
    * Proof: the two branches of `ask`; a new hit is the old fresh count, below the new one. -/
theorem tidy_ask (a : ℕ → H256) {st : LazyState P} (b : Bytes) (qx : ℕ → P.X)
    (hs : Tidy P st) : Tidy P (ask P toF a st b qx).2 := by
  -- Strategy: case on the cache, then on the hit.
  obtain ⟨h1, h2⟩ := hs
  cases hc : st.cache.lookup b with
  | some h => rw [ask_of_lookup_some P toF a st b qx hc]; exact ⟨h1, h2⟩
  | none =>
    rw [ask_of_lookup_none P toF a st b qx hc]
    refine ⟨by simp [h1], fun t ht => ?_⟩
    dsimp only at ht ⊢
    split_ifs at ht
    · rcases List.mem_append.1 ht with ht | ht
      · exact Nat.lt_succ_of_lt (h2 t ht)
      · simp at ht; omega
    · exact Nat.lt_succ_of_lt (h2 t ht)

/-- **The empty state is tidy.** Proof: both lists are empty. -/
theorem tidy_empty : Tidy P ({} : LazyState P) := by
  exact ⟨rfl, by simp⟩

/-- **Oracle calls keep a state tidy.**
    * In words: an oracle call from a tidy state reaches a tidy state.
    * Hypotheses: `h`.
    * Does not say: anything else.
    * Proof: unfold `ask`; on a fresh answer both lists grow by the current fresh index. -/
theorem tidy_reach {a : ℕ → H256} {st st' : LazyState P}
    (h : Relation.ReflTransGen (AskStep P toF a) st st') (hs : Tidy P st) : Tidy P st' := by
  -- Strategy: induction on the calls; `tidy_ask` at each.
  induction h with
  | refl => exact hs
  | tail _ hstep ih =>
    obtain ⟨b, qx, rfl⟩ := hstep
    exact tidy_ask P toF a b qx ih

/-- **Reachable states extend the earlier ones.**
    * In words: along oracle calls the fresh count does not decrease, `freshQ` only grows at the
      end, and every hit added is at least the earlier fresh count.
    * Hypotheses: `h`.
    * Does not say: anything about the cache or the table.
    * Proof: induction on `h`; one `ask` appends at most one entry, equal to the current fresh
      count. -/
theorem reach_extends {a : ℕ → H256} {st st' : LazyState P}
    (h : Relation.ReflTransGen (AskStep P toF a) st st') :
    st.fresh ≤ st'.fresh ∧ (∃ l, st'.freshQ = st.freshQ ++ l) ∧
      ∃ l, st'.hits = st.hits ++ l ∧ ∀ x ∈ l, st.fresh ≤ x := by
  -- Strategy: induction on the calls; `ask_extends` at each, and the lists concatenate.
  induction h with
  | refl => exact ⟨le_rfl, ⟨[], by simp⟩, [], by simp, by simp⟩
  | tail _ hstep ih =>
    obtain ⟨b, qx, rfl⟩ := hstep
    obtain ⟨f1, ⟨l1, q1⟩, l2, h2, g2⟩ := ih
    obtain ⟨f3, -, ⟨l3, q3⟩, l4, h4, g4⟩ := ask_extends P toF a _ b qx
    refine ⟨f1.trans f3, ⟨l1 ++ l3, by rw [q3, q1, List.append_assoc]⟩, l2 ++ l4,
      by rw [h4, h2, List.append_assoc], fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact g2 x hx
    · exact f1.trans (g4 x hx)

/-- **The fresh count grows by at most the query bound.**
    * In words: a run with at most `n` queries draws at most `n` fresh answers.
    * Hypotheses: `hS`.
    * Does not say: anything else.
    * Proof: induction on `hS`; one `ask` adds at most one. -/
theorem fresh_runStrat_le {Out : Type} (a : ℕ → H256) {S : Strat (Bytes × (ℕ → P.X)) Out}
    {n : ℕ} (hS : S.Bounded n) (st : LazyState P) :
    (runStrat P toF a S st).2.fresh ≤ st.fresh + n := by
  -- Strategy: induction on `hS`; `ask_extends` bounds each step by one.
  induction hS generalizing st with
  | done o n => simp [runStrat]
  | query q k n hk ih =>
    obtain ⟨b, qx⟩ := q
    simp only [runStrat]
    have h1 := ih (ask P toF a st b qx).1 (ask P toF a st b qx).2
    have h2 := (ask_extends P toF a st b qx).2.1
    omega

/-- **Prefix determinism: a run reads answer `n` only after it has fixed everything before.**
    * In words: take answers `a` and an index `n` not yet drawn. Either the run never draws
      answer `n`, and then it is the same for every `a'` that agrees with `a` below `n`; or it
      reaches a state `st₀` with `n` answers drawn and a fresh query `b` pending, the same `st₀`,
      `b`, `qx` and continuation `K` for every such `a'`, and the run with `a'` continues from
      the answer `a' n`.
    * Hypotheses: `hn`, the index is not yet drawn.
    * Does not say: what the continuation does.
    * Proof: induction on `S`, generalising the state. A cached query reads no answer; a fresh
      query with fresh count below `n` reads `a st.fresh = a' st.fresh`; a fresh query with fresh
      count `n` is the pending query. -/
theorem run_split {Out : Type} (a : ℕ → H256) (n : ℕ) (S : Strat (Bytes × (ℕ → P.X)) Out)
    (st : LazyState P) (hn : st.fresh ≤ n) :
    ((∀ a' : ℕ → H256, (∀ i < n, a' i = a i) → runStrat P toF a' S st = runStrat P toF a S st)
        ∧ (runStrat P toF a S st).2.fresh ≤ n)
      ∨ ∃ (st₀ : LazyState P) (b : Bytes) (qx : ℕ → P.X)
          (K : H256 → Strat (Bytes × (ℕ → P.X)) Out),
          Relation.ReflTransGen (AskStep P toF a) st st₀ ∧ st₀.cache.lookup b = none ∧
          st₀.fresh = n ∧
          ∀ a' : ℕ → H256, (∀ i < n, a' i = a i) →
            runStrat P toF a' S st = runStrat P toF a' (K (a' n)) (ask P toF a' st₀ b qx).2 := by
  -- Strategy: induction on `S`, generalising the state. At a query: if it is fresh with fresh
  -- count `n`, it is the pending query (second case, `st₀ = st`). Otherwise the call reads no
  -- answer at or above `n` (`hag`), so it is the same for every `a'`, and the induction
  -- hypothesis at the continuation gives either case, with one more call in front.
  induction S generalizing st with
  | done o => exact Or.inl ⟨fun a' _ => rfl, hn⟩
  | query q k ih =>
    obtain ⟨b, qx⟩ := q
    by_cases hp : st.cache.lookup b = none ∧ st.fresh = n
    · refine Or.inr ⟨st, b, qx, k, .refl, hp.1, hp.2, fun a' _ => ?_⟩
      have h1 : (ask P toF a' st b qx).1 = a' n := by
        rw [ask_of_lookup_none P toF a' st b qx hp.1, hp.2]
      simp only [runStrat]
      rw [h1]
    · have hag : ∀ a' : ℕ → H256, (∀ i < n, a' i = a i) →
          ask P toF a' st b qx = ask P toF a st b qx := by
        intro a' ha'
        cases hc : st.cache.lookup b with
        | some h =>
          rw [ask_of_lookup_some P toF a' st b qx hc, ask_of_lookup_some P toF a st b qx hc]
        | none =>
          have hlt : st.fresh < n := by
            rcases Nat.lt_or_eq_of_le hn with h | h
            · exact h
            · exact absurd ⟨hc, h⟩ hp
          rw [ask_of_lookup_none P toF a' st b qx hc, ask_of_lookup_none P toF a st b qx hc,
            ha' _ hlt]
      have hfr : (ask P toF a st b qx).2.fresh ≤ n := by
        cases hc : st.cache.lookup b with
        | some h => rw [ask_of_lookup_some P toF a st b qx hc]; exact hn
        | none =>
          rw [ask_of_lookup_none P toF a st b qx hc]
          have : st.fresh ≠ n := fun h => hp ⟨hc, h⟩
          dsimp only; omega
      rcases ih (ask P toF a st b qx).1 (ask P toF a st b qx).2 hfr with
        ⟨hL1, hL2⟩ | ⟨st₀, b₀, qx₀, K, hR, hc0, hf0, hK⟩
      · refine Or.inl ⟨fun a' ha' => ?_, by simpa only [runStrat] using hL2⟩
        simp only [runStrat]
        rw [hag a' ha']
        exact hL1 a' ha'
      · refine Or.inr ⟨st₀, b₀, qx₀, K, .head ⟨b, qx, rfl⟩ hR, hc0, hf0, fun a' ha' => ?_⟩
        simp only [runStrat]
        rw [hag a' ha']
        exact hK a' ha'

/-- **Extending a table commutes with an update.**
    * In words: changing coordinate `t` of a table and then extending by `0` is extending and then
      changing coordinate `t`.
    * Hypotheses: none.
    * Does not say: anything else.
    * Proof: `funext`; unfold `ext`, `Function.update`; split on `n < T` and `n = t`. -/
theorem ext_update {T : ℕ} (a : Fin T → H256) (t : Fin T) (x : H256) :
    ext (Function.update a t x) = Function.update (ext a) (t : ℕ) x := by
  -- Strategy: pointwise; at `t` both sides are `x`, elsewhere both are `ext a n`.
  funext n
  by_cases hnt : n = t
  · subst hnt; simp [ext]
  · rw [Function.update_of_ne hnt]
    unfold ext
    by_cases hn : n < T
    · rw [dif_pos hn, dif_pos hn, Function.update_of_ne]
      intro h; exact hnt (by rw [← h])
    · rw [dif_neg hn, dif_neg hn]

/-- **One fresh index is hit by at most `dmax · mult` answers.**
    * In words: with every other answer fixed, at most `dmax · mult` values of answer `t` put `t`
      in the hit list of a run from the empty state.
    * Hypotheses: `hb`, every bad set has at most `dmax` elements; `hf`, every fibre of `toF` has
      at most `mult` digests.
    * Does not say: which round is hit.
    * Proof: `run_split` at `n = t` with base `a`. In the first case no `a'` draws answer `t`, so
      `t` is in no hit list (`Tidy`). In the second, the hit at `t` is decided by the pending ask:
      `toF x` lies in the bad set of `infoOf st₀.tbl b qx`, fixed before `x`; later hits are at
      least `t + 1` (`reach_extends`); `AtMost.preimage` with `hb`, `hf` counts the `x`. -/
theorem hit_fibre_le {Out : Type} {dmax mult : ℕ}
    (hb : ∀ j s ms es ch, AtMost (P.bad j s ms es ch) dmax)
    (hf : ∀ c : F, AtMost {h : H256 | toF h = c} mult)
    (S : Strat (Bytes × (ℕ → P.X)) Out) (a : ℕ → H256) (t : ℕ) :
    (Finset.univ.filter (fun x : H256 =>
        t ∈ (runStrat P toF (Function.update a t x) S {}).2.hits)).card ≤ dmax * mult := by
  -- Strategy: `run_split` at `t`; no pending fresh query at `t` means no hit at `t` (`Tidy`);
  -- otherwise the hit is decided at the pending ask, by the bad set fixed in `st₀`, and later hits
  -- are at least `t + 1` (`reach_extends`). The set `B` of those answers is counted by
  -- `AtMost.preimage`.
  have hag : ∀ x : H256, ∀ i < t, Function.update a t x i = a i :=
    fun x i hi => Function.update_of_ne (by omega) _ _
  rcases run_split P toF a t S {} (Nat.zero_le _) with ⟨hL1, hL2⟩ |
      ⟨st₀, b, qx, K, hR, hc, hf0, hK⟩
  · have hempty : (Finset.univ.filter (fun x : H256 =>
        t ∈ (runStrat P toF (Function.update a t x) S {}).2.hits)) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [hL1 _ (hag x)]
      intro hmem
      have := (tidy_reach P toF (runStrat_reach P toF a S {}) (tidy_empty P)).2 t hmem
      omega
    rw [hempty]; simp
  · let B : Set H256 := {x | ∃ i, infoOf P toF st₀.tbl b qx = some i ∧
      toF x ∈ P.bad i.j i.s i.ms i.es i.chs}
    have hsub : ∀ x, t ∈ (runStrat P toF (Function.update a t x) S {}).2.hits → x ∈ B := by
      intro x hx
      rw [hK _ (hag x)] at hx
      have htidy0 : Tidy P st₀ := tidy_reach P toF hR (tidy_empty P)
      obtain ⟨-, -, l, hl, hlge⟩ := reach_extends P toF
        (runStrat_reach P toF (Function.update a t x) (K (Function.update a t x t))
          (ask P toF (Function.update a t x) st₀ b qx).2)
      rw [hl] at hx
      rw [ask_of_lookup_none P toF _ st₀ b qx hc] at hx hlge
      simp only [hf0, Function.update_self] at hx hlge
      rcases List.mem_append.1 hx with hx | hx
      · split_ifs at hx with hhit
        · exact hhit
        · exact absurd (htidy0.2 t hx) (by omega)
      · have := hlge t hx; omega
    have hB : AtMost B (dmax * mult) := by
      cases hi : infoOf P toF st₀.tbl b qx with
      | none =>
        have : B = ∅ := by ext x; simp [B, hi]
        rw [this]; exact atMost_empty _
      | some i =>
        have : B = toF ⁻¹' (P.bad i.j i.s i.ms i.es i.chs) := by ext x; simp [B, hi]
        rw [this]
        exact (hb _ _ _ _ _).preimage toF (fun c _ => hf c)
    rw [atMost_iff_card_filter] at hB
    refine (Finset.card_le_card ?_).trans hB
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hsub x hx

/-- **The first `j` recorded queries do not depend on answer `j`.**
    * In words: changing answer `j` does not change the first `j` fresh queries of a run from the
      empty state.
    * Hypotheses: none.
    * Does not say: anything about later queries.
    * Proof: `run_split` at `n = j`; in the first case the runs are equal; in the second both
      `freshQ` lists start with `st₀.freshQ`, of length `j` (`Tidy`, `reach_extends`). -/
theorem freshQ_take_update {Out : Type} (S : Strat (Bytes × (ℕ → P.X)) Out) (a : ℕ → H256)
    (j : ℕ) (x x' : H256) :
    ((runStrat P toF (Function.update a j x) S {}).2.freshQ).take j
      = ((runStrat P toF (Function.update a j x') S {}).2.freshQ).take j := by
  -- Strategy: `run_split` at `j`; in the second case both lists start with `st₀.freshQ`, which
  -- has `j` entries.
  have hag : ∀ x : H256, ∀ i < j, Function.update a j x i = a i :=
    fun x i hi => Function.update_of_ne (by omega) _ _
  rcases run_split P toF a j S {} (Nat.zero_le _) with ⟨hL1, -⟩ |
      ⟨st₀, b, qx, K, hR, hc, hf0, hK⟩
  · rw [hL1 _ (hag x), hL1 _ (hag x')]
  · have key : ∀ y : H256, ((runStrat P toF (Function.update a j y) S {}).2.freshQ).take j
        = st₀.freshQ := by
      intro y
      rw [hK _ (hag y)]
      obtain ⟨-, ⟨l, hl⟩, -⟩ := reach_extends P toF
        (runStrat_reach P toF (Function.update a j y) (K (Function.update a j y j))
          (ask P toF (Function.update a j y) st₀ b qx).2)
      rw [hl, ask_of_lookup_none P toF _ st₀ b qx hc]
      dsimp only
      rw [List.append_assoc]
      exact List.take_left' ((tidy_reach P toF hR (tidy_empty P)).1.trans hf0)
    rw [key, key]

/-- The chain-collision event charged to coordinate `j`: answer `j` repeats an earlier answer,
    encodes to `init`, or prefixes an earlier fresh query. -/
def CollAt {T : ℕ} (a : Fin T → H256) (o : Outcome P) (j : Fin T) : Prop :=
  (∃ i : Fin T, i < j ∧ a i = a j) ∨ wordToBytesBE (a j) = P.init ∨
    ∃ (i : ℕ) (hi : i < o.st.freshQ.length), i < j ∧
      ∃ rest, o.st.freshQ[i] = wordToBytesBE (a j) ++ rest

/-- **A chain collision is charged to some coordinate.**
    * In words: `Coll` holds only if `CollAt` holds at some coordinate.
    * Hypotheses: none.
    * Does not say: that the coordinate is unique.
    * Proof: the larger index of each disjunct of `Coll`; `ext a j = a ⟨j, _⟩` for `j < T`. -/
theorem exists_collAt_of_coll {T : ℕ} (a : Fin T → H256) (o : Outcome P) (h : Coll P a o) :
    ∃ j, CollAt P a o j := by
  -- Strategy: each disjunct of `Coll`, charged to its larger index.
  rcases h with ⟨i, j, hij, h⟩ | ⟨i, h⟩ | ⟨i, j, hi, hij, hjT, rest, h⟩
  · exact ⟨j, Or.inl ⟨i, hij, h⟩⟩
  · exact ⟨i, Or.inr (Or.inl h)⟩
  · refine ⟨⟨j, hjT⟩, Or.inr (Or.inr ⟨i, hi, hij, rest, ?_⟩)⟩
    simpa [ext, hjT] using h

/-- **Coordinate `j` is charged by at most `2j + 1` values.**
    * In words: with every other answer fixed, at most `2j + 1` values of answer `j` make
      `CollAt` hold at `j`: `j` earlier answers, one preimage of `init`, and one value per
      earlier fresh query (its first 32 bytes).
    * Hypotheses: none.
    * Does not say: anything about the adversary.
    * Proof: the three sets of values; the third uses `freshQ_take_update` (the earlier queries do
      not move with `x`), `outcome_st`, `ext_update`, `size_wordToBytesBE`,
      `wordToBytesBE_injective`, `append_cancel_of_size`. -/
theorem collAt_fibre_le (A : Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) {T : ℕ}
    (a : Fin T → H256) (j : Fin T) :
    (Finset.univ.filter (fun x : H256 => CollAt P (Function.update a j x)
        (outcome P toF A (Function.update a j x)) j)).card ≤ 2 * (j : ℕ) + 1 := by
  -- Strategy: the earlier fresh queries form a list `L0` that does not depend on `x`
  -- (`freshQ_take_update`); the values of `x` lie in `S1` (earlier answers, `≤ j`), `S2`
  -- (preimages of `init`, `≤ 1`) or `S3` (first 32 bytes of an earlier query, `≤ 1` each).
  obtain ⟨L0, hfq⟩ : ∃ L0 : List Bytes, ∀ x : H256,
      ((outcome P toF A (Function.update a j x)).st.freshQ).take j = L0 := by
    refine ⟨((runStrat P toF (Function.update (ext a) j (a j)) (fullStrat P toF A) {}).2.freshQ).take j,
      fun x => ?_⟩
    rw [outcome_st, ext_update]
    exact freshQ_take_update P toF _ (ext a) j x (a j)
  let S1 : Finset H256 := (Finset.range j).image (ext a)
  let S2 : Finset H256 := Finset.univ.filter (fun x => wordToBytesBE x = P.init)
  let S3 : Finset H256 := (Finset.range j).biUnion (fun i => Finset.univ.filter
    (fun x => ∃ rest, L0[i]? = some (wordToBytesBE x ++ rest)))
  have hsub : Finset.univ.filter (fun x : H256 => CollAt P (Function.update a j x)
        (outcome P toF A (Function.update a j x)) j) ⊆ S1 ∪ S2 ∪ S3 := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, CollAt, Function.update_self] at hx
    rcases hx with ⟨i, hij, h⟩ | h | ⟨i, hi, hij, rest, h⟩
    · rw [Function.update_of_ne (ne_of_lt hij)] at h
      refine Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hij, ?_⟩))
      simp [ext, h]
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [S2, h]))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hij, ?_⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨rest, ?_⟩
      rw [← hfq x, List.getElem?_take, ite_cond_eq_true _ _ (eq_true hij), List.getElem?_eq_getElem hi, h]
  have h1 : S1.card ≤ j := (Finset.card_image_le).trans (by simp)
  have h2 : S2.card ≤ 1 := by
    refine Finset.card_le_one.2 (fun x hx y hy => ?_)
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact wordToBytesBE_injective (hx.trans hy.symm)
  have h3 : S3.card ≤ j := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 1) (fun i _ => ?_)).trans (by simp)
    refine Finset.card_le_one.2 (fun x hx y hy => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    obtain ⟨r, hr⟩ := hx
    obtain ⟨r', hr'⟩ := hy
    rw [hr] at hr'
    have := append_cancel_of_size (by rw [size_wordToBytesBE, size_wordToBytesBE])
      (Option.some.inj hr')
    exact wordToBytesBE_injective this.1
  calc _ ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card + S3.card :=
        (Finset.card_union_le _ _).trans (by gcongr; exact Finset.card_union_le _ _)
    _ ≤ 2 * (j : ℕ) + 1 := by omega

/-- **Every hit is below `T`.**
    * In words: a run of an adversary with at most `Q` queries, followed by the chain, records
      hits only at fresh indices below `Q + k`.
    * Hypotheses: `hQ`.
    * Does not say: anything about which hit.
    * Proof: `outcome_st`, `Tidy` of the final state, `fresh_runStrat_le`, `fullStrat_bounded`. -/
theorem hits_lt (A : Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) {Q : ℕ}
    (hQ : A.Bounded Q) (a : Fin (Q + P.k) → H256) :
    ∀ t ∈ (outcome P toF A a).st.hits, t < Q + P.k := by
  -- Strategy: every hit is below the final fresh count, which is at most `Q + k`.
  intro t ht
  rw [outcome_st] at ht
  have h1 := (tidy_reach P toF (runStrat_reach P toF (ext a) (fullStrat P toF A) {})
    (tidy_empty P)).2 t ht
  have h2 := fresh_runStrat_le P toF (ext a) (fullStrat_bounded P toF hQ) {}
  simp only at h2
  omega

/-- The invariant of the analysis along a run with answers `a`: tidy; every cached answer is a
    drawn answer `a t` whose query is `freshQ[t]`; every logged query is cached; the table's keys
    are drawn answers, in order. -/
def Inv (a : ℕ → H256) (st : LazyState P) : Prop :=
  Tidy P st ∧
    (∀ b h, st.cache.lookup b = some h → ∃ t < st.fresh, h = a t ∧ st.freshQ[t]? = some b) ∧
    (∀ e ∈ st.log, st.cache.lookup e.1 ≠ none) ∧
    (st.tbl.map Prod.fst).Sublist ((List.range st.fresh).map a)

/-- **The empty state satisfies the invariant.** Proof: every list is empty. -/
theorem inv_empty (a : ℕ → H256) : Inv P a ({} : LazyState P) := by
  -- Every clause is about an empty list.
  refine ⟨tidy_empty P, ?_, ?_, ?_⟩ <;> simp

/-- **One oracle call keeps the invariant.**
    * In words: a call from a state with the invariant reaches a state with it.
    * Hypotheses: `hs`.
    * Does not say: anything else.
    * Proof: the two branches of `ask`; a fresh call appends `(b, a fresh)` to the cache, `b` to
      `freshQ` at index `fresh`, and at most the key `a fresh` to the table. -/
theorem inv_ask (a : ℕ → H256) {st : LazyState P} (b : Bytes) (qx : ℕ → P.X) (hs : Inv P a st) :
    Inv P a (ask P toF a st b qx).2 := by
  -- Strategy: case on the cache; for a fresh call, `List.lookup_append` splits each lookup.
  obtain ⟨ht, h2, h3, h4⟩ := hs
  refine ⟨tidy_ask P toF a b qx ht, ?_⟩
  cases hc : st.cache.lookup b with
  | some h0 =>
    rw [ask_of_lookup_some P toF a st b qx hc]
    refine ⟨h2, fun e he => ?_, h4⟩
    rcases List.mem_append.1 he with he | he
    · exact h3 e he
    · simp only [List.mem_singleton] at he; subst he; simp [hc]
  | none =>
    rw [ask_of_lookup_none P toF a st b qx hc]
    dsimp only
    refine ⟨fun b' h hl => ?_, fun e he => ?_, ?_⟩
    · rw [List.lookup_append] at hl
      cases hl' : st.cache.lookup b' with
      | some h1 =>
        rw [hl', Option.some_or] at hl
        obtain ⟨t, htl, rfl, hq⟩ := h2 b' h1 hl'
        cases hl
        refine ⟨t, by omega, rfl, ?_⟩
        rw [List.getElem?_append_left (by rw [ht.1]; exact htl)]; exact hq
      | none =>
        rw [hl', Option.none_or] at hl
        simp only [List.lookup_cons, List.lookup_nil] at hl
        split at hl
        · rename_i hbb
          cases hl
          have : b' = b := by simpa using hbb
          subst this
          refine ⟨st.fresh, by omega, rfl, ?_⟩
          rw [List.getElem?_append_right (by rw [ht.1]), ht.1, Nat.sub_self]; rfl
        · cases hl
    · rw [List.lookup_append]
      rcases List.mem_append.1 he with he | he
      · cases hl : st.cache.lookup e.1 with
        | some _ => simp
        | none => exact absurd hl (h3 e he)
      · simp only [List.mem_singleton] at he; subst he; simp [hc]
    · rw [List.map_append, List.range_succ, List.map_append]
      refine h4.append ?_
      cases infoOf P toF st.tbl b qx <;> simp

/-- **The invariant holds along oracle calls.** Proof: induction on the calls; `inv_ask`. -/
theorem inv_reach {a : ℕ → H256} {st st' : LazyState P}
    (h : Relation.ReflTransGen (AskStep P toF a) st st') (hs : Inv P a st) : Inv P a st' := by
  -- Strategy: induction on the calls.
  induction h with
  | refl => exact hs
  | tail _ hstep ih =>
    obtain ⟨b, qx, rfl⟩ := hstep
    exact inv_ask P toF a b qx ih

/-- **One oracle call grows the table and the log, and keeps cached answers.**
    * Hypotheses: none.
    * Does not say: anything about the answer.
    * Proof: the two branches of `ask`; `List.lookup_append`. -/
theorem ask_grow (a : ℕ → H256) (st : LazyState P) (b : Bytes) (qx : ℕ → P.X) :
    (∃ l, (ask P toF a st b qx).2.tbl = st.tbl ++ l) ∧
      (ask P toF a st b qx).2.log = st.log ++ [(b, qx)] ∧
      ∀ b' h, st.cache.lookup b' = some h → (ask P toF a st b qx).2.cache.lookup b' = some h := by
  -- Strategy: case on the cache.
  cases hc : st.cache.lookup b with
  | some h0 =>
    rw [ask_of_lookup_some P toF a st b qx hc]
    exact ⟨⟨[], by simp⟩, rfl, fun _ _ h => h⟩
  | none =>
    rw [ask_of_lookup_none P toF a st b qx hc]
    exact ⟨⟨_, rfl⟩, rfl, fun b' h hl => by rw [List.lookup_append, hl, Option.some_or]⟩

/-- **Along oracle calls the table and the log grow at the end, and cached answers stay.**
    * Hypotheses: `h`.
    * Does not say: anything else.
    * Proof: induction on the calls; `ask_grow`. -/
theorem reach_grow {a : ℕ → H256} {st st' : LazyState P}
    (h : Relation.ReflTransGen (AskStep P toF a) st st') :
    (∃ l, st'.tbl = st.tbl ++ l) ∧ (∃ l, st'.log = st.log ++ l) ∧
      ∀ b h, st.cache.lookup b = some h → st'.cache.lookup b = some h := by
  -- Strategy: induction on the calls, concatenating the lists.
  induction h with
  | refl => exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩, fun _ _ h => h⟩
  | tail _ hstep ih =>
    obtain ⟨b, qx, rfl⟩ := hstep
    obtain ⟨⟨l1, h1⟩, ⟨l2, h2⟩, h3⟩ := ih
    obtain ⟨⟨l4, h4⟩, h5, h6⟩ := ask_grow P toF a _ b qx
    exact ⟨⟨l1 ++ l4, by rw [h4, h1, List.append_assoc]⟩,
      ⟨l2 ++ [(b, qx)], by rw [h5, h2, List.append_assoc]⟩, fun b' h hl => h6 b' h (h3 b' h hl)⟩

/-- **After a call, its query is cached with its answer.** Proof: the two branches of `ask`. -/
theorem ask_lookup_self (a : ℕ → H256) (st : LazyState P) (b : Bytes) (qx : ℕ → P.X) :
    (ask P toF a st b qx).2.cache.lookup b = some (ask P toF a st b qx).1 := by
  -- Strategy: case on the cache; a fresh entry is found after a failed lookup.
  cases hc : st.cache.lookup b with
  | some h0 => rw [ask_of_lookup_some P toF a st b qx hc]; exact hc
  | none =>
    rw [ask_of_lookup_none P toF a st b qx hc]
    simp [List.lookup_append, hc]

/-- **The verifier's chain, entry by entry.**
    * In words: the chain on messages `l` appends one log entry per message, with the message's
      final explanation; entry `i` is cached with some answer `h`, challenge `i` is `toF h`, and
      entry `i + 1` is the query of round `j + i + 1` with state `wordToBytesBE h`. Entry `0` is
      the query of round `j` with state `pre`.
    * Hypotheses: none.
    * Does not say: whether the answers are fresh.
    * Proof: induction on `l`; `ask_lookup_self` and `reach_grow` keep the first answer cached
      through the rest of the chain. -/
theorem chain_struct (a : ℕ → H256) (s : P.S) (l : List (P.M × P.X)) :
    ∀ (j : ℕ) (pre : Bytes) (st : LazyState P),
      ∃ LV : List (Bytes × (ℕ → P.X)),
        (chainLazy P toF a s j pre l st).2.log = st.log ++ LV ∧ LV.length = l.length ∧
        (chainLazy P toF a s j pre l st).1.length = l.length ∧
        ∀ (i : ℕ) (hi : i < l.length), ∃ q h, LV[i]? = some (q, fun _ => l[i].2) ∧
          (chainLazy P toF a s j pre l st).2.cache.lookup q = some h ∧
          (chainLazy P toF a s j pre l st).1[i]? = some (toF h) ∧
          (i = 0 → q = P.query j pre s l[i].1) ∧
          ∀ (hi' : i + 1 < l.length),
            (LV[i + 1]?).map Prod.fst = some (P.query (j + i + 1) (wordToBytesBE h) s l[i + 1].1) := by
  -- Strategy: induction on `l`, for every round, state and oracle state.
  induction l with
  | nil => intro j pre st; exact ⟨[], by simp [chainLazy], rfl, rfl, fun i hi => by simp at hi⟩
  | cons me rest ih =>
    intro j pre st
    obtain ⟨m, e⟩ := me
    set r := ask P toF a st (P.query j pre s m) (fun _ => e) with hr
    obtain ⟨LV, hlog, hlen, hclen, hent⟩ := ih (j + 1) (wordToBytesBE r.1) r.2
    have hc : chainLazy P toF a s j pre ((m, e) :: rest) st
        = (toF r.1 :: (chainLazy P toF a s (j + 1) (wordToBytesBE r.1) rest r.2).1,
           (chainLazy P toF a s (j + 1) (wordToBytesBE r.1) rest r.2).2) := rfl
    have hreach := runStrat_reach P toF a (chainStrat P toF s (j + 1) (wordToBytesBE r.1) rest) r.2
    rw [← chainLazy_eq_runStrat] at hreach
    have hlook := (reach_grow P toF hreach).2.2 _ _ (ask_lookup_self P toF a st _ _)
    refine ⟨(P.query j pre s m, fun _ => e) :: LV, ?_, by simp [hlen], by simp [hc, hclen], ?_⟩
    · rw [hc, hlog, (ask_grow P toF a st _ _).2.1]; simp
    · intro i hi
      cases i with
      | zero =>
        refine ⟨P.query j pre s m, r.1, rfl, by rw [hc]; exact hlook, by rw [hc]; rfl,
          fun _ => rfl, fun hi' => ?_⟩
        obtain ⟨q', h', hq', -, -, h0, -⟩ := hent 0 (by simpa using hi')
        simp only [List.getElem?_cons_succ, hq', Option.map_some, h0 rfl]
        rfl
      | succ i =>
        obtain ⟨q, h, hq, hl, hch, -, hnext⟩ := hent i (by simpa using hi)
        refine ⟨q, h, by simpa using hq, by rw [hc]; exact hl, by rw [hc]; simpa using hch,
          fun h0 => absurd h0 (Nat.succ_ne_zero _), fun hi' => ?_⟩
        rw [List.getElem?_cons_succ, hnext (by simpa using hi')]
        simp only [List.getElem_cons_succ]
        congr 2
        omega

/-- The answer the verifier's query `j` received: its cached answer in the final state. -/
noncomputable def vAns (o : Outcome P) (j : ℕ) : H256 :=
  (o.st.cache.lookup (vQuery P o j)).getD 0

/-- **The fields of an outcome.** Proof: unfold `outcome`. -/
theorem outcome_eq (A : Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) {T : ℕ}
    (a : Fin T → H256) :
    outcome P toF A a =
      ⟨(runStrat P toF (ext a) A {}).1.1, (runStrat P toF (ext a) A {}).1.2.1,
        (runStrat P toF (ext a) A {}).1.2.2,
        (chainLazy P toF (ext a) (runStrat P toF (ext a) A {}).1.1 0 ByteArray.empty
          (((runStrat P toF (ext a) A {}).1.2.1.zip (runStrat P toF (ext a) A {}).1.2.2).take P.k)
          (runStrat P toF (ext a) A {}).2).1,
        (runStrat P toF (ext a) A {}).2.log.length,
        (chainLazy P toF (ext a) (runStrat P toF (ext a) A {}).1.1 0 ByteArray.empty
          (((runStrat P toF (ext a) A {}).1.2.1.zip (runStrat P toF (ext a) A {}).1.2.2).take P.k)
          (runStrat P toF (ext a) A {}).2).2⟩ := by
  -- Strategy: destructure the adversary's output.
  unfold outcome
  rcases runStrat P toF (ext a) A {} with ⟨⟨s, ms, es⟩, st⟩
  rfl

/-- **The verifier's part of a well-formed outcome.**
    * In words: when the adversary outputs `k + 1` messages and explanations, the verifier makes
      `k` queries after the adversary's; query `j` is logged with the final explanation `es[j]`,
      is cached with answer `vAns o j`, gives challenge `toF (vAns o j)`, and is the query of round
      `j` with state empty (`j = 0`) or the previous answer's 32 bytes.
    * Hypotheses: `hms`, `hes`, the lengths.
    * Does not say: whether the answers are fresh, nor who asked first.
    * Proof: `outcome_eq`, then `chain_struct` on `(ms.zip es).take k`. -/
theorem win_chain (A : Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) {T : ℕ}
    (a : Fin T → H256) (hms : (outcome P toF A a).ms.length = P.k + 1)
    (hes : (outcome P toF A a).es.length = P.k + 1) :
    ((outcome P toF A a).st.log.drop (outcome P toF A a).nAdv).length = P.k ∧
      (outcome P toF A a).ch.length = P.k ∧
      ∀ j < P.k, ∃ m e, (outcome P toF A a).ms[j]? = some m ∧
          (outcome P toF A a).es[j]? = some e ∧
          ((outcome P toF A a).st.log.drop (outcome P toF A a).nAdv)[j]? =
            some (vQuery P (outcome P toF A a) j, fun _ => e) ∧
          (outcome P toF A a).st.cache.lookup (vQuery P (outcome P toF A a) j) =
            some (vAns P (outcome P toF A a) j) ∧
          (outcome P toF A a).ch[j]? = some (toF (vAns P (outcome P toF A a) j)) ∧
          vQuery P (outcome P toF A a) j =
            P.query j (if j = 0 then ByteArray.empty
              else wordToBytesBE (vAns P (outcome P toF A a) (j - 1)))
              (outcome P toF A a).s m := by
  -- Strategy: name the adversary's run, apply `chain_struct`, and read each field.
  rw [outcome_eq] at hms hes ⊢
  simp only [vAns, vQuery] at *
  set r := runStrat P toF (ext a) A {}
  set l := (r.1.2.1.zip r.1.2.2).take P.k with hl
  have hll : l.length = P.k := by simp [hl, List.length_zip, hms, hes]
  have hli : ∀ i (hi : i < P.k), l[i]? = some (r.1.2.1[i]'(by omega), r.1.2.2[i]'(by omega)) := by
    intro i hi; simp [hl, hi, List.getElem?_zip_eq_some, List.getElem?_eq_getElem (h := (by omega : i < r.1.2.1.length)), List.getElem?_eq_getElem (h := (by omega : i < r.1.2.2.length))]
  obtain ⟨LV, hlog, hlen, hclen, hent⟩ := chain_struct P toF (ext a) r.1.1 l 0 ByteArray.empty r.2
  have hdrop : (chainLazy P toF (ext a) r.1.1 0 ByteArray.empty l r.2).2.log.drop r.2.log.length
      = LV := by rw [hlog]; exact List.drop_left' rfl
  rw [hdrop]
  refine ⟨by omega, by omega, fun j hj => ?_⟩
  obtain ⟨q, h, hq, hlk, hch, h0, -⟩ := hent j (by omega)
  have hvq : (LV.map Prod.fst).getD j ByteArray.empty = q := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, hq]
  have hlj : l[j]'(by omega) = (r.1.2.1[j]'(by omega), r.1.2.2[j]'(by omega)) := by
    have := hli j hj; rw [List.getElem?_eq_getElem (by omega)] at this; exact Option.some.inj this
  refine ⟨r.1.2.1[j]'(by omega), r.1.2.2[j]'(by omega), List.getElem?_eq_getElem _,
    List.getElem?_eq_getElem _, ?_, ?_, ?_, ?_⟩
  · rw [hq, hvq, hlj]
  · rw [hvq, hlk]; rfl
  · rw [hvq, hlk]; simpa using hch
  · rw [hvq]
    cases j with
    | zero => rw [h0 rfl, hlj]; rfl
    | succ j =>
      obtain ⟨q', h', hq', hlk', -, -, hnext⟩ := hent j (by omega)
      have hvq' : (LV.map Prod.fst).getD j ByteArray.empty = q' := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, hq']
      have := hnext (by omega)
      rw [hq] at this
      simp only [Option.map_some, Option.some.injEq] at this
      rw [this, hlj]
      simp only [Nat.add_sub_cancel, hvq', hlk', Option.getD_some, Nat.succ_ne_zero, ite_false]
      congr 1
      omega

/-- A decomposition of the run of `S` from the empty state at fresh index `n`: the run reaches
    `st₀` with `n` answers drawn and the fresh query `b` pending, then continues with `K`. -/
def DecompAt {Out : Type} (a : ℕ → H256) (S : Strat (Bytes × (ℕ → P.X)) Out) (n : ℕ)
    (st₀ : LazyState P) (b : Bytes) (qx : ℕ → P.X)
    (K : H256 → Strat (Bytes × (ℕ → P.X)) Out) : Prop :=
  Relation.ReflTransGen (AskStep P toF a) {} st₀ ∧ st₀.cache.lookup b = none ∧ st₀.fresh = n ∧
    runStrat P toF a S {} = runStrat P toF a (K (a n)) (ask P toF a st₀ b qx).2

/-- **Every drawn index after a reached state has a decomposition.**
    * In words: if the run of `S` passes through `st₁` and then runs `S'`, every fresh index `n`
      at least `st₁.fresh` and below the final fresh count is drawn at a pending query reached
      from `st₁`.
    * Hypotheses: `hreach`, `heq`, the run passes through `st₁`; `h1`, `h2`, the range of `n`.
    * Does not say: that the decomposition is unique.
    * Proof: `run_split` from `st₁` with `a' = a`; its first case contradicts `h2`. -/
theorem decomp_of_run {Out : Type} (a : ℕ → H256) (S S' : Strat (Bytes × (ℕ → P.X)) Out)
    (st₁ : LazyState P) (hreach : Relation.ReflTransGen (AskStep P toF a) {} st₁)
    (heq : runStrat P toF a S {} = runStrat P toF a S' st₁) (n : ℕ) (h1 : st₁.fresh ≤ n)
    (h2 : n < (runStrat P toF a S {}).2.fresh) :
    ∃ st₀ b qx K, DecompAt P toF a S n st₀ b qx K ∧
      Relation.ReflTransGen (AskStep P toF a) st₁ st₀ := by
  -- Strategy: `run_split` at `n` from `st₁`.
  rcases run_split P toF a n S' st₁ h1 with ⟨-, hL⟩ | ⟨st₀, b, qx, K, hR, hc, hf, hK⟩
  · rw [heq] at h2; omega
  · exact ⟨st₀, b, qx, K, ⟨hreach.trans hR, hc, hf, heq.trans (hK a (fun _ _ => rfl))⟩, hR⟩

/-- **What a decomposition fixes in the final state.**
    * In words: at a decomposition at `n`, the final `freshQ[n]` is the pending query `b`; the
      first logged explanation of `b` is the pending `qx`; `n` is a hit exactly when `a n` falls in
      the bad set of the info `infoOf st₀.tbl b qx`; that info, if any, is in the table of the
      state right after the call.
    * Hypotheses: `hd`.
    * Does not say: what the info is (`chain_info`).
    * Proof: the state after the pending call extends `st₀` by one entry in each list
      (`ask_of_lookup_none`), and the final state extends that one (`reach_extends`,
      `reach_grow`); `st₀` has `n` recorded queries (`Tidy`), all its hits are below `n`, and no
      logged query equal to `b` (`Inv`, `b` is not cached). -/
theorem decomp_facts {Out : Type} {a : ℕ → H256} {S : Strat (Bytes × (ℕ → P.X)) Out} {n : ℕ}
    {st₀ : LazyState P} {b : Bytes} {qx : ℕ → P.X} {K : H256 → Strat (Bytes × (ℕ → P.X)) Out}
    (hd : DecompAt P toF a S n st₀ b qx K) :
    Relation.ReflTransGen (AskStep P toF a) (ask P toF a st₀ b qx).2 (runStrat P toF a S {}).2 ∧
      (runStrat P toF a S {}).2.freshQ[n]? = some b ∧
      firstExpl P (runStrat P toF a S {}).2.log b = some qx ∧
      (n ∈ (runStrat P toF a S {}).2.hits ↔ ∃ i, infoOf P toF st₀.tbl b qx = some i ∧
        toF (a n) ∈ P.bad i.j i.s i.ms i.es i.chs) ∧
      ∀ i, infoOf P toF st₀.tbl b qx = some i → (a n, i) ∈ (ask P toF a st₀ b qx).2.tbl := by
  -- Strategy: read each list of the state after the pending call, then extend to the final one.
  obtain ⟨hR, hc, hf, heq⟩ := hd
  have hafter : Relation.ReflTransGen (AskStep P toF a) (ask P toF a st₀ b qx).2
      (runStrat P toF a S {}).2 := by
    rw [heq]; exact runStrat_reach P toF a _ _
  have hI0 : Inv P a st₀ := inv_reach P toF hR (inv_empty P a)
  obtain ⟨-, ⟨lq, hq⟩, lh, hh, hhge⟩ := reach_extends P toF hafter
  obtain ⟨-, ⟨ll, hll⟩, -⟩ := reach_grow P toF hafter
  have hask := ask_of_lookup_none P toF a st₀ b qx hc
  refine ⟨hafter, ?_, ?_, ?_, ?_⟩
  · rw [hq, hask, List.append_assoc, List.getElem?_append_right (by rw [hI0.1.1, hf]),
      hI0.1.1, hf, Nat.sub_self]
    rfl
  · unfold firstExpl
    rw [hll, hask, List.append_assoc, List.find?_append]
    have hnone : st₀.log.find? (fun e => decide (e.1 = b)) = none := by
      rw [List.find?_eq_none]
      intro e he hpe
      have := hI0.2.2.1 e he
      rw [of_decide_eq_true hpe, hc] at this
      exact this rfl
    rw [hnone, Option.none_or]
    simp
  · rw [hh, hask, List.mem_append]
    dsimp only
    constructor
    · rintro (hm | hm)
      · split_ifs at hm with hhit
        · rcases List.mem_append.1 hm with hm | hm
          · exact absurd (hI0.1.2 n hm) (by omega)
          · rw [hf] at hhit; exact hhit
        · exact absurd (hI0.1.2 n hm) (by omega)
      · rw [hask] at hhge
        have := hhge n hm; dsimp only at this; omega
    · intro hhit
      left
      rw [← hf] at hhit
      rw [if_pos hhit]
      simp [hf]
  · intro i hi
    rw [hask]
    simp [hi, hf]

/-- **Different coordinates below `T` carry different answers off `Coll`.**
    * Hypotheses: `hc1`, the first disjunct of `Coll` fails.
    * Does not say: anything above `T`.
    * Proof: `ext a t = a ⟨t, _⟩`; trichotomy on `t`, `t'`. -/
theorem ext_inj {T : ℕ} {a : Fin T → H256} (hc1 : ¬ ∃ i j : Fin T, i < j ∧ a i = a j)
    {t t' : ℕ} (ht : t < T) (ht' : t' < T) (he : ext a t = ext a t') : t = t' := by
  -- Strategy: a strict order between `t` and `t'` would be a collision.
  simp only [ext, ht, ht', dite_true] at he
  rcases lt_trichotomy t t' with h | h | h
  · exact absurd ⟨⟨t, ht⟩, ⟨t', ht'⟩, h, he⟩ hc1
  · exact h
  · exact absurd ⟨⟨t', ht'⟩, ⟨t, ht⟩, h, he.symm⟩ hc1

/-- **Off `Coll`, a cached answer names its query.**
    * In words: two queries cached with the same answer are equal, when every drawn index is
      below `T` and no two answers below `T` collide.
    * Hypotheses: `hI`, the invariant; `hT`, the fresh count; `hc1`.
    * Does not say: anything about uncached queries.
    * Proof: both answers are `ext a t`, `ext a t'` with `freshQ[t] = b`, `freshQ[t'] = b'`
      (`Inv`); `ext_inj`. -/
theorem cache_inj {T : ℕ} {a : Fin T → H256} {st : LazyState P} (hI : Inv P (ext a) st)
    (hT : st.fresh ≤ T) (hc1 : ¬ ∃ i j : Fin T, i < j ∧ a i = a j) {b b' : Bytes} {h : H256}
    (hb : st.cache.lookup b = some h) (hb' : st.cache.lookup b' = some h) : b = b' := by
  -- Strategy: read both indices from the invariant.
  obtain ⟨t, ht, rfl, hq⟩ := hI.2.1 b _ hb
  obtain ⟨t', ht', he, hq'⟩ := hI.2.1 b' _ hb'
  have := ext_inj hc1 (by omega) (by omega) he
  subst this
  rw [hq] at hq'
  exact Option.some.inj hq'

/-- **The final state of an outcome keeps the invariant, with at most `Q + k` answers drawn.**
    * Hypotheses: `hQ`.
    * Does not say: anything else.
    * Proof: `outcome_st`, `inv_reach`, `fresh_runStrat_le`, `fullStrat_bounded`. -/
theorem outcome_inv (A : Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) {Q : ℕ}
    (hQ : A.Bounded Q) (a : Fin (Q + P.k) → H256) :
    Inv P (ext a) (outcome P toF A a).st ∧ (outcome P toF A a).st.fresh ≤ Q + P.k := by
  -- Strategy: the final state is the end of one run from the empty state.
  rw [outcome_st]
  refine ⟨inv_reach P toF (runStrat_reach P toF _ _ _) (inv_empty P _), ?_⟩
  have := fresh_runStrat_le P toF (ext a) (fullStrat_bounded P toF hQ) {}
  simpa using this

/-- **Off `Coll`, the verifier's queries are pairwise distinct.**
    * In words: on an outcome with `k + 1` messages, the verifier's queries of rounds `i < i' < k`
      differ, unless a chain collision occurred.
    * Hypotheses: `hL` (`init_prefix`, `init_size`), `hQ`, the lengths, `hC`.
    * Does not say: anything about the adversary's queries.
    * Proof: induction on `i`. Round `0` starts with `init`, round `i' ≥ 1` with an answer's 32
      bytes: equal would make an answer encode to `init`. Rounds `i + 1`, `i' + 1` start with the
      answers of rounds `i`, `i'`: equal answers name equal queries (`cache_inj`), and the
      induction hypothesis applies. -/
theorem vq_distinct {d : ℕ → ℕ} {D : ℕ} (hL : P.Laws d D)
    (A : Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) {Q : ℕ} (hQ : A.Bounded Q)
    (a : Fin (Q + P.k) → H256) (hms : (outcome P toF A a).ms.length = P.k + 1)
    (hes : (outcome P toF A a).es.length = P.k + 1) (hC : ¬ Coll P a (outcome P toF A a)) :
    ∀ i i', i < i' → i' < P.k →
      vQuery P (outcome P toF A a) i ≠ vQuery P (outcome P toF A a) i' := by
  -- Strategy: induction on `i`, for every `i'`.
  obtain ⟨-, -, hW⟩ := win_chain P toF A a hms hes
  obtain ⟨hI, hT⟩ := outcome_inv P toF A hQ a
  have hc1 : ¬ ∃ i j : Fin (Q + P.k), i < j ∧ a i = a j := fun h => hC (Or.inl h)
  intro i
  induction i with
  | zero =>
    intro i' hii' hi' heq
    obtain ⟨m0, -, -, -, -, -, -, hq0⟩ := hW 0 (by omega)
    obtain ⟨m', -, -, -, -, -, -, hq'⟩ := hW i' hi'
    obtain ⟨-, -, -, -, -, hlk, -, -⟩ := hW (i' - 1) (by omega)
    obtain ⟨t, ht, hext, -⟩ := hI.2.1 _ _ hlk
    obtain ⟨rest, hrest⟩ := hL.init_prefix (outcome P toF A a).s m0
    have h0 : vQuery P (outcome P toF A a) 0 = P.init ++ rest := by
      rw [hq0]; simp [ChainProtocol.query, hrest]
    have h1 : vQuery P (outcome P toF A a) i' =
        wordToBytesBE (vAns P (outcome P toF A a) (i' - 1)) ++ P.block i' (outcome P toF A a).s m' := by
      rw [hq']; simp [ChainProtocol.query, show i' ≠ 0 by omega]
    rw [h0, h1] at heq
    have hinit := (append_cancel_of_size (by rw [hL.init_size, size_wordToBytesBE]) heq).1
    rw [hext] at hinit
    exact hC (Or.inr (Or.inl ⟨⟨t, by omega⟩, by simpa [ext, show t < Q + P.k by omega] using hinit.symm⟩))
  | succ i ih =>
    intro i' hii' hi' heq
    obtain ⟨m, -, -, -, -, -, -, hq⟩ := hW (i + 1) (by omega)
    obtain ⟨m', -, -, -, -, -, -, hq'⟩ := hW i' hi'
    obtain ⟨-, -, -, -, -, hlk, -, -⟩ := hW i (by omega)
    obtain ⟨-, -, -, -, -, hlk', -, -⟩ := hW (i' - 1) (by omega)
    have h1 : vQuery P (outcome P toF A a) (i + 1) =
        wordToBytesBE (vAns P (outcome P toF A a) i) ++ P.block (i + 1) (outcome P toF A a).s m := by
      rw [hq]; simp [ChainProtocol.query]
    have h2 : vQuery P (outcome P toF A a) i' =
        wordToBytesBE (vAns P (outcome P toF A a) (i' - 1)) ++ P.block i' (outcome P toF A a).s m' := by
      rw [hq']; simp [ChainProtocol.query, show i' ≠ 0 by omega]
    rw [h1, h2] at heq
    have hans := wordToBytesBE_injective
      (append_cancel_of_size (by rw [size_wordToBytesBE, size_wordToBytesBE]) heq).1
    rw [hans] at hlk
    exact ih (i' - 1) (by omega) (by omega) (cache_inj P hI hT hc1 hlk hlk')

/-- **Every mismatch witness is genuine off `Coll`.**
    * In words: on an outcome with `k + 1` messages and no chain collision, the first logged
      explanation of the verifier's query `j < k` is valid for the message `ms[j]` whenever it
      differs from the final one: it was logged by the adversary, whose query explanations are
      valid (`QValid`), and not by the verifier, whose own entry carries `es[j]`.
    * Hypotheses: `hL`, `hQ`, the lengths, `hC`; `hqv`, the adversary's query explanations are
      valid under `τ`.
    * Does not say: anything about a round `j ≥ k` (excluded by `MismatchAt`, proposal C11).
    * Proof: split the log at `nAdv`. A first entry in the adversary's part gives the claim by
      `QValid` at round `j` with the state of `win_chain`. A first entry in the verifier's part is
      entry `i` with the same query, so `i = j` (`vq_distinct`) and its explanation is `es[j]`,
      contradicting the mismatch. -/
theorem mismatch_valid {d : ℕ → ℕ} {D : ℕ} (hL : P.Laws d D)
    (A : Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) {Q : ℕ} (hQ : A.Bounded Q)
    (a : Fin (Q + P.k) → H256) (τ : F) (hms : (outcome P toF A a).ms.length = P.k + 1)
    (hes : (outcome P toF A a).es.length = P.k + 1) (hC : ¬ Coll P a (outcome P toF A a))
    (hqv : ∀ e ∈ (outcome P toF A a).st.log.take (outcome P toF A a).nAdv, P.QValid τ e.1 e.2)
    (t : ℕ × P.M × P.X × (ℕ → P.X)) (ht : MismatchAt P (outcome P toF A a) t) :
    P.valid τ t.2.1 (t.2.2.2 t.1) := by
  -- Strategy: locate the first logged entry with the verifier's query `j`.
  obtain ⟨j, m, e, qx⟩ := t
  obtain ⟨hj, hm, he, hfe, hne⟩ := ht
  dsimp only at hj hm he hfe hne ⊢
  obtain ⟨hLV, -, hW⟩ := win_chain P toF A a hms hes
  obtain ⟨m', e', hm', he', hlv, -, -, hq⟩ := hW j hj
  rw [hm] at hm'; cases hm'
  rw [he] at he'; cases he'
  unfold firstExpl at hfe
  rw [← List.take_append_drop (outcome P toF A a).nAdv (outcome P toF A a).st.log,
    List.find?_append] at hfe
  cases hA : ((outcome P toF A a).st.log.take (outcome P toF A a).nAdv).find?
      (fun x => decide (x.1 = vQuery P (outcome P toF A a) j)) with
  | some x =>
    rw [hA, Option.some_or, Option.map_some, Option.some.injEq] at hfe
    have hx1 : x.1 = vQuery P (outcome P toF A a) j := by simpa using List.find?_some hA
    have hval := hqv x (List.mem_of_find?_eq_some hA) j
      (if j = 0 then ByteArray.empty else wordToBytesBE (vAns P (outcome P toF A a) (j - 1)))
      (outcome P toF A a).s m (by by_cases h0 : j = 0 <;> simp [h0, size_wordToBytesBE])
      (by rw [hx1, hq])
    rw [hfe] at hval
    exact hval
  | none =>
    exfalso
    rw [hA, Option.none_or] at hfe
    obtain ⟨x, hx, hxq⟩ := Option.map_eq_some_iff.1 hfe
    have hx1 : x.1 = vQuery P (outcome P toF A a) j := by simpa using List.find?_some hx
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hx)
    obtain ⟨-, ei, -, -, hlvi, -, -, -⟩ := hW i (by omega)
    rw [List.getElem?_eq_getElem hi, hxi, Option.some.injEq] at hlvi
    subst hlvi
    have hij : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hx1 (vq_distinct P toF hL A hQ a hms hes hC i j h hj)
      · exact h
      · exact absurd hx1.symm (vq_distinct P toF hL A hQ a hms hes hC j i h (by omega))
    subst hij
    have : ei = e := by
      rw [List.getElem?_eq_getElem hi, hxi, Option.some.injEq, Prod.mk.injEq] at hlv
      exact congrFun hlv.2 0
    subst this
    exact hne (by rw [← hxq])

/-- A list cut after a known entry: `l.take (n + 1) = l.take n ++ [x]` when `l[n]? = some x`. -/
theorem take_succ_of_getElem? {α : Type} {l : List α} {n : ℕ} {x : α} (h : l[n]? = some x) :
    l.take (n + 1) = l.take n ++ [x] := by
  -- `List.take_succ` and the entry.
  rw [List.take_succ, h]; rfl

/-- **The pending query of a verifier round, and its explanation.**
    * In words: off `Coll` and without a mismatch, if the verifier's query `j < k` was first drawn
      at fresh index `t` (and the run passes through `st₁` with `st₁.fresh ≤ t`), there is a
      decomposition at `t` reached from `st₁` whose pending query is that query and whose
      explanation reads round `j` as `es[j]`.
    * Hypotheses: `hNM`; `ht`, `hft`, `t` is the index; `hreach`, `heq`, `h1`.
    * Does not say: what the info is.
    * Proof: `decomp_of_run`; `decomp_facts` names the pending query (`freshQ[t]`) and its
      explanation (`firstExpl`); `¬ Mismatch` at round `j`. -/
theorem decomp_vq (A : Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) {T : ℕ}
    (a : Fin T → H256) (hNM : ¬ Mismatch P (outcome P toF A a)) (j : ℕ) (hj : j < P.k) (t : ℕ)
    (ht : t < (outcome P toF A a).st.fresh)
    (hft : (outcome P toF A a).st.freshQ[t]? = some (vQuery P (outcome P toF A a) j))
    (st₁ : LazyState P) (S' : Strat (Bytes × (ℕ → P.X)) (List F))
    (hreach : Relation.ReflTransGen (AskStep P toF (ext a)) {} st₁)
    (heq : runStrat P toF (ext a) (fullStrat P toF A) {} = runStrat P toF (ext a) S' st₁)
    (h1 : st₁.fresh ≤ t) :
    ∃ st₀ qx K, DecompAt P toF (ext a) (fullStrat P toF A) t st₀
        (vQuery P (outcome P toF A a) j) qx K ∧
      Relation.ReflTransGen (AskStep P toF (ext a)) st₁ st₀ ∧
      ∀ m e, (outcome P toF A a).ms[j]? = some m → (outcome P toF A a).es[j]? = some e →
        qx j = e := by
  -- Strategy: decompose at `t`, then read the pending query and its explanation.
  rw [outcome_st] at ht hft
  obtain ⟨st₀, b, qx, K, hd, hR⟩ :=
    decomp_of_run P toF (ext a) (fullStrat P toF A) S' st₁ hreach heq t h1 ht
  obtain ⟨-, hfq, hfe, -, -⟩ := decomp_facts P toF hd
  rw [hft, Option.some.injEq] at hfq
  subst hfq
  refine ⟨st₀, qx, K, hd, hR, fun m e hm he => ?_⟩
  by_contra hne
  rw [← outcome_st] at hfe
  exact hNM ⟨(j, m, e, qx), hj, hm, he, hfe, hne⟩

/-- **Off `Coll` and without a mismatch, the analysis rebuilds every verifier round.**
    * In words: on an outcome with `k + 1` messages, no chain collision and no mismatched
      explanation, the verifier's query of round `j < k` was first drawn at some fresh index
      `t < Q + k` with answer `vAns o j`, and the info `infoOf` recorded there is round `j`,
      statement `s`, messages `ms[0..j]`, explanations `es[0..j]`, challenges `ch[0..j-1]`.
    * Hypotheses: `hL` (`block_inj`, `init_prefix`, `init_size`), `hQ`, the lengths, `hC`,
      `hNM`.
    * Does not say: that the answer is a hit (`badHit_of_bad`).
    * Proof: induction on `j`. Round `0`: no table key prefixes the query, since it starts with
      `init` and a key's bytes equal to `init` would be a collision; so `infoOf` reads a round-0
      block, whose statement and message are those of the outcome (`block_inj`). Round `j + 1`:
      its first draw comes after round `j`'s (an earlier one would be a query prefixed by a later
      answer, an equal one would repeat round `j`'s query, `vq_distinct`); so the table then holds
      round `j`'s entry, the only key that prefixes the query (keys are distinct answers), and
      `infoOf` extends it by `ms[j+1]` (`block_inj`), `es[j+1]` (no mismatch) and `ch[j]`. -/
theorem chain_info {d : ℕ → ℕ} {D : ℕ} (hL : P.Laws d D)
    (A : Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) {Q : ℕ} (hQ : A.Bounded Q)
    (a : Fin (Q + P.k) → H256) (τ : F) (hms : (outcome P toF A a).ms.length = P.k + 1)
    (hes : (outcome P toF A a).es.length = P.k + 1) (hC : ¬ Coll P a (outcome P toF A a))
    (hNM : ¬ Mismatch P (outcome P toF A a))
    (hacc : P.accepts τ (outcome P toF A a).s (outcome P toF A a).ms (outcome P toF A a).ch) :
    ∀ j < P.k, ∃ t st₀ b qx K, t < Q + P.k ∧ ext a t = vAns P (outcome P toF A a) j ∧
      b = vQuery P (outcome P toF A a) j ∧
      DecompAt P toF (ext a) (fullStrat P toF A) t st₀ b qx K ∧
      infoOf P toF st₀.tbl b qx = some ⟨j, (outcome P toF A a).s,
        (outcome P toF A a).ms.take (j + 1), (outcome P toF A a).es.take (j + 1),
        (outcome P toF A a).ch.take j⟩ := by
  -- Strategy: induction on `j` (see the docstring).
  obtain ⟨-, -, hW⟩ := win_chain P toF A a hms hes
  obtain ⟨hI, hT⟩ := outcome_inv P toF A hQ a
  have hc1 : ¬ ∃ i j : Fin (Q + P.k), i < j ∧ a i = a j := fun h => hC (Or.inl h)
  intro j
  induction j with
  | zero =>
    intro hj
    obtain ⟨m0, e0, hm0, he0, -, hlk, -, hq0⟩ := hW 0 hj
    obtain ⟨t, ht, hext, hft⟩ := hI.2.1 _ _ hlk
    obtain ⟨st₀, qx, K, hd, -, hqx⟩ := decomp_vq P toF A a hNM 0 hj t ht hft {} _
      .refl rfl (Nat.zero_le _)
    refine ⟨t, st₀, _, qx, K, by omega, hext.symm, rfl, hd, ?_⟩
    have hI0 : Inv P (ext a) st₀ := inv_reach P toF hd.1 (inv_empty P _)
    obtain ⟨rest, hrest⟩ := hL.init_prefix (outcome P toF A a).s m0
    have hblk : vQuery P (outcome P toF A a) 0 = P.block 0 (outcome P toF A a).s m0 := by
      rw [hq0]; simp [ChainProtocol.query]
    have hfind : st₀.tbl.find? (fun e => decide (∃ rest,
        vQuery P (outcome P toF A a) 0 = wordToBytesBE e.1 ++ rest)) = none := by
      rw [List.find?_eq_none]
      intro x hx hpx
      have hpx' : ∃ r, vQuery P (outcome P toF A a) 0 = wordToBytesBE x.1 ++ r := by
        simpa using hpx
      obtain ⟨r, hr⟩ := hpx'
      have hk : x.1 ∈ (List.range st₀.fresh).map (ext a) :=
        hI0.2.2.2.subset (List.mem_map_of_mem hx)
      obtain ⟨t', ht', hxt⟩ := List.mem_map.1 hk
      rw [List.mem_range] at ht'
      rw [hblk, hrest, ← hxt] at hr
      have hinit := (append_cancel_of_size (by rw [hL.init_size, size_wordToBytesBE]) hr).1
      have ht'T : t' < Q + P.k := by have := hd.2.2.1; omega
      exact hC (Or.inr (Or.inl ⟨⟨t', ht'T⟩, by simpa [ext, ht'T] using hinit.symm⟩))
    simp only [infoOf, hfind]
    split
    · rename_i hr
      have hspec := hr.choose_spec.choose_spec
      have hm0eq := hm0
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hm0eq
      have hm0shape := hL.accepts_shape τ _ _ _ hacc 0 (by omega)
      rw [hm0eq] at hm0shape
      have hshape : P.slots hr.choose_spec.choose = P.slots m0 :=
        hspec.1.trans hm0shape.symm
      obtain ⟨hmm, hss⟩ := hL.block_inj 0 _ _ _ _ hshape (hspec.2.symm.trans hblk)
      simp only [Option.some.injEq, Info.mk.injEq, true_and]
      refine ⟨hss rfl, ?_, ?_, by simp⟩
      · rw [take_succ_of_getElem? hm0, hmm]; simp
      · rw [take_succ_of_getElem? he0, hqx m0 e0 hm0 he0]; simp
    · rename_i hr
      have hm0eq := hm0
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hm0eq
      have hm0shape := hL.accepts_shape τ _ _ _ hacc 0 (by omega)
      rw [hm0eq] at hm0shape
      exact absurd ⟨_, m0, hm0shape, hblk⟩ hr
  | succ j ih =>
    intro hj
    obtain ⟨tj, st₀, b, qx, K, htj, hextj, hb, hd, hinfo⟩ := ih (by omega)
    subst hb
    obtain ⟨m', e', hm', he', -, hlk', -, hq'⟩ := hW (j + 1) hj
    obtain ⟨-, -, -, -, -, -, hchj, -⟩ := hW j (by omega)
    obtain ⟨t', ht', hext', hft'⟩ := hI.2.1 _ _ hlk'
    have hvq1 : vQuery P (outcome P toF A a) (j + 1) =
        wordToBytesBE (ext a tj) ++ P.block (j + 1) (outcome P toF A a).s m' := by
      rw [hq', hextj]; simp [ChainProtocol.query]
    obtain ⟨-, hfqj, -, -, htbl⟩ := decomp_facts P toF hd
    rw [← outcome_st] at hfqj
    -- the first draw of round `j + 1` comes after round `j`'s
    have hlt : tj < t' := by
      by_contra hle
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with h | h
      · apply hC
        right; right
        have hlen : t' < (outcome P toF A a).st.freshQ.length := by
          rw [hI.1.1]; exact ht'
        refine ⟨t', tj, hlen, h, htj, P.block (j + 1) (outcome P toF A a).s m', ?_⟩
        rw [List.getElem?_eq_getElem hlen, Option.some.injEq] at hft'
        rw [hft', hvq1]
      · subst h
        rw [hfqj, Option.some.injEq] at hft'
        exact vq_distinct P toF hL A hQ a hms hes hC j (j + 1) (by omega) hj hft'
    set st₁ := (ask P toF (ext a) st₀ (vQuery P (outcome P toF A a) j) qx).2 with hst₁
    have hst₁f : st₁.fresh = tj + 1 := by
      rw [hst₁, ask_of_lookup_none P toF _ _ _ _ hd.2.1, hd.2.2.1]
    obtain ⟨st₀', qx', K', hd', hR', hqx'⟩ := decomp_vq P toF A a hNM (j + 1) hj t' ht'
      hft' st₁ (K (ext a tj)) (hd.1.tail ⟨_, _, rfl⟩) (by rw [hd.2.2.2]) (by omega)
    refine ⟨t', st₀', _, qx', K', by omega, hext'.symm, rfl, hd', ?_⟩
    have hI0 : Inv P (ext a) st₀' := inv_reach P toF hd'.1 (inv_empty P _)
    have hmem : (ext a tj, (⟨j, (outcome P toF A a).s, (outcome P toF A a).ms.take (j + 1),
        (outcome P toF A a).es.take (j + 1), (outcome P toF A a).ch.take j⟩ : Info P))
        ∈ st₀'.tbl := by
      obtain ⟨l, hl⟩ := (reach_grow P toF hR').1
      rw [hl]
      exact List.mem_append_left _ (htbl _ hinfo)
    have hnd : (st₀'.tbl.map Prod.fst).Nodup := by
      refine hI0.2.2.2.nodup (List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range)
      rw [List.mem_range] at hx hy
      have := hd'.2.2.1
      exact ext_inj hc1 (by omega) (by omega) hxy
    have hfind : st₀'.tbl.find? (fun e => decide (∃ rest,
        vQuery P (outcome P toF A a) (j + 1) = wordToBytesBE e.1 ++ rest)) =
        some (ext a tj, ⟨j, (outcome P toF A a).s, (outcome P toF A a).ms.take (j + 1),
          (outcome P toF A a).es.take (j + 1), (outcome P toF A a).ch.take j⟩) := by
      cases hf : st₀'.tbl.find? (fun e => decide (∃ rest,
          vQuery P (outcome P toF A a) (j + 1) = wordToBytesBE e.1 ++ rest)) with
      | none =>
        exact absurd (decide_eq_true ⟨_, hvq1⟩) (List.find?_eq_none.1 hf _ hmem)
      | some x =>
        have hx := List.mem_of_find?_eq_some hf
        have hpx : ∃ r, vQuery P (outcome P toF A a) (j + 1) = wordToBytesBE x.1 ++ r := by
          simpa using List.find?_some hf
        obtain ⟨r, hr⟩ := hpx
        rw [hvq1] at hr
        have hkey : x.1 = ext a tj := wordToBytesBE_injective
          (append_cancel_of_size (by rw [size_wordToBytesBE, size_wordToBytesBE]) hr).1.symm
        rw [List.inj_on_of_nodup_map hnd hx hmem hkey]
    simp only [infoOf, hfind]
    split
    · rename_i hm
      have hspec := hvq1.symm.trans hm.choose_spec.2
      simp only [ChainProtocol.query] at hspec
      have hm'eq := hm'
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hm'eq
      have hm'shape := hL.accepts_shape τ _ _ _ hacc (j + 1) (by omega)
      rw [hm'eq] at hm'shape
      have hshape : P.slots m' = P.slots hm.choose := hm'shape.trans hm.choose_spec.1.symm
      have hmm := (hL.block_inj (j + 1) _ _ _ _ hshape
        (append_cancel_of_size rfl hspec).2).1
      simp only [Option.some.injEq, Info.mk.injEq, true_and]
      refine ⟨?_, ?_, ?_⟩
      · rw [take_succ_of_getElem? hm']
        simp only [List.append_cancel_left_eq, List.cons.injEq, and_true]
        exact hmm.symm
      · rw [take_succ_of_getElem? he', hqx' m' e' hm' he']
      · rw [take_succ_of_getElem? hchj, ← hextj]
    · rename_i hm
      have hm'eq := hm'
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hm'eq
      have hm'shape := hL.accepts_shape τ _ _ _ hacc (j + 1) (by omega)
      rw [hm'eq] at hm'shape
      exact absurd ⟨m', hm'shape, by rw [hvq1]; rfl⟩ hm

/-- **A bad challenge with matching explanations is a recorded hit.**
    * In words: off `Coll` and without a mismatch, if challenge `j0` lies in the bad set of the
      final prefix, then the fresh draw of round `j0`'s query was recorded as a hit.
    * Hypotheses: as `chain_info`; `hbad`, the bad challenge (the second case of `Laws.core`).
    * Does not say: anything when explanations mismatch (then `candidate` is a root).
    * Proof: `chain_info` at `j0` gives the draw and its info, which is the final prefix;
      `decomp_facts` turns the bad challenge, `toF (vAns o j0) = ch[j0]`, into the hit. -/
theorem badHit_of_bad {d : ℕ → ℕ} {D : ℕ} (hL : P.Laws d D)
    (A : Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) {Q : ℕ} (hQ : A.Bounded Q)
    (a : Fin (Q + P.k) → H256) (τ : F) (hms : (outcome P toF A a).ms.length = P.k + 1)
    (hes : (outcome P toF A a).es.length = P.k + 1) (hC : ¬ Coll P a (outcome P toF A a))
    (hNM : ¬ Mismatch P (outcome P toF A a))
    (hacc : P.accepts τ (outcome P toF A a).s (outcome P toF A a).ms (outcome P toF A a).ch)
    (j0 : ℕ) (hj0 : j0 < (outcome P toF A a).ch.length)
    (hbad : (outcome P toF A a).ch[j0] ∈ P.bad j0 (outcome P toF A a).s
      ((outcome P toF A a).ms.take (j0 + 1)) ((outcome P toF A a).es.take (j0 + 1))
      ((outcome P toF A a).ch.take j0)) :
    BadHit P (outcome P toF A a) := by
  -- Strategy: the draw of round `j0` is a hit by `decomp_facts`.
  obtain ⟨-, hch, hW⟩ := win_chain P toF A a hms hes
  obtain ⟨t, st₀, b, qx, K, -, hext, -, hd, hinfo⟩ :=
    chain_info P toF hL A hQ a τ hms hes hC hNM hacc j0 (by omega)
  obtain ⟨-, -, -, hhits, -⟩ := decomp_facts P toF hd
  obtain ⟨-, -, -, -, -, -, hchj, -⟩ := hW j0 (by omega)
  rw [List.getElem?_eq_getElem hj0, Option.some.injEq] at hchj
  have ht : t ∈ (runStrat P toF (ext a) (fullStrat P toF A) {}).2.hits :=
    hhits.2 ⟨_, hinfo, by rw [hext, ← hchj]; exact hbad⟩
  rw [← outcome_st] at ht
  exact List.ne_nil_of_mem ht

/-- **T4, pointwise: a win is a bad hit, a chain collision, or a root found by the reduction.**
    * In words: for every secret and table on which an algebraic adversary with at most `Q`
      queries wins, a fresh answer hit its bad set, the chain bookkeeping failed, or the named
      reduction outputs a non-zero polynomial of degree at most `D` with root `τ`.
    * Hypotheses: `hL`, `hA`, `hQ`, `hW`.
    * Does not say: how rare each event is (`card_badHit_le`, `card_coll_le`, the root game).
    * Proof: `Laws.core`. A non-zero `errPoly` is the candidate (`Laws.pairing`, `Laws.errDeg`). A
      bad challenge with a mismatch: the candidate is the difference of the chosen witness's
      explanations, a root by `Laws.diff_root` because every witness is genuine
      (`mismatch_valid`). A bad challenge without a mismatch: a hit (`badHit_of_bad`). -/
theorem win_cover {d : ℕ → ℕ} {D : ℕ} (hL : P.Laws d D) {Setup : Type} (mkSetup : F → Setup)
    (A : Setup → Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X)) {Q : ℕ}
    (hA : Algebraic P toF mkSetup A (Q + P.k)) (hQ : ∀ x, (A x).Bounded Q) (τ : F)
    (a : Fin (Q + P.k) → H256) (hW : Win P τ (outcome P toF (A (mkSetup τ)) a)) :
    BadHit P (outcome P toF (A (mkSetup τ)) a) ∨ Coll P a (outcome P toF (A (mkSetup τ)) a) ∨
      rootWins mkSetup D (reduce P toF A) τ a := by
  -- Strategy: the three cases of `Laws.core` (see the docstring).
  obtain ⟨hV, hqv⟩ := hA τ a
  obtain ⟨hlen, hacc, hrel⟩ := hW
  have hes : (outcome P toF (A (mkSetup τ)) a).es.length = P.k + 1 := hV.1 ▸ hlen
  obtain ⟨-, hch, -⟩ := win_chain P toF _ a hlen hes
  by_cases hB : BadHit P (outcome P toF (A (mkSetup τ)) a)
  · exact Or.inl hB
  by_cases hC : Coll P a (outcome P toF (A (mkSetup τ)) a)
  · exact Or.inr (Or.inl hC)
  right; right
  have hred : reduce P toF A (mkSetup τ) a = candidate P (outcome P toF (A (mkSetup τ)) a) := rfl
  unfold rootWins
  rw [hred]
  by_cases he : P.errPoly (outcome P toF (A (mkSetup τ)) a).s (outcome P toF (A (mkSetup τ)) a).ms
      (outcome P toF (A (mkSetup τ)) a).es (outcome P toF (A (mkSetup τ)) a).ch ≠ 0
  · rw [candidate, if_pos he]
    exact ⟨he, hL.errDeg τ _ _ _ _ hV, hL.pairing τ _ _ _ _ hV hacc⟩
  rcases hL.core τ _ _ _ _ hlen hch hV hacc with hr | ⟨j0, hj0, hbad⟩ | he'
  · exact absurd hr hrel
  · by_cases hM : Mismatch P (outcome P toF (A (mkSetup τ)) a)
    · rw [candidate, if_neg he, dif_pos hM]
      have ht : MismatchAt P (outcome P toF (A (mkSetup τ)) a) hM.choose := hM.choose_spec
      have hv1 := mismatch_valid P toF hL (A (mkSetup τ)) (hQ _) a τ hlen hes hC hqv _ ht
      obtain ⟨hj, hm, he2, -, hne⟩ := ht
      have hjm : hM.choose.1 < (outcome P toF (A (mkSetup τ)) a).ms.length := by omega
      have hje : hM.choose.1 < (outcome P toF (A (mkSetup τ)) a).es.length := by omega
      have hv2 := hV.2 _ hjm hje
      rw [List.getElem?_eq_getElem hjm, Option.some.injEq] at hm
      rw [List.getElem?_eq_getElem hje, Option.some.injEq] at he2
      rw [hm, he2] at hv2
      obtain ⟨h1, h2, h3⟩ := hL.diff_root τ _ _ _ hv1 hv2 hne
      exact ⟨h1, h3, h2⟩
    · exact absurd (badHit_of_bad P toF hL (A (mkSetup τ)) (hQ _) a τ hlen hes hC hM hacc j0 hj0 hbad) hB
  · exact absurd he' he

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
        Win P ω.1 (outcome P toF (A (mkSetup ω.1)) ω.2))).card
      ≤ (Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
          BadHit P (outcome P toF (A (mkSetup ω.1)) ω.2))).card
        + (Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
          Coll P ω.2 (outcome P toF (A (mkSetup ω.1)) ω.2))).card
        + (Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
          rootWins mkSetup D (reduce P toF A) ω.1 ω.2)).card := by
  -- Strategy: `win_cover` at every pair puts the win set inside the union of the three; then
  -- the union bound `Finset.card_union_le`, twice.
  have hsub : Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
        Win P ω.1 (outcome P toF (A (mkSetup ω.1)) ω.2)) ⊆
      (Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
          BadHit P (outcome P toF (A (mkSetup ω.1)) ω.2)) ∪
        Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
          Coll P ω.2 (outcome P toF (A (mkSetup ω.1)) ω.2))) ∪
        Finset.univ.filter (fun ω : F × (Fin (Q + P.k) → H256) =>
          rootWins mkSetup D (reduce P toF A) ω.1 ω.2) := by
    intro ω hω
    obtain ⟨τ, a⟩ := ω
    rcases win_cover P toF hL mkSetup A hA hQ τ a (Finset.mem_filter.1 hω).2 with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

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
  -- Strategy: per secret (`card_pair_le`); a hit has an index below `Q + k` (`hits_lt`); union
  -- over the index (`card_exists_fin_le`); per index, the fibre bound `hit_fibre_le` of the
  -- whole run (`outcome_st`, `ext_update`) and `card_table_fibre_le`.
  refine card_pair_le (fun τ a => BadHit P (outcome P toF (A (mkSetup τ)) a)) _ (fun τ => ?_)
  have hsub : Finset.univ.filter (fun a : Fin (Q + P.k) → H256 =>
      BadHit P (outcome P toF (A (mkSetup τ)) a)) ⊆ Finset.univ.filter (fun a =>
        ∃ t : Fin (Q + P.k), (t : ℕ) ∈ (outcome P toF (A (mkSetup τ)) a).st.hits) := by
    intro a ha
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (Finset.mem_filter.1 ha).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨t, hits_lt P toF _ (hQ _) a t ht⟩, ht⟩
  refine (Finset.card_le_card hsub).trans ((card_exists_fin_le _).trans ?_)
  calc _ ≤ ∑ _t : Fin (Q + P.k), dmax * mult * 2 ^ (256 * (Q + P.k - 1)) := by
        refine Finset.sum_le_sum (fun t _ => card_table_fibre_le t _ _ (fun a => ?_))
        refine (Finset.card_le_card ?_).trans
          (hit_fibre_le P toF hb hf (fullStrat P toF (A (mkSetup τ))) (ext a) t)
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rwa [outcome_st, ext_update] at hx
    _ = _ := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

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
  -- Strategy: per secret; `Coll` is charged to a coordinate (`exists_collAt_of_coll`); per
  -- coordinate `j`, `collAt_fibre_le` and `card_table_fibre_le`; `Σ (2j + 1) = T²`. Neither
  -- `hinit` nor `hQ` is needed: the encoding is injective whatever `init` is, and an earlier
  -- fresh query is fixed before a later answer whatever the number of queries.
  refine card_pair_le (fun τ a => Coll P a (outcome P toF (A (mkSetup τ)) a)) _ (fun τ => ?_)
  have hsub : Finset.univ.filter (fun a : Fin (Q + P.k) → H256 =>
      Coll P a (outcome P toF (A (mkSetup τ)) a)) ⊆ Finset.univ.filter (fun a =>
        ∃ j, CollAt P a (outcome P toF (A (mkSetup τ)) a) j) := by
    intro a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      exists_collAt_of_coll P a _ (Finset.mem_filter.1 ha).2⟩
  refine (Finset.card_le_card hsub).trans ((card_exists_fin_le _).trans ?_)
  calc _ ≤ ∑ j : Fin (Q + P.k), (2 * (j : ℕ) + 1) * 2 ^ (256 * (Q + P.k - 1)) :=
        Finset.sum_le_sum (fun j _ => by
          refine card_table_fibre_le j (fun a => CollAt P a (outcome P toF (A (mkSetup τ)) a) j)
            (2 * (j : ℕ) + 1) (fun a => ?_)
          refine (Finset.card_le_card ?_).trans (collAt_fibre_le P toF (A (mkSetup τ)) a j)
          intro x hx
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩)
    _ = (∑ j : Fin (Q + P.k), (2 * (j : ℕ) + 1)) * 2 ^ (256 * (Q + P.k - 1)) :=
        (Finset.sum_mul _ _ _).symm
    _ = (Q + P.k) * (Q + P.k) * 2 ^ (256 * (Q + P.k - 1)) :=
        congrArg (· * 2 ^ (256 * (Q + P.k - 1))) (sum_fin_two_mul_add_one _)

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
        Win P ω.1 (outcome P toF (A (mkSetup ω.1)) ω.2))).card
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
