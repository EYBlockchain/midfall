# Extraction roadmap: from the proved slices to one end-to-end `verify_same`

First planned on 2026-12-23 by a read-only planning pass (Fable 5.2); nothing was built for that version.
Expanded the same day into this working guide: every slice was read again in the generated code and in the
Reference, the statements were written against the real definitions, and most of them were elaborated by Lean
in scratch files outside the repository (§9). No file of the repository but this one was changed, and no
theorem was added to the tree. Rust line counts come from the `Source:` comments in
`extraction/lean/Extracted/Funs.lean`. This roadmap complements [EXTRACTION-PLAN.md](EXTRACTION-PLAN.md),
whose §5 records the slices proved so far. What it says of the future is an estimate, not a result.

**How to use it.** A session that takes a slice reads §6 (the protocol), then the slice's part of §2, then
§2.0 and Appendix A if it has not used the kit before. §3 says how the slices join; §7 is the glossary.

**Contents.**

- §0 Where things stand. §1 Inventory: the slices, their sizes, what each needs.
- §2 Each slice, S0 to S12 (§2.0 to §2.12): what is related, the statements, the strategy, the pitfalls,
  done when.
- §3 The composition: the kit in short (§3.1), the stop rule and each slice's budget (§3.2), the dependency
  diagram and the table of hypotheses (§3.3), every bound in one place (§3.4), the final theorem (§3.5).
- §4 What remains assumed at the end. §5 Milestones, checks G1 to G4, calendar, risks.
- §6 Session protocol: what to read, commands, measuring, when to stop, the gate, what to update.
- §7 Glossary. §8 Corrections to the first version. §9 The scratch files and the status of every sample.
- Appendix A: the kit, as Lean checked it. Appendix B: the relations and statements, as Lean checked them.

**How to read the code blocks.** Four kinds, never mixed. The line right before a block says which:

- `Tree: path:A-B`: the block is lines A to B of that file, copied exactly, at commit 422c0892. Paths are
  relative to `formal/`. A script compared every such block with the tree (§9).
- `Sketch (proved; file)`: written for this guide, in the scratch file named; Lean checked the statement and
  the proof. The proof is in Appendix A.
- `Sketch (checked; file)`: Lean elaborated the statement against the real definitions; the proof is `sorry`.
  Two long statements are shown "abbreviated": a `--` line stands for the hypotheses it names, and the full
  text is in Appendix B.
- `Sketch (unchecked)`: not given to Lean. It may not elaborate as written.

Rust in a `rust` block is always a sketch or an excerpt of a patch, named as such.

A name marked **new** is not in the tree. Paths `Aeneas/…` are under
`.toolchain/aeneas-6aaefc2/backends/lean/`, and paths `Std/…` under its `Aeneas/` folder. `Funs.lean` is
`extraction/lean/Extracted/Funs.lean`; `Equivalence/…` is under `extraction/lean/`; `Exec/…` is under
`Midfall/Reference/`. "The first version" is this file as it was before the expansion (259 lines); §8 lists
what was corrected in it.

## 0. Where things stand

- **Proved:** about 411 Rust lines of about 2,930 on the verifier's path (14%), in 2,327 non-comment Lean
  lines (5.7 Lean lines per Rust line overall). Slices: permutation, query lookup, expression evaluator and
  trash, gates (`Equivalence/{Permutation,Queries,Evaluate,Trash,Gates}.lean`). By file: `Expressions` 719,
  `Queries` 400, `Permutation` 379, `Gates` 301, `Evaluate` 220, `Trash` 147, `Same` 97, `Rules` 64 (counted
  with the script of §6.4).
- **Remaining:** about 2,500 Rust lines (function spans, comments included) and 135 of the 149 extracted
  loops. (The first version said about 125 of 138; `grep -c "@\[rust_loop\]"` gives 149, and 14 are proved.)
- **Estimate of the first version:** 11,000–15,000 Lean lines, 30–45 sessions. A session is one 1.5–2 hour
  block yielding 350–500 checked lines, the pace of 2026-12-23.
- **Revised estimate, after the reading:** 12,000–17,000 lines, 35–50 sessions. The difference is in S8, S9,
  S10 and S12, whose parts of §2 give the reason each time. (The slices' own counts add up to 12,400–17,100
  lines and 35–44 sessions; the upper end of the range keeps the first version's slack.) It is still an
  estimate; the first measure of the kit (§2.0.4) gave a reduction of 45% on two loops, not the half that the
  first version hoped for.
- **Checked on 2026-12-23 for this guide:** `lake build` in `extraction/lean` succeeds; `lake env lean
  Checks.lean` prints 14 reports, each with Lean's three axioms, four of them also with the five
  `Debug::fmt` that the gate allows.

Four facts found while reading change the shape of the plan (first version; corrected where marked):

1. **There is no extracted entry point.** `verify_bytes` (kind K9) is not in `Funs.lean`. The roots are
   `prepare_owned` (`Funs.lean:10847`), `multi_prepare` (14804), the five `CircuitTranscript` methods
   (15138–15221) and `DualMSM…verify` (15116). `prepare_owned` reaches `multi_prepare` only through the scheme
   dictionary.
2. **Aeneas gives debug arithmetic; the Reference models release wraps in places.**
   - `Funs.lean:10630` (corrected; not 10617): `i5 - i6` (fixed columns minus simple selectors) panics on
     underflow, where `readFixedEvals` (`Exec/Verifier.lean:737`) returns `Error.transcript unexpectedEof`.
   - `i3 + min_rotation_abs` (10594) is checked; the Reference uses `wrapI32`, `asI32`. `-. max_rotation`
     (10592) is checked too but never fails: the loop keeps `max_rotation ≥ 0` (corrected: it is not a
     divergence). Two more sites: `max_rotation - rotation` (9207) and `n - 1` (10573).
   - So `SameM` as defined is false without bounds on the key **and on the call data** (corrected: the longest
     instance column is the caller's).
3. **The Reference is eager where Rust is lazy.** `partiallyEvaluateIdentities` chunks every lookup up front
   (`Exec/Verifier.lean:373-374`; corrected, not 381–382). Rust calls `chunk_by_degree` only for
   `l < min(lookup_evals[proof].len(), lookups.len())` (patch 03, `plonk/mod.rs`). They agree when the lengths
   are equal, which `parse_trace` guarantees; they also agree whenever every lookup of the key chunks
   (corrected: equal lengths are sufficient, not necessary). §2.8 takes the second form.
4. **The curve crate cannot be extracted.** `curves/Cargo.toml:16` depends on `blst` (C and assembly). The
   field, group and pairing stay models.

Five more, found for this version:

5. **`collapse` has a `debug_assert!` that the extraction keeps and the Reference omits**
   (`Funs.lean:13643-13644`; `Exec/Kzg/Msm.lean:172-181`). Without a hypothesis on the key, or a change of the
   patch, `multi_prepare_same` is false, and the final equivalence with it. A decision is due before S11
   (§2.11.2).
6. **No dictionary record is generated for the concrete types** (`CircuitTranscript`, the KZG scheme, the
   guard, `Hashable`, `Sampleable`, `KzgEngine`, `ff.Field`). The instantiated theorem needs them written by
   hand (§2.1, §2.12). The field is reached by **three** dictionary paths, not two.
7. **A generic lemma cannot name a generated `match`.** Each generated body has its own matcher constant, so
   a lemma whose conclusion contains a `match` on an extracted type does not unify with the body (decision 149
   met this with the three lookups). The kit takes the match as a function with two equations (§2.0.3).
8. **Two relations are missing.** A pure function that returns a Rust `Result` (`construct_intermediate_sets`)
   fits neither `SameV` nor `SameM`: `SameE` (§2.11.3). A squeeze has no error case, so it is not a `SameM`:
   `SameS` (§2.2).
9. **Much of the Reference's side is already proved in the main library** and can be imported (the extraction
   package requires the main package): `batchInvert_eq` and the interpolation lemmas
   (`Midfall/Proofs/Algebra/Field/Interpolation.lean`), `lIRange_size`, `rotBounds_zero`, `window_eq`
   (`Midfall/Proofs/Algebra/Stages/TranscriptVAlgebra.lean`), `TraceShape` for one proof
   (`Midfall/Proofs/Algebra/Schedule/Walk.lean:62`), the three grouping passes
   (`Midfall/Proofs/Grouping/`), `natSort_perm`, `sortById_perm` (`Midfall/Proofs/Lists.lean`), `collapse_ok`
   (`Midfall/Proofs/Algebra/Stages/OpeningMsm.lean`). No file of `Equivalence/` imports them today; the cost
   in build time was not measured.

## 1. Inventory and slices, in dependency order

The functions of each slice, with the line of each `def`, are in the first part of its section in §2. (The
first version's table gave, for many functions, the line of the first loop body instead of the `def`; §8.)

| Slice | Rust lines | Estimate, first version | Revised | Needs | Reference |
|---|---|---|---|---|---|
| **S0** Kit | – | 600–800 lines, 2 sessions | 1 session left | – | – |
| **S1** Dictionaries, models | – | 400–600, 1–2 | – | S0 | `Arith.invert`, `Int.natAbs`, `Transcript` |
| **S2** Transcript | 55 | 400–500, 1–2 | – | S0, S1 | `Exec/Transcript.lean:140-227` |
| **S3** Field arithmetic, domain | 171 | 700–900, 2 | – | S0, S1 | `Exec/Arith.lean`, `Exec/Domain.lean:235-262` |
| **S4** Key functions | 305 | 900–1,200, 2–3 | – | S0, S1 | `Exec/Circuit.lean` |
| **S5** Logup | 169 | 1,000–1,400, 3 | – | S1, S2, S4 | `Exec/Logup.lean:151-330` |
| **S6** Query builders | 163 | 600–800, 2 | – | S3, S4 | `Exec/Query.lean`, the three arguments |
| **S7** Linearization | 90 | 500–700, 2 | – | S1, S4, S6 | `Exec/Linearization.lean:54-140` |
| **S8** Identities, composed | 87 | 400–500, 1–2 | 500–700, 2 | S3, S4, S5 | `Exec/Verifier.lean:296-400` |
| **S9** `parse_trace` | 424 | 1,300–1,700, 3–4 | 1,700–2,300, 4–6 | S1, S2, S4, S5 | `Exec/Verifier.lean:148-268` |
| **S10** Algebraic half | 457 | 1,500–2,000, 4 | 1,800–2,500, 5–6 | S2–S9 | `Exec/Verifier.lean:737-1122` |
| **S11** Multi-open | 545 | 2,500–3,500, 6–8 | – | S0–S3 | `Exec/Kzg/` |
| **S12** Verdict, entry, final | 18 (+12) | 400–600, 2 | 800–1,200, 3–4 | all | `Verdict.lean:88` |

Rust lines corrected against the first version: S3 171 (174), S4 305 (290), S11 545 (570; 577 with the two
opaque functions), S12 18 extracted and about 12 for the entry point still to be written (30).

Not on the path, so no proof needed: the `Debug` impls, `Any::query_cell`, the `From` impls and
`g_monomial_size`.

## 2. Each slice

Lean lines are non-comment. Each slice has the same parts: what is being related, the statements, the proof
strategy, pitfalls, done when. "Budget" is the stop rule of §3.2 applied to the slice: ten Lean lines per
Rust line; above it, stop and ask.

### 2.0 S0: the kit

**Estimate: 600–800 lines, 2 sessions.** Discharges nothing; lowers the cost of everything after. The scratch kit
of Appendix A already has about 530 lines with comments (the worked examples apart), of which five statements
are still `sorry`. So the estimate for the remaining work is closer to 1 session: split the file, fill the five
proofs, document, re-prove three old loops with it.

#### 2.0.1 What is being related

Nothing of Rust. The kit relates the *shapes* that Aeneas produces to the shapes the Reference is written in.
There are three shapes.

**A loop.** Aeneas writes each Rust loop as a body and a call of `loop`. The body takes the iterator and the
state, calls `next`, and answers `done` (leave with a value) or `cont` (go on with a new iterator and state).

Tree: `extraction/lean/Extracted/Funs.lean:4996-5008`
```lean
  match o with
  | none =>
    ok (done (core.result.Result.Ok { permutation_product_commitments },
      transcript))
  | some _ =>
    let (r, transcript1) ←
      transcriptTranscriptInst.read transcriptHashableInst transcript
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let permutation_product_commitments1 ←
        alloc.vec.Vec.push permutation_product_commitments val
      ok (cont (iter1, transcript1, permutation_product_commitments1))
```

The 149 loops of `Funs.lean` call `next` of four iterators, or none:

| Iterator | `next` (in `.toolchain/aeneas-6aaefc2/backends/lean/Aeneas/Std/`) | Calls in `Funs.lean` |
|---|---|---|
| `a..b` | `core.iter.range.IteratorRange.next core.iter.range.StepUsize` (`Core/Iter.lean:604`) | 76 |
| `slice.iter()` | `core.slice.iter.IteratorSliceIter.next` (`SliceIter.lean`) | 50 |
| `vec.into_iter()` | `alloc.vec.into_iter.IteratorIntoIter.next` (`Alloc/Vec/IntoIter.lean:17`) | 8 |
| `.enumerate()` | `core.iter.adapters.enumerate.IteratorEnumerate.next` (`Core/Iter.lean:543`) | 3 |
| none (`while`) | the body tests the state itself, as `insert_sorted_loop.body` (`Funs.lean:12742`) | 12 loops |

**Rust's `?`.** It becomes a `branch`, a `match` and a `from_residual`, as in the excerpt above and its `Break`
arm (`Funs.lean:5009-5017`). `branch` and `from_residual` are in `Aeneas/Std/Core/Convert.lean:98, 110`.

**The Reference's loops.** They are `List.foldlM`, `forIn`, `mapExceptArray`
(`Midfall/Reference/Exec/Circuit.lean:1324`), `Transcript.readN.go` (`Midfall/Reference/Exec/Transcript.lean:200`)
and plain `List.map`, `zip`, `flatMap`.

#### 2.0.2 The design: one rule per kind of relation, one fact per iterator

The first version of this roadmap proposed two stages: bring each loop to a structural fold (`loop_range_eq`),
then relate the fold to the Reference. Writing it showed a cost: to state the normal form, the prover must write
the loop's step function by hand, a second copy of the body's text. Appendix A keeps that form
(`IterBody`, `loop_yields_eq`, proved) for the cases where an equation is wanted. For relating to the Reference a
one-stage rule is shorter. It has two parts.

1. *What an iterator yields*, as an inductive predicate, proved once per iterator.

Sketch (proved; `Kit2.lean`, Appendix A):
```lean
inductive Yields {I α : Type} (next : I → Result (Option α × I)) : I → List α → Prop
  | nil {it it' : I} : next it = .ok (none, it') → Yields next it []
  | cons {it it' : I} {a : α} {l : List α} :
      next it = .ok (some a, it') → Yields next it' l → Yields next it (a :: l)
```

2. *One loop rule per kind of relation*, by induction on `Yields`. The prover gives the stop case and one step,
   both about `body (it, s)` with the equation `next it = …` as a hypothesis. A `simp only` with the body's name
   and that equation opens the body. No induction, no `next_lt`, no `loop.eq_1` in the slice.

Sketch (proved; `Kit2.lean`, Appendix A):
```lean
theorem SameRun.loop_yields {I α α' τ σ σ' β ε : Type}
    {next : I → Result (Option α × I)}
    {body : I × σ → Result (ControlFlow (I × σ) (core.result.Result β ε × τ))}
    {RelT : τ → Transcript → Prop} {RelE : ε → Midfall.Halo2.Error → Prop}
    {RA : α → α' → Prop} {R : β → σ' → Prop} {f : σ' → α' → TranscriptM σ'}
    (Inv : Nat → σ → σ' → Transcript → Prop)
    (hstop : ∀ it it' s s' u, next it = .ok (none, it') → Inv 0 s s' u →
      ∃ a t', body (it, s) = .ok (.done (.Ok a, t')) ∧ R a s' ∧ RelT t' u)
    (hstep : ∀ m it it' a a' s s' u, next it = .ok (some a, it') → RA a a' → Inv (m + 1) s s' u →
      StepRun RelE (fun x s1' u1 => x.1 = it' ∧ Inv m x.2 s1' u1) (body (it, s)) ((f s' a').run u))
    {it : I} {l : List α} (hy : Yields next it l) :
    ∀ {l' : List α'} {s : σ} {s' : σ'} {u : Transcript}, List.Forall₂ RA l l' → Inv l.length s s' u →
      SameRun RelT R RelE (loop body (it, s)) ((l'.foldlM f s').run u)
```

Reading: `l` is what the iterator yields, `l'` the Reference's list, related item by item by `RA`. `Inv m` holds
of the two states and the Reference's transcript when `m` items are left; the number lets an invariant say
"there is room for `m` more pushes". `StepRun` is `SameRun` for one step: the loop goes on with a related state,
or leaves with an `Err` where the Reference has an error, or fails where it panics.

The whole kit, with the status of each statement:

| Statement (Appendix A) | Says | Status |
|---|---|---|
| `Yields` | what an iterator yields | definition |
| `yields_range` | `i..n` yields `usizeRange i n` | proved |
| `yields_sliceIter` | a slice's iterator at `k` yields `s.val.drop k` | proved |
| `yields_intoIter` | a vector's owning iterator yields its items | `nil` case proved, `cons` case `sorry` |
| `yields_enumerate` | `enumerate` yields the items with their positions | statement checked, `sorry` |
| `SameRun.loop_yields` | a loop with the transcript is the Reference's `foldlM` in `TranscriptM` | proved |
| `SameV.loop_yields` | a pure loop is the Reference's `foldlM` in `Except Fault` | proved |
| `SameRun.pushLoop` | a loop that reads or computes an item and pushes it is a `foldlM` that pushes | proved |
| `SameV.pushLoop` | the pure analogue, against `mapM` | statement checked, `sorry` |
| `loop_spec` | a `while` loop with an invariant and a measure returns | proved |
| `StepRun.bind_try`, `SameRun.bind_try` | Rust's `?` on a call with the transcript, in and out of a loop | proved |
| `StepRun.try_last` | the same when the call is the Reference's whole step | proved |
| `conv_io` | `io::Error` becomes `Error::Transcript` under `RelErr` | proved |
| `SameRun.lift_bind` | a pure call (`StateT.lift`) in a function with the transcript | proved |
| `bindRun`, `run_bind_eq`, `bindRun_pure` | the Reference's `>>=`, run, with the `match` named | proved |
| `readN_go_eq_foldlM` | `Transcript.readN.go` is a `foldlM` that pushes | proved |
| `mapExceptArray_go_eq_foldlM` | `mapExceptArray.go` is a `foldlM` that pushes | proved |
| `foldlM_push_eq_mapM` | a `foldlM` that pushes is `mapM` | statement checked, `sorry` |
| `forIn_yield_run` | a `for` without `break` is a `foldlM` | statement checked, `sorry` |
| `foldListM`, `IterBody`, `loop_yields_eq` | the two-stage form: a loop equals a structural fold | proved |
| `RelLookup`, `RelFlag`, `RelPhase`, `RelCs`, `RelKey`, `Small` (Appendix B) | the key, its bounds | checked |

The names of the first version map as follows: `loop_range_eq` is `loop_yields_eq` at `yields_range`;
`SameM.foldRangeM` is `SameRun.loop_yields` at `yields_range`; `SameV.foldRangeM` is `SameV.loop_yields`;
`SameM.mapM_push` is `SameRun.pushLoop`; `SameM.bind_try` is `SameRun.bind_try`; `SameM.lift` is
`SameRun.lift_bind`. `SameM.squeeze` and `SameM.common` are not in the kit: they are uses of `SqueezeAs` and
`CommonAs`, which S2 defines (§2.2).

Not written: a rule for a pure loop that leaves early with a value (a search, as `first_simple_selector_loop`,
`Equivalence/Gates.lean:247`, and `position`, `Funs.lean:12977`). `SameV.loop_yields` asks the body to answer
`cont` on every item. For a search, use `loop_spec`, or the two-stage form, whose `foldListM` has the early exit.

#### 2.0.3 Rust's `?`: the rule, and why it takes the `match` as a function

Sketch (proved; `Kit2.lean`, Appendix A):
```lean
theorem StepRun.bind_try {τ α α' σ σ' β ε₀ ε : Type} {RelT : τ → Transcript → Prop}
    {R0 : α → α' → Prop} {RelE0 : ε₀ → Midfall.Halo2.Error → Prop}
    {RelE : ε → Midfall.Halo2.Error → Prop} {Inv : σ → σ' → Transcript → Prop}
    {x : Result (core.result.Result α ε₀ × τ)} {y : Except Fault (α' × Transcript)}
    {conv : core.convert.From ε ε₀}
    {M : τ → core.ops.control_flow.ControlFlow (core.result.Result Never ε₀) α →
      Result (ControlFlow σ (core.result.Result β ε × τ))}
    {K : α → τ → Result (ControlFlow σ (core.result.Result β ε × τ))}
    {k : α' → Transcript → Except Fault (σ' × Transcript)}
    (hC : ∀ t1 v, M t1 (.Continue v) = K v t1)
    (hB : ∀ t1 res, M t1 (.Break res) = Aeneas.Std.bind
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β conv res)
      fun r1 => .ok (.done (r1, t1)))
    (hconv : ∀ e0 e, RelE0 e0 e → ∃ e', conv.from e0 = .ok e' ∧ RelE e' e)
    (h : SameRun RelT R0 RelE0 x y)
    (hk : ∀ a a' t u, R0 a a' → RelT t u → StepRun RelE Inv (K a t) (k a' u)) :
    StepRun RelE Inv
      (Aeneas.Std.bind x (uncurry fun r t1 =>
        Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) (M t1)))
      (bindRun y k)
```

Hypotheses: `h` is the fact about the call (for a read, `hread.at htu`); `hconv` says how the callee's error
becomes the caller's (`conv_io` for `io::Error` to `Error::Transcript`); `hk` is the rest of the step, on a
value. `hC` and `hB` say what the generated `match cf with` does on its two constructors. At a use both are
`fun _ _ => rfl`.

`M` is there because the first statement, with the `match` written in the lemma, did not apply. Each `match` of
`Funs.lean` is compiled to a matcher constant of its own. The goal showed
`Extracted.plonk.logup.verifier.ChunkedArgument.read_multiplicities.match_1` where the lemma had
`StepRun.bind_try.match_1`, and Lean does not unify two matchers (the same wall as decision 149 met for whole
bodies). Abstracting the `match` as `M` and asking for its two equations avoids it. On the Reference's side the
same problem is solved by `bindRun`: `run_bind_eq` rewrites a run of `>>=` to it, in place of `run_bind`
(`Equivalence/Same.lean:134`), whose right-hand side is a `match`.

#### 2.0.4 Worked example: `read_product_commitments_loop_same`, before and after

Before. The statement is at `Equivalence/Permutation.lean:111-122`. The proof:

Tree: `extraction/lean/Equivalence/Permutation.lean:123-153`
```lean
  intro m
  induction m with
  | zero =>
    intro i acc acc' t u hm _ hrel htu
    rw [Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop, loop.eq_1]
    simp only [Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop.body,
      next_ge i n (by omega), bind_ok, uncurry_apply_pair, readN_go_zero]
    exact ⟨_, _, rfl, hrel, htu⟩
  | succ m ih =>
    intro i acc acc' t u hm hacc hrel htu
    obtain ⟨i', hi', hnext⟩ := next_lt i n (by omega)
    have hr := hread.at htu
    rw [Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop, loop.eq_1, readN_go_succ]
    simp only [Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop.body, hnext, bind_ok,
      uncurry_apply_pair]
    revert hr
    cases hu : u.read hG with
    | ok q =>
      obtain ⟨b, u2⟩ := q
      rintro ⟨a, t2, hrd, hR, htu2⟩
      have hlen : acc.length < Usize.max := by scalar_tac
      obtain ⟨acc1, hacc1, hpush⟩ := push_ok acc a hlen
      simp only [hrd, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hpush]
      refine ih i' acc1 (acc'.push b) t2 u2 (by omega) ?_ ?_ htu2
      · simp [alloc.vec.Vec.length, hacc1] at hacc ⊢; omega
      · rw [hacc1, Array.toList_push]
        exact List.rel_append hrel (List.Forall₂.cons hR List.Forall₂.nil)
    | error f =>
      cases f with
      | error e => read_error_case
      | panic s => read_panic_case
```

After. The statement no longer quantifies over the number of reads left, and the proof gives the stop and one
step.

Sketch (proved; `Kit2.lean`, the section "Worked examples"):
```lean
theorem read_product_commitments_loop_same''
    (hc : Extracted.transcript.Hashable C H) {G₁ : Type} (hG : Midfall.Halo2.Hashable G₁)
    (RC : C → G₁ → Prop) (hread : ReadAs RelT RelIo RC (ti.read hc) hG) (n i : Usize)
    (acc : alloc.vec.Vec C) (acc' : Array G₁) (t : T) (u : Transcript)
    (hacc : acc.length ≤ i.val) (hrel : List.Forall₂ RC acc.val acc'.toList) (htu : RelT t u) :
    SameRun RelT
      (fun c (a : Array G₁) => List.Forall₂ RC c.permutation_product_commitments.val a.toList)
      (RelErr RelIo)
      (Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop F CS Repr Par VPar VG
        CRepr CRepr2 ti hc { start := i, «end» := n } t acc)
      (Transcript.readN.go hG u acc' (n.val - i.val)) := by
  rw [← usizeRange_length i n, readN_go_eq_foldlM,
    Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop]
  refine SameRun.pushLoop (RA := fun _ _ => True) ?_ ?_ (yields_range n _ i rfl)
    (List.forall₂_same.mpr fun _ _ => trivial) hrel (by rw [usizeRange_length]; scalar_tac) htu
  · rintro it it' t acc acc' hnext hrel
    simp only [Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop.body, hnext,
      bind_ok, uncurry_apply_pair]
    exact ⟨_, rfl, hrel⟩
  · rintro it it' a - t u acc hnext - htu hroom
    simp only [Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop.body, hnext,
      bind_ok, uncurry_apply_pair]
    rw [tmRead_run]
    refine StepRun.try_last (fun _ _ => rfl) (fun _ _ => rfl) conv_io (hread.at htu)
      fun a b t2 u2 hR htu2 => ?_
    obtain ⟨acc1, hacc1, hpush⟩ := push_ok acc a hroom
    simp only [hpush, bind_ok]
    exact ⟨_, rfl, rfl, htu2, a, hacc1, hR⟩
```

How to read the "after":
1. The `rw` turns the Reference's side into a `foldlM` over a list as long as the range, and unfolds the loop's
   definition to `loop body (it, t, acc)`. It does not unfold the body.
2. `SameRun.pushLoop` takes the stop case, the step, the iterator's fact (`yields_range`), the relation of the
   two lists (here trivial: the items are ignored), the two vectors, the room for the pushes, and the transcripts.
3. Each case opens the body with one `simp only`: the body's name, `hnext`, `bind_ok`, `uncurry_apply_pair`.
4. The step is a `?` on a read: `StepRun.try_last` with the read's fact. What is left is the push.

A second example, a pure loop over a slice, is `trash_loop_same'` in the same file: it re-proves `trash_loop_same`
(`Equivalence/Trash.lean:63`) with `SameV.loop_yields` and `yields_sliceIter`.

Measured, in lines of proof (the statement not counted):

| Loop | Before | After |
|---|---|---|
| `read_product_commitments_loop_same` | 31 (`Permutation.lean:123-153`) | 17 |
| `trash_loop_same` | 24 (`Trash.lean:80-103`) | 13 |

Removed from the first: the induction, `next_ge`/`next_lt`, `loop.eq_1`, the three-way split on the read (and
with it the two macros of `Permutation.lean:83-95`), the bound. Removed from the second: the induction, the
unfolding of `next`, the `drop` and `getElem` steps.

This is a reduction of about 45%. It is **not** the "half or fewer" of check G1 (§5). What is left is mostly the
long names (two lines for each `simp only`) and the facts about the body that no rule can know. A file-local
`open` of the function's namespace, or a macro for the opening `simp only`, would remove a few more lines; neither
was tried.

#### 2.0.5 The proof strategy for the kit itself

1. Create `Equivalence/Loops.lean` (from Appendix A: `Yields` to `yields_enumerate`, the loop rules, `loop_spec`,
   the two-stage form), `Equivalence/Bind.lean` (`bindRun` to `conv_io`, `StepRun.try_last`, `SameRun.lift_bind`),
   `Equivalence/RefShapes.lean` (the four rewrites of the Reference's shapes) and `Equivalence/Relations.lean`
   (Appendix B). Import them from `Equivalence.lean` after `Rules`.
2. Fill the five `sorry`:
   - `yields_intoIter`, `cons` case: the definition is a `match h : it.val with` (`IntoIter.lean:19`). After
     `unfold`, use `split`; the `[]` arm contradicts `hv`; in the `hd :: tl` arm, `injection` on the two equations
     of `it.val` gives the head and the tail.
   - `yields_enumerate`: induction on `Yields`; the count is `usizeOfNatD (c.val + k)`; `usize_add_ok`
     (`Equivalence/Rules.lean:72`) for `count + 1`.
   - `SameV.pushLoop`: as `SameRun.pushLoop`, from `SameV.loop_yields`, then `foldlM_push_eq_mapM`.
   - `foldlM_push_eq_mapM`: induction on the list, generalising `acc`.
   - `forIn_yield_run`: `List.forIn_yield_eq_foldlM` of Lean's library, if its form matches; else induction.
3. Add `SameV` and `SameRun` variants only when a slice needs one. Candidates seen while reading: a rule for a
   pure loop that leaves early (above); a `SameRun.pushLoop` whose result is a pair (S9, `read_phase`).
4. Re-prove `read_product_commitments_loop_same`, `trash_loop_same` and `gates_loop_same`
   (`Equivalence/Gates.lean:401`) in place, delete `read_error_case` and `read_panic_case`
   (`Equivalence/Permutation.lean:83, 92`) if no proof uses them any more, and measure (§6.4).

#### 2.0.6 Pitfalls

- **A generated `match` does not unify with a written one.** Never state a kit lemma with a `match` on an
  extracted type in its conclusion. Take the `match` as a function and ask for its equations (§2.0.3).
- **`simp only [X.body]` needs the `next` equation in the same call.** Without `hnext` the `match o with` stays
  stuck and `bind_ok` does not fire. If `simp` makes no progress, check that `hnext` is about the same `next`
  term as the body's (for a slice, `core.slice.iter.IteratorSliceIter.next`, with `T` implicit).
- **Tuples.** The loop's lambda is `fun (iter1, t1, acc1) => X.body … iter1 t1 acc1`. The rules are stated on
  `body (it, s)`; give `s` as a pattern in `rintro` (`⟨t, acc⟩`) so that the lambda reduces.
- **`RA` cannot be inferred when the items are ignored.** Give `(RA := fun _ _ => True)`.
- **The room for a push.** `push_ok` (`Equivalence/Rules.lean:36`) wants `acc.length < Usize.max`.
  `SameRun.pushLoop` carries it; with `SameRun.loop_yields` put `s.2.length + m ≤ …` in `Inv`.
- **`usize` may be 32 bits.** `UScalarTy.Usize.numBits` is the platform's. State bounds that hold for both.
- **Universe and `Type _`.** The kit is stated in `Type`; the extracted definitions are in `Type _` and are used
  at `Type` everywhere in `Equivalence/`. Keep it so.

#### 2.0.7 Done when

- The four files build; `lake build` is clean of `sorry`.
- `#print axioms` of `SameRun.loop_yields`, `SameV.loop_yields`, `StepRun.bind_try`, `SameRun.pushLoop` and of
  the three re-proved loops shows only `propext`, `Classical.choice`, `Quot.sound`. Add the kit's four theorems
  to `Checks.lean`.
- The measure of §6.4 is written in `EXTRACTION-PLAN.md` §5: lines before and after for the three loops.
- Decision 166 is logged in `PLAN.md` §3: the one-stage rule in place of the two stages, and what G1 measured.
- Budget: the kit is counted apart from the ratio (§3.2). If the three loops do not come out at 60% or less of
  their lines, stop and ask before starting M1.

### 2.1 S1: dictionaries and models

**Estimate: 400–600 lines, 1–2 sessions.** Dossier: `dossier-A.md`, part S1 (§9).

#### 2.1.1 What is being related

S1 has no translated function. It deals with the 27 axioms of `extraction/lean/Extracted/FunsExternal.lean`
and with the trait dictionaries. The axioms fall in three groups (checked by `grep` of each name in `Funs.lean`):

- **12 are called on the verifier's path** and need a model or a hypothesis: `Cursor.new` (`FunsExternal.lean:56`),
  `Cursor.get_ref` (64), `Cursor.position` (72), `io::Error::from(ErrorKind)` (81), `I64.unsigned_abs` (135),
  `Option`'s `eq` (143), `String::clone` (189), `String::from(&str)` (197), `CtOption.unwrap` (234),
  `CtOption.unwrap_or` (241), `msm_specific` (299), `pi_label` (306).
- **8 are only named** in a dictionary record: the seven `Debug::fmt` (46, 249, 257, 265, 273, 281, 290) and
  `Vec`'s `as_ref` (206, named at `Funs.lean:15195`). `#print axioms` lists them; no proof needs them.
- **7 are never mentioned** in `Funs.lean` and cannot appear in `#print axioms`.

An axiom and a call of it:

Tree: `extraction/lean/Extracted/FunsExternal.lean:233-234`
```lean
@[rust_fun "subtle::{subtle::CtOption<@T>}::unwrap"]
axiom subtle.CtOption.unwrap {T : Type _} : subtle.CtOption T → Result T
```

Tree: `extraction/lean/Extracted/Funs.lean:3329-3330`
```lean
    let co ← ffPrimeFieldInst.FieldInst.invert f
    let t ← subtle.CtOption.unwrap co
```

What the Reference does at the same place:

Tree: `Midfall/Reference/Exec/Logup.lean:286-288`
```lean
    let partials ← mapExceptArray (fun f => match invert f with
        | none => .error (Fault.panic "proofs/src/plonk/logup.rs:460")
        | some fi => .ok (product * fi)) withBeta
```

The style of a model, from decision 149:

Tree: `extraction/lean/Extracted/FunsExternal.lean:176-182`
```lean
def Pair.Insts.CoreCmpPartialEqPair.eq
  {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq U U)
  (cmpPartialEqInst1 : core.cmp.PartialEq T T) (self other : U × T) :
  Result Bool := do
  -- A model (the file's header): `self.0 == other.0 && self.1 == other.1`.
  let b ← cmpPartialEqInst.eq self.1 other.1
  if b then cmpPartialEqInst1.eq self.2 other.2 else ok false
```

#### 2.1.2 What to state

There is no equivalence theorem in S1. There are four deliverables.

**(a) Models for the called axioms**, in `FunsExternal.lean`, each in place of the axiom of the same name, with
the same attribute and the same implicit arguments. Otherwise `#print axioms` on the final theorem lists them.

Sketch (unchecked; from the dossier):
```lean
def core.io.cursor.Cursor.new {T : Type _} (inner : T) : Result (core.io.cursor.Cursor T) :=
  ok { inner, pos := 0#u64 }
def core.io.cursor.Cursor.get_ref {T : Type _} (c : core.io.cursor.Cursor T) : Result T := ok c.inner
def core.io.cursor.Cursor.position {T : Type _} (c : core.io.cursor.Cursor T) : Result Std.U64 := ok c.pos
def subtle.CtOption.unwrap {T : Type _} (c : subtle.CtOption T) : Result T :=
  if c.is_some.val = 1#u8 then ok c.value else fail .panic
def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type _} (inst : core.cmp.PartialEq T T)
    (a b : Option T) : Result Bool :=
  match a, b with
  | some x, some y => inst.eq x y
  | none, none => ok true
  | _, _ => ok false
```

The others, in words: `unwrap_or c d` is `if c.is_some.val = 1 then c.value else d` (or the dictionary's
`conditional_select`, which then needs a clause in `FieldAs`: a choice to log); `unsigned_abs x` is the `U64` of
`x.val.natAbs` (needs a proof of the bound; Aeneas's library has none); `io::Error::from k` stores the place of
`k` in Rust's `ErrorKind` (`NotFound` 0, `UnexpectedEof` 37, `Other` 42, counted in `Types.lean:30-73`);
`String::clone s` is `ok s`; `pi_label` is `ok (.Custom "π")`; `Vec`'s `as_ref` is the vector as a slice.
`msm_specific` is the fold of patch 05's generic branch, written with the group dictionary's own operations.
While it stays an axiom, `MsmAs` can be assumed but never proved, so the instantiated final theorem (§3.5)
needs this model.

**(b) The field hypothesis, grown.** `FieldAs` (`Equivalence/Expressions.lean:52`) has twelve fields today:
`zero`, `one`, `delta`, `add`, `neg`, `sub`, `sub_val`, `mul`, `mul_val`, `mul_assign`, `square`, `pow`. The
slices after S1 need fourteen more.

Sketch (checked; `Sketches.lean`, as a separate structure `FieldMore`, to be merged into `FieldAs`):
```lean
structure FieldMore {F Repr : Type} {p : ℕ} [Fact (Nat.Prime p)] (pf : Extracted.ff.PrimeField F Repr)
    (RF : F → Midfall.Fr p → Prop) (numBits : Nat) : Prop where
  add_val : ∀ {a a' b b'}, RF a a' → RF b b' →
    ∃ c, pf.FieldInst.coreopsarithAddInst.add a b = .ok c ∧ RF c (a' + b')
  add_assign : ∀ {a a' b b'}, RF a a' → RF b b' →
    ∃ c, pf.FieldInst.coreopsarithAddAssignInst.add_assign a b = .ok c ∧ RF c (a' + b')
  add_assign_ref : ∀ {a a' b b'}, RF a a' → RF b b' →
    ∃ c, pf.FieldInst.coreopsarithAddAssignSelfSharedSelfInst.add_assign a b = .ok c ∧ RF c (a' + b')
  sub_assign : ∀ {a a' b b'}, RF a a' → RF b b' →
    ∃ c, pf.FieldInst.coreopsarithSubAssignInst.sub_assign a b = .ok c ∧ RF c (a' - b')
  clone : ∀ a, pf.FieldInst.corecloneCloneInst.clone a = .ok a
  eq : ∀ {a a' b b'}, RF a a' → RF b b' →
    pf.FieldInst.corecmpEqInst.partialEqInst.eq a b = .ok (decide (a' = b'))
  ne : ∀ {a a' b b'}, RF a a' → RF b b' →
    pf.FieldInst.corecmpEqInst.partialEqInst.ne a b = .ok (decide (a' ≠ b'))
  default : ∃ d, pf.FieldInst.coredefaultDefaultInst.default = .ok d ∧ RF d 0
  invert_ok : ∀ {a a'}, RF a a' → a' ≠ 0 →
    ∃ c, pf.FieldInst.invert a = .ok c ∧ c.is_some.val = 1#u8 ∧ RF c.value a'⁻¹
  invert_zero : ∀ {a}, RF a 0 → ∃ c, pf.FieldInst.invert a = .ok c ∧ c.is_some.val = 0#u8
  from_u64 : ∀ n : Std.U64, ∃ c, pf.coreconvertFromSelfU64Inst.from n = .ok c ∧ RF c (n.val : Midfall.Fr p)
  from_u128 : ∀ n : Std.U128, ∃ c, pf.from_u128 n = .ok c ∧ RF c (n.val : Midfall.Fr p)
  num_bits : ∃ n, pf.NUM_BITS = .ok n ∧ n.val = numBits
  repr : ∀ {a a'}, RF a a' → ∃ r s, pf.to_repr a = .ok r ∧
    pf.coreconvertAsRefSelf_ReprSliceU8Inst.as_ref r = .ok s ∧ RelBytes s.val (Midfall.frToRepr a')
```

Why each: `add_val` S3, S8 (by-value `+`); the three `…assign` at `Funs.lean:2073, 3427, 3363, 2329` (S5, S7);
`clone` everywhere a field value is copied; `eq` S11 (`position`, `set_eval`), `ne` at 11547 (S3);
`default` at 13161 (S11); `invert_…` at 3329, 3622, 11700, 14707 (S3, S5, S11); `from_u64` S3; `from_u128` at
7573 (S9); `num_bits` and `repr` at 11462–11478 (`truncate`, S3). `clone` is an **equality**: Aeneas's own
lemmas on `to_vec` and `from_elem` ask `clone x = ok x`, and the field is `Copy` in Rust. `eq` forces `RF` to be
functional (`RF a a'` and `RF a a''` give `a' = a''`); `RF := Eq` satisfies everything. `invert_zero` says
nothing of the value: a `CtOption` holds one even when `is_some` is 0.

**(c) New hypotheses on the group, the commitment and the pairing.**

Sketch (unchecked; names of the dictionary fields from the dossier):
```lean
structure GroupAs (gd : Extracted.group.Group G F R) (RG : G → G₁ → Prop) : Prop where
  generator : ∃ g, gd.generator = .ok g ∧ RG g P.g₁
  neg : ∀ {a a'}, RG a a' → ∃ c, gd.coreopsarithNegInst.neg a = .ok c ∧ RG c a'⁻¹
  clone : ∀ a, gd.corecloneCloneInst.clone a = .ok a
  eq : ∀ {a a' b b'}, RG a a' → RG b b' → gd.corecmpEqInst.partialEqInst.eq a b = .ok (decide (a' = b'))
  -- for the model of `msm_specific` only: identity, add_assign, scalar multiplication

/-- What `prepare_owned` needs of the commitment type: nothing about the group. -/
structure CommitAs (cb : Extracted.poly.commitment.CommitmentBounds C F R) : Prop where
  clone : ∀ a, cb.corecloneCloneInst.clone a = .ok a
  default : ∃ d, cb.coredefaultDefaultInst.default = .ok d
```

`PairingAs ke` says: for related points, `ke.pairing_check l r s n` is `.ok` of the Reference's test
`e(l, s) + e(r, n) = 0` (`Midfall/Reference/Exec/Kzg/Msm.lean:273-276`). The order of the four arguments
matters (`Funs.lean:15110-15111`). `MsmAs` becomes a theorem from `GroupAs` once `msm_specific` is a model;
the model keeps zero scalars and the Reference drops them, which `gsmul_zero`
(`Midfall/Reference/Exec/Kzg/GSMul.lean:53`) closes.

**(d) The model dictionaries**, and a proof of each hypothesis for them with `RF := Eq`: `frDict p`,
`groupDict G₁`, `kzgDict`, `hashDict H`. This shows that the hypotheses can be satisfied.

Sketch (unchecked):
```lean
theorem fieldAs_frDict (p : ℕ) [Fact (Nat.Prime p)] (delta : Midfall.Fr p) :
    FieldAs (frDict p delta) (fun a b => a = b) delta
```

#### 2.1.3 The proof strategy

1. Replace the axioms one by one. After each, `lake build` (it rebuilds `Funs.lean`: minutes). Keep the name,
   the attribute, the implicit arguments and the universe levels, or `Funs.lean` stops compiling.
2. Unfold a model in a proof as `get_any_query_index_same` unfolds the tuple's `eq`: see `advice_pair_eq`
   (`Equivalence/Queries.lean:126`). For `Option`'s `eq` on `usize`, `usize_eq_iff` (`Queries.lean:105`).
   For `CtOption.unwrap`, the model for the proof is `unwrap_same` (`Equivalence/Expressions.lean:172`).
3. Add the fields to `FieldAs`. No theorem builds a `FieldAs` value today (only projections are used), so
   nothing breaks.
4. Write the dictionaries by hand. `Funs.lean` has **no** generated record for `ff.Field`, the transcript, the
   scheme, the guard, `Hashable`, `Sampleable` or `KzgEngine`. `ff.Field` has 32 fields; a method that the
   verifier never calls can be `fun _ => .fail .panic`, and `FieldAs` is still provable.
5. `kzgDict.multi_prepare` is the translated function (`Funs.lean:14804`) partially applied. The trait takes the
   `Hash` dictionary then the `Ord` dictionary (`Types.lean:843-844`); the function takes them in the other order
   (`Funs.lean:14820-14821`). Write the lambda; an eta-reduction does not type-check.

#### 2.1.4 Pitfalls

- **Three dictionary paths lead to the field**, not two: `…WithSmallOrderMulGroup….PrimeFieldInst.FieldInst` in
  `plonk`, `KzgEngineInst.ffPrimeFieldInst` in the multi-open, and `ffFromUniformBytes…Inst.PrimeFieldInst`, used
  once, for `from_u128` (`Funs.lean:7573`). The generic theorem needs `FieldAs` for the first two with the same
  `RF`, and the one clause `from_u128` for the third.
- **`Hashable.read`, `to_input` and `Sampleable.sample` quantify over any type** (`Types.lean:677-690`), and
  `alloc.io.read.Read` is an empty structure. A hypothesis is easy: state it at the one instance used. A *model*
  dictionary must define `read` for every type; the way out is a classical test `if h : T2 = Cursor (Vec U8)`.
  It is noncomputable, which is fine for a satisfiability proof. Not tried.
- **Names that are easy to mistype**: `coreconvertFromSelfU64Inst.«from»`,
  `alloc.string.String.Insts.CoreConvertFromShared0Str` (digit 0), `coreconvertAsRefSelf_ReprSliceU8Inst`.
- **Constants are computations**: `ZERO : Result Self`. Each use is a bind; rewrite `FieldAs.zero` under it.
- **The models are trusted text.** Each one is a claim about a Rust library function. Keep them one line where
  possible, and list them in `extraction/README.md`.

#### 2.1.5 Done when

- No axiom of the first group is left: `grep -c '^axiom' Extracted/FunsExternal.lean` gives 15 (or 14 if `as_ref`
  is modelled too).
- `fieldAs_frDict`, `groupAs_groupDict`, `pairingAs_kzgDict` (new names) are proved; `#print axioms` of each
  shows Lean's three only.
- `lake env lean Checks.lean` still passes; `UNTRANSLATED` in `tools/gates.py` is unchanged.
- Budget: S1 relates no Rust line, so it is counted apart, like the kit. Stop and ask if it passes 800 lines.

### 2.2 S2: the transcript

**Estimate: 400–500 lines, 1–2 sessions.** 55 Rust lines. Dossier: `dossier-A.md`, part S2.

#### 2.2.1 What is being related

| Extracted (`Funs.lean`) | Reference (`Midfall/Reference/Exec/Transcript.lean`) |
|---|---|
| `CircuitTranscript…init_from_bytes` (15138) | `Transcript.initFromBytes` (140), `initWithHash` (145) |
| `…squeeze_challenge` (15153) | `Transcript.squeezeChallenge` (166), `tmSqueezeChallenge` (208) |
| `…common` (15168) | `Transcript.common` (150), `tmCommon` (222) |
| `…read` (15185) | `Transcript.read` (175), `tmRead` (215) |
| `…assert_empty` (15221) | `Transcript.assertEmpty` (189) |
| `transcript.read_n` (2666; loop 2651, body 2627) | `Transcript.readN` (196), `tmReadN` (227) |
| `plonk.read_values` (2680), `poly.kzg.read_evals` (13808) | `tmReadN` (both are aliases of `read_n`) |

The prefix of the five methods is `transcript.CircuitTranscript.Insts.Midnight_proofsTranscriptTranscript.`

Tree: `extraction/lean/Extracted/Funs.lean:15193-15203`
```lean
  let (r, c) ←
    HashableInst.read (core.io.cursor.Cursor.Insts.AllocIoReadRead
      (alloc.vec.Vec.Insts.CoreConvertAsRefSlice Std.U8 alloc.alloc.Global))
      self.buffer
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, self1) ←
      transcript.CircuitTranscript.Insts.Midnight_proofsTranscriptTranscript.common
        TranscriptHashInst HashableInst { self with buffer := c } val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
```

Tree: `Midfall/Reference/Exec/Transcript.lean:175-184`
```lean
def Transcript.read {T : Type} (h : Hashable T) (t : Transcript) :
    Except Fault (T × Transcript) :=
  match bytesTake t.buffer t.pos h.width with
  | none => .error (Fault.error (Error.transcript IoErrorKind.unexpectedEof))
  | some repr =>
      match h.readRepr? repr with
      | none => .error (Fault.error (Error.transcript IoErrorKind.other))
      | some val =>
          let t2 := { t with pos := t.pos + h.width, log := t.log.push (h.width, repr) }
          .ok (val, t2.common h val)
```

The codecs (`Hashable` for the point and the scalar), the hasher (`TranscriptHash` for Keccak) and the sampler
are **not extracted**. They enter as hypotheses on the dictionaries.

#### 2.2.2 The statements

The relation of the two transcripts, and the three leaf hypotheses.

Sketch (checked; `Sketches.lean`):
```lean
def RelBytes (v : List Std.U8) (b : Midfall.Bytes) : Prop :=
  v.map (fun x => x.val) = b.data.toList.map (fun x => x.toNat)

structure RelCT {H I O : Type} (RH : H → Midfall.Bytes → Prop) (Hfun : Midfall.Bytes → Midfall.H256)
    (t : Extracted.transcript.CircuitTranscript H I O) (u : Transcript) : Prop where
  state : RH t.state u.state
  buffer : RelBytes t.buffer.inner.val u.buffer
  pos : t.buffer.pos.val = u.pos
  bound : u.pos ≤ u.buffer.size
  hash : u.hash = Hfun

structure HashAs {H I O : Type} (th : Extracted.transcript.TranscriptHash H I O)
    (RH : H → Midfall.Bytes → Prop) (RI : I → Midfall.Bytes → Prop) (RO : O → Midfall.Bytes → Prop)
    (Hfun : Midfall.Bytes → Midfall.H256) : Prop where
  init : ∃ s, th.init = .ok s ∧ RH s Midfall.Bytes.empty
  absorb : ∀ {s b i j}, RH s b → RI i j → ∃ s', th.absorb s i = .ok s' ∧ RH s' (ByteArray.append b j)
  squeeze : ∀ {s b}, RH s b → ∃ o s', th.squeeze s = .ok (o, s') ∧
    RO o (Midfall.wordToBytesBE (Hfun b)) ∧ RH s' (Midfall.wordToBytesBE (Hfun b))
```

`HashableAs hd th RI RelIo R h` has four fields (in `Sketches.lean`, checked): `to_input` (the dictionary's
`to_input` is `h.toInput`), `read_short` (when `bytesTake` is `none`, the read returns an `Err` related to
`unexpectedEof`), `read_bad` (when `h.readRepr?` is `none`, an `Err` related to `other`), `read_ok` (a related
value, the same buffer, the position moved by `h.width`). `SampleAs sd th RO RF` says that `sample` of a 32-byte
digest is `frOfDigest (bytesToWordBE d)`.

Why each clause of `RelCT`: `state` and `buffer` are the data; `pos` is the cursor; `bound` is needed by
`assert_empty`, which casts the `u64` position to `usize` (`Funs.lean:15233`) and compares it with the length: on
a 32-bit `usize` the cast keeps the value only below the length; `hash` is needed by `squeeze_challenge`: the
Reference carries its hash function in the transcript (`Transcript.lean:126`), Rust in the dictionary. The log
of the Reference is not related: Rust has none.

The theorems. `SameM` does not fit a function that cannot return `Err`, so two new shapes are needed.

Sketch (checked; `Sketches.lean`):
```lean
def SameS {τ α β : Type} (RelT : τ → Transcript → Prop) (R : α → β → Prop) (x : τ → Result (α × τ))
    (y : TranscriptM β) : Prop :=
  ∀ t u, RelT t u → match y.run u with
    | .ok (b, u') => ∃ a t', x t = .ok (a, t') ∧ R a b ∧ RelT t' u'
    | .error _ => ∃ e, x t = .fail e

def SqueezeAs {T H I O F : Type} {p : ℕ} [Fact (Nat.Prime p)] (ti : Extracted.transcript.Transcript T H I O)
    (RelT : T → Transcript → Prop) (RF : F → Midfall.Fr p → Prop)
    (sd : Extracted.transcript.Sampleable F H) : Prop :=
  SameS RelT RF (ti.squeeze_challenge sd) tmSqueezeChallenge

def CommonAs {T H I O α β : Type} (ti : Extracted.transcript.Transcript T H I O)
    (RelT : T → Transcript → Prop) (RelIo : _root_.core.io.error.Error → IoErrorKind → Prop)
    (R : α → β → Prop) (hd : Extracted.transcript.Hashable α H) (h : Midfall.Halo2.Hashable β) : Prop :=
  ∀ {a b}, R a b → SameM RelT (fun _ _ => True) (RelIoErr RelIo) (fun t => ti.common hd t a) (tmCommon h b)
```

Sketch (unchecked): the six theorems of the slice, for the `CircuitTranscript` dictionary `ctDict th`
(a new definition: the record is not generated, §2.1.3).
```lean
theorem circuitTranscript_readAs (hH : HashAs th RH RI RO Hfun) (hd' : HashableAs hd th RI RelIo R h) :
    ReadAs (RelCT RH Hfun) RelIo R ((ctDict th).read hd) h
theorem circuitTranscript_squeezeAs (hH : HashAs th RH RI RO Hfun) (hs : SampleAs sd th RO RF) :
    SqueezeAs (ctDict th) (RelCT RH Hfun) RF sd
theorem circuitTranscript_commonAs (hH : HashAs th RH RI RO Hfun) (hd' : HashableAs hd th RI RelIo R h) :
    CommonAs (ctDict th) (RelCT RH Hfun) RelIo R hd h
theorem init_from_bytes_same (hH : HashAs th RH RI RO Hfun) (hb : RelBytes bytes.val b) :
    ∃ t, init_from_bytes th bytes = .ok t ∧ RelCT RH Hfun t (Transcript.initWithHash Hfun b)
theorem assert_empty_same (htu : RelCT RH Hfun t u) : match u.assertEmpty with
    | .ok () => ∃ t', assert_empty th t = .ok (.Ok (), t')
    | .error (.error e) => ∃ e' t', assert_empty th t = .ok (.Err e', t') ∧ RelIoErr RelIo e' e
    | .error (.panic _) => False
theorem read_n_same (hr : ReadAs RelT RelIo R (ti.read hd) h) (n : Usize) :
    SameM RelT (fun v (a : Array β) => List.Forall₂ R v.val a.toList) (RelIoErr RelIo)
      (fun t => Extracted.transcript.read_n ti hd t n) (tmReadN h n.val)
```

`read_n_same` is generic in the transcript dictionary; `read_values` and `read_evals` follow by unfolding.

#### 2.2.3 The proof strategy

`circuitTranscript_readAs`:
1. `intro t u htu`; `rw [tmRead_run]` (`Equivalence/Same.lean:71`). The goal is a `SameRun` against `u.read h`.
2. Unfold `Transcript.read`; split on `bytesTake u.buffer u.pos h.width`; rewrite `u.pos` with `htu.pos`.
3. `none`: `read_short` gives the call; `simp only` with `branch`, `from_residual` and `core.convert.FromSame`
   (here the error is not converted: the `?` is inside a function that returns `io::Error`).
4. `some repr`, `readRepr? = none`: the same with `read_bad`.
5. `some val`: `read_ok` gives the value and the new cursor. Unfold the extracted `common`: `to_input`, then
   `absorb` at `htu.state`. Build `RelCT`: `state` from `absorb`, `buffer` from `c'.inner = c.inner`, `pos` from
   `read_ok`, `bound` from `bytesTake_bound` (`Midfall/Reference/Calldata/Codec.lean:959`), `hash` unchanged.

`read_n_same`: the loop is `read_product_commitments_loop` without the conversion of the error. With the kit it
is `SameRun.pushLoop` at `yields_range`, with `readN_go_eq_foldlM`, as in §2.0.4. The `?`-free error branch is a
plain `match`: split on the read's three cases by hand, or state a `StepRun` rule without `conv`.

`squeeze_challenge`: unfold; `HashAs.squeeze`; `SampleAs` with `natToBytesBE_size`
(`Midfall/Reference/Calldata/Codec.lean:1294`) for the 32 bytes. `assert_empty`: the three `Cursor` models, the
cast, then the model of `io::Error::from`.

How the callers use `CommonAs`: `common` always returns `Ok ()` (`Funs.lean:15180`) and `tmCommon` cannot fail.
After rewriting with the fact, the `?` of the caller sees `Continue`; its `Break` arm is dead. With the kit:
`SameRun.bind_try`, where the error case of `h` is empty.

#### 2.2.4 Pitfalls

- **Two `Transcript`s and two `Hashable`s are in scope**: the dictionary `Extracted.transcript.Transcript` and
  the state `Midfall.Halo2.Transcript`. Write the extracted ones in full, as `Equivalence/Permutation.lean` does.
- **Do not name a variable `transcript`**: it hides the namespace.
- **`core.io.cursor.Cursor` is at the root**, not in `Extracted` (it is a model of `TypesExternal.lean:40`).
  Write `_root_.core.io.cursor.Cursor`. Found when checking `Sketches.lean`.
- **A cast lemma is missing**: a `u64` cast to `usize` keeps its value when it is at most `Usize.max`.
  `cast_u64_val` (`Equivalence/Rules.lean:91`) is the other direction.
- **`Midfall/Reference/Exec/TranscriptLog.lean` has the run lemmas** `tmCommon_run_fields` (438) and
  `tmSqueeze_run_fields` (444), but the file is long to import. Local copies next to `tmRead_run` may be better.
- **The transcript after an error** is not related: `SameRun` asks nothing of it. Do not try to prove more.

#### 2.2.5 Done when

- The six theorems are proved, in a new `Equivalence/Transcript.lean`; `Sketches.lean`'s definitions are in it or
  in `Same.lean`.
- `#print axioms circuitTranscript_readAs` shows Lean's three, plus `Vec`'s `as_ref` if it was left an axiom
  (then add it to `MAY_NAME` in `tools/gates.py`, §6.6).
- Budget: 55 Rust lines; at 10 lines per line the slice file may have 550 lines. Check G2 (§5).

### 2.3 S3: field arithmetic and the domain

**Estimate: 700–900 lines, 2 sessions.** 171 Rust lines. Dossier: `dossier-B.md`, part S3.

#### 2.3.1 What is being related

| Extracted (`Funs.lean`, line of the `def`) | Reference |
|---|---|
| `compute_inner_product` (9149) | `computeInnerProduct` (`Exec/Arith.lean:195`) |
| `rotate_omega` (2835) | `rotateOmega` (`Exec/Domain.lean:235`) |
| `get_omega` (2823), `get_omega_inv` (2811) | `getOmega` (211), `getOmegaInv` (216) |
| `get_quotient_poly_degree` (8148) | `getQuotientPolyDegree` (222) |
| `l_i_range_between` (3728; 2 loops) | `lIRange` (`Exec/Domain.lean:256`) |
| `eval_polynomial_seq` (12036) | `evalPolynomial` (`Exec/Arith.lean:176`) |
| `inner_product` (11405), `evals_inner_product` (10995) | `innerProduct` (357), `evalsInnerProduct` (381) |
| `truncate` (11457), `truncated_powers_vec` (11521) | `truncate` (319), `truncatedPowers` (342) |
| `lagrange_interpolate` (11967; 59 Rust lines, 10 loops) | `lagrangeInterpolate` (283); helpers at 136, 237, 248, 253 |

The slice has 19 loops. The sharpest difference is the inversion. Rust inverts each element; the Reference
calls Montgomery's batched inversion on the whole array.

Tree: `extraction/lean/Extracted/Funs.lean:3622-3632`
```lean
    let co ←
      ffWithSmallOrderMulGroupFClause0_Clause0_Repr3Inst.PrimeFieldInst.FieldInst.invert
        result
    let t2 ←
      ffWithSmallOrderMulGroupFClause0_Clause0_Repr3Inst.PrimeFieldInst.FieldInst.ZERO
    let t3 ←
      subtle.CtOption.unwrap_or
        ffWithSmallOrderMulGroupFClause0_Clause0_Repr3Inst.PrimeFieldInst.FieldInst.subtleConditionallySelectableInst
        co t2
    let results1 ← alloc.vec.Vec.push results t3
    let r1 ← r + 1#i32
```

Tree: `Midfall/Reference/Exec/Domain.lean:256-263`
```lean
def EvaluationDomain.lIRange (d : EvaluationDomain F) (x xn : F) (rotations : List Int) :
    Array F :=
  -- domain.rs:456-464
  let results := (batchInvert ((rotations.map fun r =>
      x - d.rotateOmega 1 (Rotation.value r))).toArray).1.toList
  -- domain.rs:466-470
  let common := (xn - 1) * d.barycentricWeight
  (List.zipWith (fun res r => d.rotateOmega (res * common) (Rotation.value r)) results rotations).toArray
```

The lemma that joins them is already in the main library:

Tree: `Midfall/Proofs/Algebra/Field/Interpolation.lean:74-75`
```lean
theorem batchInvert_eq [Field F] [DecidableEq F] (xs : Array F) :
    (batchInvert xs).1.toList = xs.toList.map (·⁻¹) := by
```

#### 2.3.2 The statements

The functions of this slice are total in the Reference (or panic on the same test as Rust), so the easiest
form is "Rust returns a value related to the Reference's".

Sketch (checked; `Sketches.lean`):
```lean
structure RelDomain {F : Type} {p : ℕ} (RF : F → Midfall.Fr p → Prop)
    (d : Extracted.poly.domain.EvaluationDomain F) (d' : EvaluationDomain (Midfall.Fr p)) : Prop where
  n : d.n.val = d'.n
  quotientPolyDegree : d.quotient_poly_degree.val = d'.quotientPolyDegree
  omega : RF d.omega d'.omega
  omegaInv : RF d.omega_inv d'.omegaInv
  barycentricWeight : RF d.barycentric_weight d'.barycentricWeight

theorem rotate_omega_same {F Repr : Type} {p : ℕ} [Fact (Nat.Prime p)]
    (w : Extracted.ff.WithSmallOrderMulGroup F Repr 3#u8) (RF : F → Midfall.Fr p → Prop)
    {delta : Midfall.Fr p} (hF : FieldAs w.PrimeFieldInst RF delta)
    (d : Extracted.poly.domain.EvaluationDomain F) (d' : EvaluationDomain (Midfall.Fr p))
    (hd : RelDomain RF d d') (v : F) (v' : Midfall.Fr p) (hv : RF v v')
    (r : Extracted.poly.Rotation) (r' : Rotation) (hr : RelRot r r') :
    ∃ c, d.rotate_omega w v r = .ok c ∧ RF c (d'.rotateOmega v' r')

theorem l_i_range_between_same {F Repr : Type} {p : ℕ} [Fact (Nat.Prime p)]
    (w : Extracted.ff.WithSmallOrderMulGroup F Repr 3#u8) (RF : F → Midfall.Fr p → Prop)
    {delta : Midfall.Fr p} {numBits : Nat} (hF : FieldAs w.PrimeFieldInst RF delta)
    (hF' : FieldMore w.PrimeFieldInst RF numBits)
    (d : Extracted.poly.domain.EvaluationDomain F) (d' : EvaluationDomain (Midfall.Fr p))
    (hd : RelDomain RF d d') (x xn : F) (x' xn' : Midfall.Fr p) (hx : RF x x') (hxn : RF xn xn')
    (start stop : Std.I32) (hwin : stop.val - start.val ≤ 2 ^ 31) :
    ∃ v, d.l_i_range_between w x xn start stop = .ok v ∧
      List.Forall₂ RF v.val
        (d'.lIRange x' xn' ((List.range (stop.val - start.val).toNat).map fun i => start.val + i)).toList
```

Hypotheses of `l_i_range_between_same`: `hF'` for `invert` and `ZERO` (the per-element inversion); `hwin` because
Rust computes `start + i as i32` with a cast that keeps the low 32 bits and a checked sum
(`Funs.lean:3671-3672`): the cast is exact only below `2^31`. The Reference takes a list of rotations; the
theorem fixes it to the list its two callers build (`Verifier.lean:300-302` and `:922-927`).

The other statements (unchecked sketches, in words):
- `compute_inner_product_same`, `inner_product_same`, `evals_inner_product_same`: `SameV` with `Forall₂ RF` on
  the vectors. Both sides panic on the same test (unequal lengths, empty input, a short row).
- `eval_polynomial_seq_same`: against `evalPolynomial 1 c x`.
- `truncate_same`: under `numBits ≤ 512` (Rust indexes the bytes one by one; `List.take` clamps).
- `lagrange_interpolate_same`: `SameV (Forall₂ RF)` against `lagrangeInterpolate points evals`.

#### 2.3.3 The proof strategy

Order: `compute_inner_product` first (the easiest, one loop with `massert`), then `eval_polynomial_seq` (the
most isolated), `rotate_omega`, `l_i_range_between`, the two inner products, `truncate`, and
`lagrange_interpolate` last.

1. **Import the Reference-side lemmas.** No file of `Equivalence/` imports `Midfall.Proofs` yet. Import
   `Midfall.Proofs.Algebra.Field.Interpolation` and use: `batchInvert_eq` (74), `reshape_map` (82),
   `steps_eval` (115), `others_length` (144), `go_eval` (166), `evalPolynomial_one` (196), `dup_iff` (207).
   With them, what is left for `lagrange_interpolate` is the extracted side: ten loop invariants.
2. **`rotate_omega`.** Split on the sign as `Funs.lean:2843` does; `RelRot` (`Equivalence/Queries.lean:47`)
   turns it into the Reference's test. Positive branch: `IScalar.hcast_val_eq` (Aeneas,
   `Std/Scalar/Casts.lean:328`), then `hF.pow`, then `hF.mul_assign`. Negative branch: the model of
   `I64.unsigned_abs` (S1), then the same. No bound: for `i32::MIN` both sides give `2^31`.
3. **`l_i_range_between`.** Loop 0 is a `while r < end` without iterator: use `loop_spec`, or state the
   invariant by hand ("the vector holds the inverses for `start..r`"). Loop 1 walks `0..len` and writes in
   place. `r + 1` never overflows (the body runs under `r < end`). Loop 1 passes a domain record rebuilt from
   14 fields; it is `self` by `rfl`: state the loop lemma with `self.n self.k …` as arguments.
4. **Inverse or zero.** State one lemma for `invert` followed by `unwrap_or … ZERO`:
   `RF a a' → ∃ c, … = .ok c ∧ RF c a'⁻¹` (Lean has `0⁻¹ = 0`). The model of `CtOption` then stays out of every
   later proof.
5. **`evals_inner_product`** writes in place with `index_mut`. Invariant at index `i`: the vector is the
   `zipWith` of the first `i` items followed by the old values, same length. Aeneas:
   `Vec.index_mut_usize_spec` (`Std/Alloc/Vec.lean:236`), made an equation by `spec_eq_ok`
   (`Equivalence/Rules.lean:47`).
6. **`truncate`.** Horner in the field against one `Nat.cast`: `bytesToNatLE_toList_foldl`
   (`Midfall/Reference/Common/Bytes.lean:230`) is already a fold over the reversed list.
7. **`lagrange_interpolate`.** (a) The distinctness test: Rust checks every pair `i < j` with `ne`; the
   Reference uses `erase`/`contains`; both are "not `Nodup`" (`dup_iff` for the Reference's form). (b) The
   denominators: `batchInvert_eq` and `reshape_map`. (c) The main loop: Rust has a counter `d` where the
   Reference zips; invariant `d = k` if `k ≤ j`, else `k - 1`. (d) The Reference has a second shape test
   (`Arith.lean:263-264`) that patch 04 dropped from Rust. The proof must show it never fires (`steps_eval`),
   or `SameV` is false.

#### 2.3.4 Pitfalls

- **Two axioms block the slice** until S1 models them: `I64.unsigned_abs` and `CtOption.unwrap_or`.
- **`clone` must be an equality.** `from_elem_global` (`Funs.lean:11004, 11999`) is specified in Aeneas by
  `alloc.vec.from_elem_global_spec` (`Std/Alloc/Vec.lean:413-418`), which asks `clone x = ok x`.
- **A loop function and its body take the same arguments in different orders**: compare
  `lagrange_interpolate_loop3_loop0` (`Funs.lean:11860`) with its body (11825). Let unification fill them:
  `simp only [X_loop]`, never a hand-written application.
- **Loop 1 of `l_i_range_between` has 19 explicit arguments** (`Funs.lean:3709-3715`).
- **`Arith.lean` is generic in a field `F`**; `truncate` and `truncatedPowers` are stated for `Fr p` only.
- **`«end»`** is a keyword: the argument is written `(«end» : Std.I32)`.

#### 2.3.5 Done when

- Twelve theorems `…_same` in a new `Equivalence/Arith.lean` and `Equivalence/Domain.lean`.
- `#print axioms` of each shows Lean's three (after S1; before it, `unsigned_abs` and `unwrap_or` appear, which
  the gate refuses).
- Budget: 171 Rust lines; stop and ask above 1,700 lines. If `lagrange_interpolate` alone passes 600 lines,
  stop: it is called once, by the multi-open (`Funs.lean:14692`), and could move behind `MultiPrepareAs`.

### 2.4 S4: the key's functions

**Estimate: 900–1,200 lines, 2–3 sessions.** 305 Rust lines, 17 loops. Dossier: `dossier-B.md`, part S4.

#### 2.4.1 What is being related

Pure functions of the constraint system, on `usize`. None uses the field, except to clone an expression.

| Extracted (`Funs.lean`, line of the `def`) | Reference (`Exec/Circuit.lean`) |
|---|---|
| `Expression.degree` (816) | `Expression.degree` (543) |
| `has_simple_selector_col` (918) | `hasSimpleSelectorCol` (1192) |
| `num_simple_selectors` (962) | `numSimpleSelectors` (1204) |
| `num_phases` (1248), `phase_of` (1261) | `phases` (1524) |
| `required_degree`, trash (1301), permutation (1312) | `requiredDegree` (1064), (857) |
| `lookup_degree` (1391), `max_degree_or_one` (1480) | `maxDegreeNested` (876), `maxDegreeFlat` (886) |
| `next_power_of_two` (1429) | `nextPowerOfTwo` (896) |
| `nb_parallel_lookups_per_chunk` (1434) | `nbParallelLookupsPerChunk` (952) |
| `degree_batched_argument` (1496) | `degreeBatchedArgument` (973) |
| `BatchedArgument.num_chunks` (1702) | `LogupBatchedArgument.numChunks` (994) |
| `ConstraintSystem.degree` (1670) | `ConstraintSystem.degree` (1544) |
| `blinding_factors` (1942) | `blindingFactors` (1588) |
| `chunk_by_degree` (3103) | `chunkByDegree` (1016), `rustChunks` (905) |
| `ChunkedArgument.num_chunks` (3134) | `LogupChunkedArgument.numChunks` (1027) |
| `VerifyingKey.n` (3543), `num_fixed_columns` (2004) | `VerifyingKey.n` (`Exec/VerifyingKey.lean:80`), the field |

A loop against a formula:

Tree: `extraction/lean/Extracted/Funs.lean:1408-1415`
```lean
def plonk.logup.next_power_of_two_loop.body
  (n : Std.Usize) (p : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if p < n
  then let p1 ← p * 2#usize
       ok (cont p1)
  else ok (done p)
```

Tree: `Midfall/Reference/Exec/Circuit.lean:896-897`
```lean
def nextPowerOfTwo (n : Nat) : Nat :=
  if n ≤ 1 then 1 else 2 ^ (Nat.log2 (n - 1) + 1)
```

Checked sums before a test that the Reference makes in `Nat`:

Tree: `extraction/lean/Extracted/Funs.lean:1965-1969`
```lean
    let factors3 ← factors2 + 1#usize
    let factors4 ← factors3 + 1#usize
    let factors5 ← factors4 + 1#usize
    let i1 ← lift (IScalar.hcast .Usize core.num.I32.MAX)
    massert (¬ (factors5 > i1))
```

Tree: `Midfall/Reference/Exec/Circuit.lean:1606-1608`
```lean
  if f4 > 2147483647 then
    throw (Fault.panic "proofs/src/plonk/circuit.rs:2510")
  return f4
```

#### 2.4.2 The statements

Sketch (checked; `Sketches.lean`; `RelCs` and `SmallCs` are in Appendix B):
```lean
theorem degree_same {F : Type} {p : ℕ} [Fact (Nat.Prime p)] (ff : Extracted.ff.Field F)
    (RF : F → Midfall.Fr p → Prop) (e : Extracted.plonk.circuit.Expression F)
    (e' : Expression (Midfall.Fr p)) (h : RelExpr RF e e') (hb : e'.degree ≤ 2 ^ 29) :
    ∃ d, Extracted.plonk.circuit.Expression.degree ff e = .ok d ∧ d.val = e'.degree

theorem cs_degree_same {F : Type} {p : ℕ} [Fact (Nat.Prime p)] (ff : Extracted.ff.Field F)
    (RF : F → Midfall.Fr p → Prop) (cs : Extracted.plonk.circuit.ConstraintSystem F)
    (cs' : ConstraintSystem (Midfall.Fr p)) (hcs : RelCs RF cs cs') (hs : SmallCs cs') :
    SameV (fun (a : Usize) (b : Nat) => a.val = b) (cs.degree ff) cs'.degree

theorem blinding_factors_same {F : Type} {p : ℕ} [Fact (Nat.Prime p)] (ff : Extracted.ff.Field F)
    (RF : F → Midfall.Fr p → Prop) (cs : Extracted.plonk.circuit.ConstraintSystem F)
    (cs' : ConstraintSystem (Midfall.Fr p)) (hcs : RelCs RF cs cs') (hs : SmallCs cs') :
    SameV (fun (a : Usize) (b : Nat) => a.val = b) (cs.blinding_factors ff) cs'.blindingFactors

theorem chunk_by_degree_same {F : Type} {p : ℕ} [Fact (Nat.Prime p)] (ff : Extracted.ff.Field F)
    (RF : F → Midfall.Fr p → Prop) (hclone : ∀ a, ff.corecloneCloneInst.clone a = .ok a)
    (a : Extracted.plonk.logup.BatchedArgument F) (a' : LogupBatchedArgument (Midfall.Fr p))
    (ha : RelLookup RF a a') (d : Usize) (hd : 1 ≤ d.val ∧ d.val ≤ 2 ^ 29)
    (hsel : a'.selector.degree ≤ 2 ^ 29) (htab : ∀ e ∈ a'.tableExpressions.toList, e.degree ≤ 2 ^ 29)
    (hin : ∀ row ∈ a'.inputExpressions.toList, ∀ e ∈ row.toList, e.degree ≤ 2 ^ 29)
    (hcount : a'.inputExpressions.size ≤ 2 ^ 29) :
    SameV (RelChunked RF) (a.chunk_by_degree ff d) (a'.chunkByDegree d.val)
```

Two forms are used. For a function that is total in the Reference (`degree`, `num_phases`, the
`required_degree`s, `lookup_degree`): `∃ d, f x = .ok d ∧ d.val = …`, which rewrites well. For one that can
fail in the Reference (`ConstraintSystem.degree`, `blinding_factors`, `chunk_by_degree`,
`nb_parallel_lookups_per_chunk`): `SameV`.

The bounds, site by site (the dossier's table S4.10 lists all 27 checked operations). Only five need a
hypothesis; `SmallCs` gives all of them with one number, `2^29`, which is also safe on a 32-bit `usize`:

| Site (`Funs.lean`) | Operation | Needs |
|---|---|---|
| 836 | `degree a + degree b` in a product | every degree at most `Usize.max` |
| 1413 | `p * 2` in `next_power_of_two` | the argument at most half the range |
| 1439 | `cs_degree - 1` | `1 ≤ csDegree` |
| 1517 | `next_power_of_two` of the batched degree | `1 + selector degree + table degree` at most half the range |
| 3064 | `start + nb` in `chunk_by_degree` | the number of inputs below half the range |

The sums of `blinding_factors` need **no** bound: if one overflows, the Reference's total is above `i32::MAX`
and it panics too. The proof carries "the partial sum is exact, or the Reference's total is above `i32::MAX`".

#### 2.4.3 The proof strategy

1. Add `usize_max_ok` to `Rules.lean`, a copy of `usize_min_ok` (`Equivalence/Rules.lean:82`). `core.cmp.max`
   is used at `Funs.lean:832, 1308, 1514, 1950, 1979`.
2. **`Expression.degree`**: induction on `RelExpr`, as `evaluate_field_same` (`Equivalence/Evaluate.lean:224`).
   The function is a `partial_fixpoint`: unfold with `rw [Extracted.plonk.circuit.Expression.degree]` in each
   case. A sub-expression's degree is at most the whole's (a short induction on the Reference's side).
3. **Counting loops** (`num_simple_selectors`, `lookup_degree`, `max_degree_or_one`): `SameV.loop_yields` at
   `yields_sliceIter`, against a `foldl` written as `foldlM` in `Except`. Invariant of the first:
   `n = ((flags.take k).filter isSimple).length`. `has_simple_selector_col` leaves early: `loop_spec`.
4. **`next_power_of_two`**: no iterator. `loop_spec` with the measure `answer / p`, or induction on the
   exponent. The definition is `@[reducible]` (`Funs.lean:1428`): state the lemma about
   `next_power_of_two_loop n 1#usize`, or `simp` unfolds it.
5. **`ConstraintSystem.degree`**: the Reference builds four `Option Nat`, drops the `none`s and folds `max`
   (`Circuit.lean:1546-1557`); Rust starts at 3 and raises it in place. One lemma on the Reference's side:
   `dwl = max (max (max 3 T) G) M`. For the lookups, `mapExceptArray_go_eq_foldlM` (kit) fuses the map and the
   fold; `mapExceptArray_ok` (`Midfall/Proofs/Quotient/Gates.lean:219`) is the alternative.
6. **`blinding_factors`**: two branches on an empty `num_advice_queries` against one `getD 1`. Rust computes
   the degree again for each lookup, the Reference once, also with no lookup: split on "no lookup" (then
   `cs.degree` cannot fail).
7. **`chunk_by_degree`**: invariant at `start`: the chunks made are related to `acc`, and
   `rustChunks.go fuel nb (xs.drop start) acc` is what is left. `rustChunks_go`
   (`Midfall/Proofs/Quotient/Chunks.lean:42`) shows how to handle the fuel. `num_chunks`: `chunks_eq`
   (`Equivalence/Permutation.lean:177`). The clones: `Expression…clone e = .ok e` by induction from the field's
   `clone`, then Aeneas's `Slice.clone_spec` (`Std/Slice.lean:721`).

#### 2.4.4 Pitfalls

- **Twenty fields one by one.** `blinding_factors_loop0` (`Funs.lean:1785-1812`) takes the constraint system as
  20 arguments and its body rebuilds it (1755–1776). The record is `self` by `rfl`. State one lemma with
  `cs.num_fixed_columns cs.num_advice_columns …` and rewrite to `cs` first with `show`.
- **Two loops with one text**: `loop0.body` and `loop2.body` of `blinding_factors` differ by name only. Try
  `rfl` between the two loops; then one proof serves both.
- **`Option`'s `==`** at `Funs.lean:893` is an axiom until S1.
- **Names**: `ConstraintSystem.impl.num_fixed_columns` has `impl` in it, because a field has the same name.
  There are two `num_chunks` (1702 and 3134).
- **In `maxDegreeNested` (`Circuit.lean:876-882`) the lambda's names are swapped**: `inner` is the accumulator.
  The function is right.
- **`phase_of` casts to `u8`** (`Funs.lean:1265`): exact for `p < 256`, which the caller's loop gives.

#### 2.4.5 Done when

- A new `Equivalence/KeyFunctions.lean` with one theorem per function of the table.
- `#print axioms` shows Lean's three for each (after S1: `Option`'s `eq` and `String::clone`).
- Budget: 305 Rust lines; stop and ask above 3,000 lines. **Fallback** (kept from the first version): these
  functions depend on the key only. Their results can be stated as data in `RelKey` (for example
  `blinding_factors cs = ok b ∧ b.val = bf'`) and the slice deferred: an honest per-key hypothesis, which saves
  about 300 Rust lines. Log it as a decision if taken.

### 2.5 S5: logup

**Estimate: 1,000–1,400 lines, 3 sessions.** 169 Rust lines, 10 loops. Dossier: `dossier-C.md`, part S5.
Needs S2 (`read_n_same`), S1 (`CtOption.unwrap`, `invert`) and S4's `RelChunked`.

#### 2.5.1 What is being related

| Extracted (`Funs.lean`, line of the `def`) | Reference (`Exec/Logup.lean`) |
|---|---|
| `ChunkedArgument.read_multiplicities` (2453) | `readMultiplicities` (151) |
| `CommittedMultiplicities.read_commitment` (2591; loop 2562) | `readCommitment` (165) |
| `logup.verifier.Committed.evaluate` (2692) | `Committed.evaluate` (180) |
| `compress_expressions` (3222; 2 loops) | the local `compressExpressions` of `expressions` (268–271) |
| `logup.Evaluated.expressions` (3484; 86 Rust lines, 6 loops) | `expressions` (255) |

Rust collects the evaluations, then folds. So does the Reference, as a local function:

Tree: `extraction/lean/Extracted/Funs.lean:3232-3238`
```lean
  let evals1 ←
    plonk.logup.compress_expressions_loop0 ffPrimeFieldInst iter advice_evals
      fixed_evals instance_evals challenges evals
  let acc ← ffPrimeFieldInst.FieldInst.ZERO
  let s := alloc.vec.Vec.deref evals1
  let iter1 ← core.slice.Slice.iter s
  plonk.logup.compress_expressions_loop1 ffPrimeFieldInst iter1 theta acc
```

Tree: `Midfall/Reference/Exec/Logup.lean:264-271`
```lean
  let evaluateExpressions (exprs : Array (Expression (Fr p))) :
      Except Fault (Array (Fr p)) :=
    mapExceptArray (fun e => Expression.evaluate cb e) exprs
  -- logup.rs:435-439: fold(F::ZERO, |acc, eval| acc * theta + eval)
  let compressExpressions (exprs : Array (Expression (Fr p))) :
      Except Fault (Fr p) := do
    let vs ← evaluateExpressions exprs
    return vs.foldl (init := 0) fun acc v => acc * theta + v
```

The reads: `read_commitment` reads `nb_chunks` helper commitments in a loop, and the accumulator **inside the
loop's `none` arm** (`Funs.lean:2520-2540`). The Reference:

Tree: `Midfall/Reference/Exec/Logup.lean:165-170`
```lean
def CommittedMultiplicities.readCommitment {G₁ : Type}
    (cm : CommittedMultiplicities G₁) (nbChunks : Nat) (h : Hashable G₁) :
    TranscriptM (Committed G₁) := do
  let helperPolys ← tmReadN h nbChunks
  let accumulator ← tmRead h
  return { multiplicities := cm.multiplicities, helperPolys, accumulator }
```

#### 2.5.2 The statements

Sketch (checked; `Sketches.lean`; `RelChunked` and `FieldMore` are in Appendix B):
```lean
structure RelLogupEvals {F Repr : Type} {p : ℕ} (RF : F → Midfall.Fr p → Prop)
    (ev : Extracted.plonk.logup.Evaluated F Repr) (ev' : Logup.Evals (Midfall.Fr p)) : Prop where
  multiplicities : RF ev.multiplicities_eval ev'.multiplicitiesEval
  helpers : List.Forall₂ RF ev.helper_evals.val ev'.helperEvals.toList
  accumulator : RF ev.accumulator_eval ev'.accumulatorEval
  accumulatorNext : RF ev.accumulator_next_eval ev'.accumulatorNextEval

theorem logup_expressions_same {F Repr : Type} {p : ℕ} [Fact (Nat.Prime p)]
    (pf : Extracted.ff.PrimeField F Repr) (RF : F → Midfall.Fr p → Prop) {delta : Midfall.Fr p}
    {numBits : Nat} (hF : FieldAs pf RF delta) (hF' : FieldMore pf RF numBits)
    (ev : Extracted.plonk.logup.Evaluated F Repr) (ev' : Logup.Evals (Midfall.Fr p))
    (hev : RelLogupEvals RF ev ev')
    (arg : Extracted.plonk.logup.ChunkedArgument F) (arg' : LogupChunkedArgument (Midfall.Fr p))
    (harg : RelChunked RF arg arg')
    {l0 lLast lBlind theta beta : F} {l0' lLast' lBlind' theta' beta' : Midfall.Fr p}
    (h0 : RF l0 l0') (hLast : RF lLast lLast') (hBlind : RF lBlind lBlind') (htheta : RF theta theta')
    (hbeta : RF beta beta')
    {adv fix inst ch : Slice F} {adv' fix' inst' ch' : Array (Midfall.Fr p)}
    (hadv : List.Forall₂ RF adv.val adv'.toList) (hfix : List.Forall₂ RF fix.val fix'.toList)
    (hinst : List.Forall₂ RF inst.val inst'.toList) (hch : List.Forall₂ RF ch.val ch'.toList)
    (hroom : ev'.helperEvals.size + 2 ≤ 2 ^ 29) :
    SameV (fun v (out : Array (Midfall.Fr p)) => List.Forall₂ RF v.val out.toList)
      (Extracted.plonk.logup.Evaluated.expressions pf ev l0 lLast lBlind arg theta beta adv fix inst ch)
      (Logup.expressions ev' l0' lLast' lBlind' theta' beta' arg' adv' fix' inst' ch')
```

Hypotheses: `hF'` for `invert` (`Funs.lean:3329`) and the two in-place additions (3363, 3427); `harg` is what
S4's `chunk_by_degree_same` delivers; `hroom` because Rust computes a capacity `len + 2` with a checked sum
(3532) that the Reference never computes. No hypothesis on lengths: Rust takes the `min` of the two lengths
(3509–3511) where the Reference zips (`Logup.lean:279`); both truncate.

The three reads (unchecked sketches, in words): `read_multiplicities_same`, `read_commitment_same` and
`logup_Committed_evaluate_same` are `SameM RelT … (RelErr RelIo)` under `ReadAs` for the commitment and for the
scalar, with new relations on the three structures (`RC` on `multiplicities` and `accumulator`,
`Forall₂ RC` on `helper_polys`). `read_commitment_same` is stated at `nb_chunks.val`.

#### 2.5.3 The proof strategy

1. **`EvalShape` for `Logup.evalCallbacks`** (decision 150 left it open). Its ten fields are written as those
   of `Trash.evalCallbacks`; only the site strings differ. Copy `trash_evalCallbacks_shape`
   (`Equivalence/Evaluate.lean:128`) with `Midfall.Halo2.Trash` replaced by `Midfall.Halo2.Logup`. Not compiled.
2. **`compress_expressions`**: loop 0 is `SameV.pushLoop` (kit) at `yields_sliceIter` against
   `mapExceptArray`, with `evaluate_field_same` (`Equivalence/Evaluate.lean:224`) as the step; the model in the
   tree is `gate_polys_loop_same` (`Equivalence/Gates.lean:332`). Loop 1 is `SameV.loop_yields` against the
   `foldl`, as `trash_loop_same'` (§2.0.4) without the evaluation.
3. **The selector.** The Reference writes `swapRemove0 (← evaluateExpressions #[argument.selector])`
   (`Logup.lean:275`); patch 03 made Rust evaluate the selector directly. One lemma on the Reference's side:
   `(mapExceptArray f #[e] >>= swapRemove0) = f e`, by cases on `f e`.
4. **`expressions_loop0`** (per chunk): four inner loops, each proved as a lemma of its own first
   (`…loop0_loop0` push, `…loop0_loop1` product, `…loop0_loop2` push with `invert` and `unwrap`,
   `…loop0_loop3` sum). The Reference's `for (chunk, helperEval) in pairs` becomes a `foldlM` by
   `forIn_yield_run`'s `Except` form; name its step as a definition and prove the copy by `rfl`, as
   `refGateStep` (`Equivalence/Gates.lean:80`).
5. **The inverse.** With the model of `CtOption.unwrap` and `FieldMore.invert_ok`/`invert_zero`, both sides
   fail on exactly the same `f`. No hypothesis on the proof.
6. **The reads.** `read_multiplicities`: copy `trash_read_committed_same` (`Equivalence/Trash.lean:164`).
   `read_commitment`: `SameRun.loop_yields` at `yields_range`; the stop case is not trivial here: it holds one
   more read (`StepRun`'s analogue for the stop: `SameRun.bind_try` on the accumulator's read).
   `Committed.evaluate`: three reads and one `read_values`, each a `SameRun.bind_try`; the model is
   `trash_Committed_evaluate_same` (`Equivalence/Trash.lean:196`).

#### 2.5.4 Pitfalls

- **`evaluate_field` takes fixed before advice** (`Funs.lean:3168-3169`); `compress_expressions`, `expressions`
  and the Reference's callbacks take advice first. A swapped pair type-checks.
- **Two variables called `sum_helpers`** in `expressions_loop0` (`Funs.lean:3440, 3443`): the parameter is the
  constant `ZERO`, the other the running sum. The invariant needs `RF t 1` and `RF sum_helpers 0` for the two
  constants passed in.
- **`plonk.logup.Evaluated`** (the evaluations) and **`plonk.logup.verifier.Evaluated`** (with commitments)
  differ by one path component. The Reference calls them `Logup.Evals` and `Logup.Evaluated`.
- **`read_values` returns the raw `io::Error`**: its relation is `RelIoErr`, not `RelErr`.
- **`compress_expressions` is not an instance of `trash_loop_same`**: the trash loop evaluates and folds in one
  pass.

#### 2.5.5 Done when

- A new `Equivalence/Logup.lean` with `logup_evalCallbacks_shape`, `compress_expressions_same`,
  `logup_expressions_same`, and the three reads.
- `#print axioms` shows Lean's three (after S1).
- Budget: 169 Rust lines; stop and ask above 1,700 lines.

### 2.6 S6: the query builders

**Estimate: 600–800 lines, 2 sessions.** 163 Rust lines. Dossier: `dossier-C.md`, part S6. Needs S3
(`rotate_omega_same`) and S4 (`blinding_factors_same`).

#### 2.6.1 What is being related

| Extracted (`Funs.lean`, line of the `def`) | Reference |
|---|---|
| `VerifierQuery.new` (2787), `new_linear` (2115) | `VerifierQuery.new`, `newLinear` (`Exec/Query.lean:178, 185`) |
| permutation `Evaluated.queries` (5517; 2 loops) | `Permutation.Evaluated.queries` (`Exec/Permutation.lean:266`) |
| `CommonEvaluated.queries` (5630) | `Permutation.CommonEvaluated.queries` (`Exec/Permutation.lean:303`) |
| trash `Evaluated.queries` (5737) | `Trash.Evaluated.queries` (`Exec/Trash.lean:140`) |
| logup `Evaluated.queries` (2940) | `Logup.Evaluated.queries` (`Exec/Logup.lean:203`) |

Only `Permutation.Evaluated.queries` and `newLinear` can fail in the Reference. The other four are pure.

Rust checks the negation; the Reference wraps:

Tree: `extraction/lean/Extracted/Funs.lean:5546-5548`
```lean
  let i ← blinding_factors + 1#usize
  let i1 ← lift (UScalar.hcast .I32 i)
  let i2 ← -. i1
```

Tree: `Midfall/Reference/Exec/Permutation.lean:272-273`
```lean
  let xLast := domain.rotateOmega x
    (Rotation.value (negI32 (asI32 (blindingFactors + 1))))
```

Both sides' `blinding_factors` panic above `i32::MAX`. So the two differ for exactly one value,
`bf = 2^31 - 1`: there Rust fails and the Reference uses the rotation `-2^31`.

#### 2.6.2 The statements

Sketch (checked; `Sketches.lean`):
```lean
def RelLabel : Extracted.poly.query.CommitmentLabel → CommitmentLabel → Prop
  | .Advice i, .advice i' => i.val = i'
  | .Instance i, .instance_ i' => i.val = i'
  | .Fixed i, .fixed i' => i.val = i'
  | .Permutation i, .permutation i' => i.val = i'
  | .Custom s, .custom s' => s = s'
  | .NoLabel, .noLabel => True
  | _, _ => False

def RelRef {F C G₁ : Type} {p : ℕ} (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop) :
    Extracted.poly.query.CommitmentReference F C → CommitmentReference (Midfall.Fr p) G₁ → Prop
  | .OnePiece s c, .onePiece s' c' => RelSlot s s' ∧ RC c c'
  | .Linear ps ss ls, .linear ps' ss' ls' =>
    List.Forall₂ RC ps.val ps'.toList ∧ List.Forall₂ RF ss.val ss'.toList ∧
      List.Forall₂ RelLabel ls.val ls'.toList
  | _, _ => False

structure RelQuery {F C G₁ : Type} {p : ℕ} (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop)
    (q : Extracted.poly.query.VerifierQuery F C) (q' : VerifierQuery (Midfall.Fr p) G₁) : Prop where
  point : RF q.point q'.point
  label : RelLabel q.commitment_label q'.commitmentLabel
  commitment : RelRef RF RC q.commitment q'.commitment
  eval : RF q.eval q'.eval
```

`RelSlot` (same file) relates the ten constructors of `CommitSlot` one to one, with equal numbers. It is what
makes patch 02's "slot equality is pointer equality" usable: the Reference's `CommitSlot` was added to its port
for the same reason (`Exec/Query.lean:105`).

Sketch (checked; `Sketches.lean`; `REv` stands for the relation of the two `Evaluated`, to be defined):
```lean
theorem permutation_queries_same {F CS Repr Par VPar C VG CRepr CRepr2 G₁ : Type} {p : ℕ}
    [Fact (Nat.Prime p)] (w : Extracted.ff.WithSmallOrderMulGroup F Repr 3#u8)
    (pcs : Extracted.poly.commitment.PolynomialCommitmentScheme CS F Par VPar C VG CRepr CRepr2)
    (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop) {delta : Midfall.Fr p}
    (hF : FieldAs w.PrimeFieldInst RF delta)
    (hclone : ∀ c, pcs.CommitmentBoundsInst.corecloneCloneInst.clone c = .ok c)
    (REv : Extracted.plonk.permutation.verifier.Evaluated F CS Repr Par VPar C VG CRepr CRepr2 →
      Permutation.Evaluated (Midfall.Fr p) G₁ → Prop)
    (ev : Extracted.plonk.permutation.verifier.Evaluated F CS Repr Par VPar C VG CRepr CRepr2)
    (ev' : Permutation.Evaluated (Midfall.Fr p) G₁) (hev : REv ev ev')
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (vk' : VerifyingKey (Midfall.Fr p) G₁) (hvk : RelKey RF RC vk vk') (hs : Small vk')
    (x : F) (x' : Midfall.Fr p) (hx : RF x x') (proof : Usize) (bf : Nat)
    (hbf : vk'.cs.blindingFactors = .ok bf) :
    SameV (fun v (out : Array (VerifierQuery (Midfall.Fr p) G₁)) =>
        List.Forall₂ (RelQuery RF RC) v.val out.toList)
      (ev.queries w pcs vk x proof) (ev'.queries vk'.domain bf x' proof.val)
```

Hypotheses: `hclone` is **new**: Rust clones each commitment through the scheme dictionary
(`Funs.lean:5378, 5387, 5467`), and nothing says the clone returns its argument. `hbf` because Rust computes
`blinding_factors` inside the function (5538–5541) and the Reference takes it as a parameter that its caller
computes (`Verifier.lean:823`). `hs.blinding` gives `bf + 1 < 2^31`, the one excluded value. `Small` also has
to give room for `3 * sets` pushes.

The four pure builders have the form `∃ w, … = .ok w ∧ Forall₂ (RelQuery RF RC) w.val (…)`.

#### 2.6.3 The proof strategy

1. `new`: the body is `ok { … }`; `rfl`, then the four fields of `RelQuery`. `new_linear`: two `by_cases` on
   the lengths, equal by `List.Forall₂.length_eq`; the panics match the Reference's two `unless … throw`
   (`Query.lean:188-191`).
2. Permutation `queries`: `blinding_factors_same` gives `b` with `b.val = bf`; then `usize_add_ok`, the cast
   (`UScalar.hcast_val_eq`, Aeneas `Std/Scalar/Casts.lean:318`), the negation (`IScalar.neg_step`,
   `Std/Scalar/Ops/Neg.lean:19`, which wants `x ≠ IScalar.min`), and `rotate_omega_same` twice.
3. `queries_loop0` pushes two queries per set; the Reference builds `head` with a `mapM` that gives a list of
   lists, then `tail`, and returns `head.flatten ++ tail.flatten` (`Permutation.lean:291`). Invariant:
   `acc ++ r.flatten`. The model in the tree is `expressions_loop0_same` (`Equivalence/Expressions.lean:263`);
   with the kit, `SameV.loop_yields` at `yields_range`.
4. `queries_loop1` counts down without iterator: `loop_spec`, or induction on `n`, with the items left stated
   as `(List.range (n - 1)).reverse`. `unwrap_same` (`Equivalence/Expressions.lean:172`) for the last
   evaluation. `n - 2` and `n - 1` are guarded by `n > 1`: `usize_sub_ok` (`Equivalence/Rules.lean:55`).
5. Trash and logup `queries` end with a one-element vector made from an array: closed in
   `trash_expressions_same` by `simpa [alloc.slice.Slice.into_vec, alloc.vec.Vec.val]`
   (`Equivalence/Trash.lean:143-144`).

#### 2.6.4 Pitfalls

- **`queries_loop0` returns a pair** whose first part is the unchanged `self.coms` (`Funs.lean:5369, 5553`);
  `queries_loop1` is called with it. The loop lemma must state `r.1 = c`, or the caller's proof stops.
- **The order of failing steps differs** in loop 1 (Rust: commitment index, clone, set index, `unwrap`; the
  Reference: set index, commitment index, `match`). `SameV` does not see which step failed, so this is fine,
  but a proof by "the same step fails" does not go through: split on all the conditions first.
- **`Vec.index` is not `Slice.index_usize`.** `index_same` (`Equivalence/Expressions.lean:135`) is for the
  slice; for a vector unfold as `vec_index_ok` (`:160`) does.
- **The argument order of a loop and of its body differ**, and in `CommonEvaluated.queries_loop` `v` is the
  evaluations and `v1` the commitments, while in logup's `queries_loop` it is the other way round.
- **`poly.Rotation` is `Std.I32` itself**, not a structure.

#### 2.6.5 Done when

- A new `Equivalence/QueryBuilders.lean` with `RelSlot`, `RelLabel`, `RelRef`, `RelQuery` and six theorems.
- `#print axioms` shows Lean's three (after S1's model of `unsigned_abs`).
- Budget: 163 Rust lines; stop and ask above 1,600 lines.

### 2.7 S7: linearization

**Estimate: 500–700 lines, 2 sessions.** 90 Rust lines, 5 loops. Dossier: `dossier-C.md`, part S7. Needs S1
(models of `Option`'s `eq` and of `String::from`), S4 (`num_simple_selectors`), S6 (`RelQuery`, `new_linear`).

#### 2.7.1 What is being related

| Extracted (`Funs.lean`) | Reference (`Exec/Linearization.lean`) |
|---|---|
| `option_lt` (2039) | `optionNatLt` (54) |
| `grouped_add` (2103; loop body 2050) | `groupedAdd` (62), `groupedAdd.go` (66–71) |
| `compute_linearization_commitment` (2382; 4 loops) | `computeLinearizationCommitment` (88) |

Patch 02 replaced Rust's `BTreeMap` by a sorted vector. The scan:

Tree: `extraction/lean/Extracted/Funs.lean:2077-2083`
```lean
      let b1 ← plonk.linearization.verifier.option_lt key o
      if b1
      then let acc1 ← alloc.vec.Vec.insert acc i (key, v)
           ok (done acc1)
      else let i2 ← i + 1#usize
           ok (cont i2)
  else let acc1 ← alloc.vec.Vec.push acc (key, v)
```

Tree: `Midfall/Reference/Exec/Linearization.lean:66-71`
```lean
  go : List (Option Nat × F) → List (Option Nat × F)
    | [] => [(key, v)]
    | (k, e) :: rest =>
      if k == key then (k, e + v) :: rest
      else if optionNatLt key k then (key, v) :: (k, e) :: rest
      else (k, e) :: go rest
```

The two are the same algorithm: walk from the front, test equality, then order, stop at the first that holds.

#### 2.7.2 The statements

Sketch (unchecked):
```lean
theorem grouped_add_same (pf : Extracted.ff.PrimeField F Repr) (hF' : FieldMore pf RF numBits)
    (acc : alloc.vec.Vec (Option Usize × F)) (acc' : List (Option Nat × Midfall.Fr p))
    (hacc : List.Forall₂ (RelTerm RF) acc.val acc') (hroom : acc.length < Usize.max)
    (key : Option Usize) (key' : Option Nat) (hk : RelIdx key key') (v : F) (v' : Midfall.Fr p)
    (hv : RF v v') :
    ∃ r, Extracted.plonk.linearization.verifier.grouped_add pf acc key v = .ok r ∧
      List.Forall₂ (RelTerm RF) r.val (groupedAdd acc' key' v')
```

It holds for **any** list: no sortedness and no absence of duplicates is needed. Those matter for "the vector
behaves as a `BTreeMap`", a statement about patch 02, not about this pair.

Sketch (checked; `Sketches.lean`):
```lean
theorem compute_linearization_commitment_same {F CS Repr Repr1 Repr2 Par VPar C VG CRepr CRepr2 G₁ : Type}
    {p : ℕ} [Fact (Nat.Prime p)] (pf : Extracted.ff.PrimeField F Repr)
    (w : Extracted.ff.WithSmallOrderMulGroup F Repr1 3#u8)
    (fub : Extracted.ff.FromUniformBytes F Repr2 64#usize) (ord : core.cmp.Ord F)
    (pcs : Extracted.poly.commitment.PolynomialCommitmentScheme CS F Par VPar C VG CRepr CRepr2)
    (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop) {delta : Midfall.Fr p} {numBits : Nat}
    (hF : FieldAs pf RF delta) (hF' : FieldMore pf RF numBits)
    (hclone : ∀ c, pcs.CommitmentBoundsInst.corecloneCloneInst.clone c = .ok c)
    (exprs : alloc.vec.Vec (Option Usize × F)) (exprs' : Array (Option Nat × Midfall.Fr p))
    (he : List.Forall₂ (RelTerm RF) exprs.val exprs'.toList)
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (vk' : VerifyingKey (Midfall.Fr p) G₁) (hvk : RelKey RF RC vk vk')
    {x y xn sf : F} {x' y' xn' sf' : Midfall.Fr p} (hx : RF x x') (hy : RF y y') (hxn : RF xn xn')
    (hsf : RF sf sf') (limbs : Slice C) (limbs' : Array G₁) (hl : List.Forall₂ RC limbs.val limbs'.toList)
    (hroom : limbs'.size + exprs'.size + vk'.cs.selectorFlags.size + 1 ≤ 2 ^ 29) :
    SameV (RelQuery RF RC)
      (Extracted.plonk.linearization.verifier.compute_linearization_commitment pf w fub ord pcs exprs vk
        x y xn sf limbs)
      (computeLinearizationCommitment exprs' vk' x' y' xn' sf' limbs')
```

Hypotheses: `he` uses `RelTerm` (`Equivalence/Gates.lean:202`), so the output of S8 is the input of S7 with no
conversion. `w`, `fub` and `ord` are passed and never used by the body. `hclone` as in S6. `hroom` covers the
capacity that Rust computes with checked sums (`Funs.lean:2405-2410`: the number of simple selectors, plus the
limbs, plus one) and the room of the three output vectors; the Reference computes no capacity.

#### 2.7.3 The proof strategy

1. `option_lt`: `cases` on both options.
2. `grouped_add_loop`: a `while` on a counter. Invariant at index `i`: the result is
   `acc.take i ++ groupedAdd.go key v (acc.drop i)`. Use `loop_spec`. The models in the tree for a scan that
   stops at the first match are `lookup_loop_same` (`Equivalence/Queries.lean:277`) and
   `first_simple_selector_loop_same` (`Equivalence/Gates.lean:247`).
   - Equality: the model of `Option`'s `eq` (S1), then `usize_eq_iff` (`Equivalence/Queries.lean:105`).
   - The write in place: `index_mut` returns the entry and a back function. Aeneas has
     `Vec.index_mut_slice_index` (`Std/Alloc/Vec.lean:283`, a `simp` lemma) and `Vec.index_mut_usize_spec`
     (`:236`): the back function is `v.set i`. No proof of `Equivalence/` uses `index_mut` yet.
   - The insert: `Vec.insert_spec`, and `List.insertIdx i x l = l.take i ++ x :: l.drop i`.
3. `compute_linearization_commitment`: the plan of `trash_expressions_same` (`Equivalence/Trash.lean:115`):
   constants, loops, last operations. Loop 2 reads `expressions` from the last index down; the Reference folds
   over `expressions.toList.reverse` (`Linearization.lean:109`); invariant for the items left:
   `(expressions.toList.take n).reverse`. Loop 3 is a `foldlM` with one failing step, as `gates_loop_same`
   (`Equivalence/Gates.lean:401`).
4. **The Reference's early check.** Before anything else the Reference panics if some term names a fixed column
   past the key's commitments (`Linearization.lean:94-96`). Rust has no such check; it fails in loop 3 at the
   index (`Funs.lean:2334-2336`), after loops 0 to 2. Both fail on the same inputs, but the proof needs: the
   keys of `groupedAdd`'s result are the old keys and `key`; a fold of the Reference's `step` over a list with a
   bad key is an error; and loops 0 to 2 cannot fail.
5. The Reference's `step` is a local `let` with a pattern `match`. Copy it as a definition and prove the copy
   by `rfl`, as `refGateStep` and `partiallyEvaluateIdentities_eq` (`Equivalence/Gates.lean:80, 145`).

#### 2.7.4 Pitfalls

- **The label blocks everything until S1.** `"linearization_poly"` is built by
  `alloc.string.String.Insts.CoreConvertFromShared0Str.from` (`Funs.lean:2443-2446`), an axiom
  (`FunsExternal.lean:197`) that the first version of this roadmap did not list. Without a model nothing says
  the call succeeds. With a model that decodes the bytes of `toStr "linearization_poly"`, the equation is a
  computation on a closed term (not tried).
- **`grouped_add` is `@[reducible]`**, and its loop's state is the counter alone; the vector comes out of
  `done`.
- **The ordering does not go through `Option`'s `eq`**: `option_lt` is a translated function.
- **`t` (the constant `ONE`, `Funs.lean:2422`) is used twice**, in `1 - xn` and as the first power of `y`.

#### 2.7.5 Done when

- A new `Equivalence/Linearization.lean` with `option_lt_same`, `grouped_add_same`,
  `compute_linearization_commitment_same`.
- `#print axioms` shows Lean's three.
- Budget: 90 Rust lines; stop and ask above 900 lines.

### 2.8 S8: the rest of `partially_evaluate_identities`

**Estimate of the first version: 400–500 lines, 1–2 sessions. Revised: 500–700 lines, 2 sessions**, because the
prelude, three bounds and the eager-to-lazy lemma were not counted. 87 Rust lines (not re-counted). Ten loops,
three proved. Dossier: `dossier-D.md`, part S8. Needs S3 (`l_i_range_between_same`), S4
(`blinding_factors_same`, `chunk_by_degree_same`) and S5 (`logup_expressions_same`).

#### 2.8.1 What is being related

| Extracted (`Funs.lean`) | Reference (`Exec/Verifier.lean`) |
|---|---|
| `partially_evaluate_identities_verifier` (4892; body 4927–4970) | `partiallyEvaluateIdentities` (334–400) |
| the prelude, lines 4927–4953 | `lagrangeTriple` (296–308) |
| `…_loop0` (4371): the sum `l_blind` | `((lEvals.toList.drop 1).take bf).foldl` (306) |
| `…_loop1` (4842; body 4744–4837): one proof | `zipped.foldlM` (396–399); `refOneProof` (`Gates.lean:89`) |
| `…_loop1_loop1` (4509), `…_loop2_loop0` (4538), `…_loop3_loop0` (4653) | three `map fun e => (none, e)` |
| `…_loop1_loop2` (4607): the lookups | `foldlM` over `List.zip le.toList chunked.toList` (375–379) |
| `…_loop1_loop3` (4715): the trashcans | `foldlM` over `List.zip te.toList vk.cs.trashcans.toList` (381–385) |

Proved already: the gate loops (`gates_same`, `Equivalence/Gates.lean:460`), `permutation.expressions`
(`expressions_same_of_queries`, `Equivalence/Queries.lean:516`), `trash.Evaluated.expressions`
(`trash_expressions_same`, `Equivalence/Trash.lean:115`), and the copy of the Reference with its closures
named (`partiallyEvaluateIdentities_eq`, `Equivalence/Gates.lean:145`, by `rfl`).

**The one divergence that needs a hypothesis.** Rust chunks lookup `l` inside the loop, below a `min`:

Tree: `extraction/lean/Extracted/Funs.lean:4817-4820`
```lean
    let v1 ← Slice.index_usize lookup_evals proof
    let i1 := alloc.vec.Vec.len v1
    let i2 := alloc.vec.Vec.len cs.lookups
    let nb_lookups ← core.cmp.min core.cmp.OrdUsize i1 i2
```

The Reference chunks every lookup of the key first, then zips:

Tree: `Midfall/Reference/Exec/Verifier.lean:373-375`
```lean
    let chunked ← mapExceptArray
      (fun l => l.chunkByDegree vk.csDegree) vk.cs.lookups
    let lookupTerms ← (List.zip le.toList chunked.toList).foldlM (init := #[])
```

They differ when a proof has fewer lookup evaluations than the key has lookups and one of the lookups past the
end does not chunk: the Reference panics, Rust succeeds. The pinned Rust is lazy too; the eager order is the
Reference's own.

#### 2.8.2 The statement

Sketch (checked in full in `Sketches.lean`, Appendix B; abbreviated here: each `--` line stands for the
hypotheses it names):
```lean
theorem partially_evaluate_identities_same {F CS Repr Repr1 Par VPar C VG CRepr CRepr2 G₁ : Type} {p : ℕ}
    [Fact (Nat.Prime p)] (w : Extracted.ff.WithSmallOrderMulGroup F Repr 3#u8)
    (fub : Extracted.ff.FromUniformBytes F Repr1 64#usize)
    (pcs : Extracted.poly.commitment.PolynomialCommitmentScheme CS F Par VPar C VG CRepr CRepr2)
    (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop) {delta : Midfall.Fr p} {numBits : Nat}
    (hF : FieldAs w.PrimeFieldInst RF delta) (hF' : FieldMore w.PrimeFieldInst RF numBits)
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (vk' : VerifyingKey (Midfall.Fr p) G₁) (hvk : RelKey RF RC vk vk') (hs : Small vk')
    (hchunk : ∀ l ∈ vk'.cs.lookups.toList, ∃ c, l.chunkByDegree vk'.csDegree = .ok c)
    -- hfix hch : Forall₂ RF on the fixed evaluations and the challenges
    -- hinst hadv : Forall₂ (Forall₂ RF) on the instance and advice evaluations, one row per proof
    -- hperm : per proof, Forall₂ (RelSet RF) e.sets.val e'.toList
    -- hlk : per proof and lookup, RelLogupEvals RF e.evaluated e'
    -- htr : per proof and trashcan, RF e.evaluated.trash_eval e'.trashEval
    -- hcommon : Forall₂ RF on the common permutation evaluations; hx … htc : RF on the six scalars
    (B : Nat) (hroom : inst'.size * B ≤ 2 ^ 29) :
    SameV (fun v (out : Array (Option Nat × Midfall.Fr p)) => List.Forall₂ (RelTerm RF) v.val out.toList)
      (Extracted.plonk.partially_evaluate_identities_verifier w fub pcs vk fix inst adv perm lk tr common
        x xn beta gamma theta tc ch)
      (partiallyEvaluateIdentities delta vk' fix' inst' adv' perm' lk' tr' common' x' xn' beta' gamma'
        theta' tc' ch')
```

Hypotheses:

- `hchunk`: **every lookup of the key chunks.** It removes the eager/lazy difference. The first version asked
  for equal lengths; that is also sufficient, but this one is a fact about the key alone, and S9 delivers it:
  a `parseTrace` that succeeds with at least one proof has chunked every lookup (`Verifier.lean:232`).
- `hs.blinding`: `bf + 1 < 2^31`, for the checked negation at `Funs.lean:4933`, as in S6.
- `hroom`: room in the output vector. `B` stands for a bound on the terms of one proof (polynomials of the
  gates, `2 * sets + 1`, `2 + chunks` per lookup, one per trashcan), to be taken from `Small`; the sketch
  leaves it abstract. `gates_same` and `expressions_same_of_queries` have size premises of their own
  (`hsize`, `hsz`) that this bound must imply.
- The `delta` given to `partiallyEvaluateIdentities` must be `FieldAs`'s `delta`, and `vk'.csDegree` must be
  `vk.cs_degree.val`: the conclusion of `expressions_same_of_queries` names both.
- No hypothesis for the five-way zip (Rust takes the `min` of the five lengths, `Funs.lean:4954-4962`) and
  none for the trash zip (4827–4830): both sides truncate at the same length.

#### 2.8.3 The proof strategy

1. **`push_none_loop_same`**: one lemma for the three loops that push `(none, e)` for each item of a slice.
   Their bodies are the same text under three names (`Funs.lean:4493, 4522, 4637`). With the kit it is
   `SameV.pushLoop` at `yields_sliceIter` with a step that cannot fail.
2. **`lagrange_same`**: the prelude (4927–4953) against `lagrangeTriple`. Steps: `blinding_factors_same`; the
   cast and the negation as in §2.6.3 step 2; `l_i_range_between_same`; the assert `mod.rs:511`
   (`Funs.lean:4940`) holds because the range has `bf + 2` items: on the Reference's side this is
   `lIRange_size` (`Midfall/Proofs/Algebra/Stages/TranscriptVAlgebra.lean:77`), on Rust's side the length
   comes through `Forall₂`; then `l_blind` by `SameV.loop_yields` at `yields_range` with
   `FieldMore.add_val` (the loop uses the by-value `add`, `Funs.lean:4364`, which `FieldAs` does not have).
   State the result as a relation on the four values (`l_0`, `l_last`, `l_blind`, `bf`).
3. **The lookups.** First replace the Reference's eager `mapExceptArray`: under `hchunk` it is
   `.ok cs` with `cs` the list of the chunked lookups, one lemma by induction on the array. Then the loop:
   `SameV.loop_yields` at `yields_range`, invariant `Forall₂ (RelTerm RF) w (acc ++ r)`, step =
   `chunk_by_degree_same`, `logup_expressions_same`, `push_none_loop_same`. The model in the tree is
   `gates_loop_same` (`Equivalence/Gates.lean:401`); `foldlM_refGateStep_append` (`:180`) shows how to move
   the accumulator out of a `foldlM`.
4. **The trashcans**: the same with `trash_expressions_same`.
5. **One proof** against `refOneProof` (`Equivalence/Gates.lean:89`): the gates (`gates_same`), the
   permutation (`expressions_same_of_queries`, then the push loop), the lookups, the trashcans.
6. **The loop over proofs** against `refPartiallyEvaluateIdentities` (`Equivalence/Gates.lean:119`), then
   rewrite with `partiallyEvaluateIdentities_eq`.

#### 2.8.4 Pitfalls

- **In `_loop1.body` the name `vk` is the permutation key.** The body takes the verifying key as its fields
  (`ed`, `v`, `vk`, `cs`, `i`, `t`) and rebuilds the record at `Funs.lean:4804-4811`. State the lemma with
  `vk.cs`, `vk.cs_degree` in place and let the record reduce.
- **`Vec F` against `Slice F`.** `gates_same` takes the advice and instance rows as vectors and the fixed
  evaluations as a slice; the permutation and trash theorems take slices for all. `Vec.deref` converts; the
  `.val` lists are equal.
- **`lEvals[0]!`** is `Array` indexing with a default. Rewrite it to a proved index with `lIRange_size` before
  relating items.
- **The first version's "same for trashcans, harmlessly"** suggested a hypothesis there. None is needed.
- **`unfold` of the main function is cheap (80 lines); of `_loop1.body` it is not (94 lines, five calls).**
  Prove the four inner pieces as lemmas first, and rewrite with them; do not `simp` the whole body.

#### 2.8.5 Done when

- `Equivalence/Gates.lean` (or a new `Equivalence/Identities.lean`) has `lagrange_same`, the lookup and trash
  loops, and `partially_evaluate_identities_same`.
- `#print axioms` shows Lean's three (after S1; before S1, also the `Debug::fmt` axioms that
  `expressions_same_of_queries` names, see §6.6).
- Budget: 87 Rust lines; stop and ask above 900 lines.

### 2.9 S9: `parse_trace`

**Estimate of the first version: 1,300–1,700 lines, 3–4 sessions. Revised: 1,700–2,300 lines, 4–6 sessions**:
the first figure is 3 to 4 Lean lines per Rust line, below what the kit gave when measured (§2.0.4), and
`read_phases` has no model in the tree. 424 Rust lines (not re-counted), 26 loops, 18 functions.
Dossier: `dossier-D.md`, part S9. Needs S0, S1, S2, S4 (`chunk_by_degree_same`) and S5 (the two logup reads).

#### 2.9.1 What is being related

| Extracted (`Funs.lean`, line of the `def`) | Reference (`Exec/Verifier.lean`) |
|---|---|
| `check_instances` (7869), `check_same_len` (7806) | three `if … throw` (164–171) |
| `VerifyingKey.hash_into` (3566) | `vk.hashInto` (174) |
| `common_committed_instances` (7761), `common_all` (7539) | `for com in row` (176–178) |
| `common_instances` (7694), `common_instance_columns` (7621) | `for col in row` (182–186) |
| `read_phases` (7429), `read_phase` (7207), `read_advice_of_phase` (6992) | `phases.foldlM` (200–219), 222–224 |
| `read_multiplicities` (6876), `…_of_proof` (6707) | `lookupMultiplicities` (229–235) |
| `read_product_commitments` (6555) | `permutations` (240–244) |
| `read_lookup_commitments` (6395), `…_of_proof` (6213) | `lookups` (249–254) |
| `read_trashcans` (6035), `…_of_proof` (5871) | `trashcans` (259–264) |
| `parse_trace` (7912–8143) | `parseTrace` (148–268) |

The first version gave the span 5771–7911; `hash_into` is outside it, and 5771 is a loop body.

**The order of the transcript operations is the same on both sides** (17 blocks, compared one by one in the
dossier, table S9.3): the three checks, the key's hash, the committed instances, the instance columns (length
first, then the values), per phase the advice commitments then the challenges, `theta`, the multiplicities,
`beta`, `gamma`, the products, the lookups' helpers and accumulators, the trash challenge, the trash
commitments, `y`.

The shape of the main function: each call is followed by `branch` and a `match`:

Tree: `extraction/lean/Extracted/Funs.lean:7944-7953`
```lean
  let r ←
    plonk.verifier.check_instances
      ffWithSmallOrderMulGroupFClause0_Clause0_Repr3Inst
      ffFromUniformBytesFClause3_Clause0_Repr64Inst
      polycommitmentPolynomialCommitmentSchemeInst vk committed_instances
      instances
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let num_proofs := Slice.len instances
```

The advice reads differ most. The Reference reads the columns of a phase with one `tmReadN`, keeps pairs
`(column, commitment)`, and fills the matrix after all phases:

Tree: `Midfall/Reference/Exec/Verifier.lean:204-211`
```lean
        let cols := (List.range vk.cs.numAdviceColumns).filterMap fun i =>
          if (vk.cs.adviceColumnPhase[i]?.map (fun q => q.val)) == some ph.val
          then some i else none;
        let adv ← (List.range numProofs).foldlM (init := st.1) fun acc k => do
          let reads ← tmReadN (hashableG1 g1) cols.length;
          pure ((acc.take k) ++
                [((acc[k]?.getD []) ++ (List.zip cols reads.toList))] ++
                (acc.drop (k + 1)))
```

Rust pre-fills the matrix with the default commitment (`Funs.lean:7458-7473`), scans all columns, and for a
column of the phase reads one commitment and writes it in place (`index_mut`, 6956–6959).

#### 2.9.2 The statements

Sketch (checked; `Sketches.lean`):
```lean
structure RelTrace {F CS Repr Par VPar C VG CRepr CRepr2 G₁ : Type} {p : ℕ}
    (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop)
    (tr : Extracted.plonk.traces.VerifierTrace F CS Repr Par VPar C VG CRepr CRepr2)
    (tr' : VerifierTrace (Midfall.Fr p) G₁) : Prop where
  advice : List.Forall₂ (fun (r : alloc.vec.Vec C) (r' : Array G₁) => List.Forall₂ RC r.val r'.toList)
    tr.advice_commitments.val tr'.adviceCommitments.toList
  lookups : List.Forall₂ (fun (r : alloc.vec.Vec _) (r' : Array (Logup.Committed G₁)) =>
    List.Forall₂ (RelLogupCommitted RC) r.val r'.toList) tr.lookups.val tr'.lookups.toList
  trashcans : List.Forall₂ (fun (r : alloc.vec.Vec _) (r' : Array (Trash.Committed G₁)) =>
    List.Forall₂ (fun e e' => RC e.trash_commitment e'.trashCommitment) r.val r'.toList)
    tr.trashcans.val tr'.trashcans.toList
  permutations : List.Forall₂ (fun e (e' : Permutation.Committed G₁) =>
    List.Forall₂ RC e.permutation_product_commitments.val e'.permutationProductCommitments.toList)
    tr.permutations.val tr'.permutations.toList
  challenges : List.Forall₂ RF tr.challenges.val tr'.challenges.toList
  beta : RF tr.beta tr'.beta
  gamma : RF tr.gamma tr'.gamma
  theta : RF tr.theta tr'.theta
  trashChallenge : RF tr.trash_challenge tr'.trashChallenge
  y : RF tr.y tr'.y

def RelErr' (RelIo : _root_.core.io.error.Error → IoErrorKind → Prop) :
    Extracted.plonk.error.Error → Midfall.Halo2.Error → Prop
  | .Transcript e, .transcript k => RelIo e k
  | .InvalidInstances, .invalidInstances => True
  | .Opening, .opening => True
  | _, _ => False
```

`RelErr'` is `RelErr` (`Equivalence/Permutation.lean:41`) with two more cases. In the tree, **extend `RelErr`
itself**; the scratch file gives it another name only because it cannot edit. S9 needs `InvalidInstances`
(the first version put this extension in S10); S10 needs `Opening`. Whether the proofs that use `RelErr`
still compile after the change was not checked; the two macros at `Permutation.lean:83, 92` build its
`Transcript` case and are not affected in principle.

Sketch (checked; `Sketches.lean`; the nine dictionaries in the order of the definition):
```lean
theorem parse_trace_same {F CS T Repr Repr1 Par VPar C VG CRepr CRepr2 H I O G₁ : Type} {p : ℕ}
    [Fact (Nat.Prime p)] [One G₁] (w : Extracted.ff.WithSmallOrderMulGroup F Repr 3#u8)
    (hdF : Extracted.transcript.Hashable F H) (sd : Extracted.transcript.Sampleable F H)
    (fub : Extracted.ff.FromUniformBytes F Repr1 64#usize) (ord : core.cmp.Ord F)
    (pcs : Extracted.poly.commitment.PolynomialCommitmentScheme CS F Par VPar C VG CRepr CRepr2)
    (ti : Extracted.transcript.Transcript T H I O) (hdC : Extracted.transcript.Hashable C H)
    (tib : Extracted.transcript.TranscriptInputBytes I)
    (RelT : T → Transcript → Prop) (RelIo : _root_.core.io.error.Error → IoErrorKind → Prop)
    (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop) (g1 : G1Codec G₁)
    {delta : Midfall.Fr p} {numBits : Nat}
    (hF : FieldAs w.PrimeFieldInst RF delta) (hF' : FieldMore w.PrimeFieldInst RF numBits)
    (hF'' : FieldMore fub.PrimeFieldInst RF numBits)
    (hreadC : ReadAs RelT RelIo RC (ti.read hdC) (hashableG1 g1))
    (hcommonC : CommonAs ti RelT RelIo RC hdC (hashableG1 g1))
    (hcommonF : CommonAs ti RelT RelIo RF hdF hashableFr)
    (hsq : SqueezeAs ti RelT RF sd)
    (hcloneC : ∀ c, pcs.CommitmentBoundsInst.corecloneCloneInst.clone c = .ok c)
    (hdefault : ∃ d, pcs.CommitmentBoundsInst.coredefaultDefaultInst.default = .ok d ∧ RC d 1)
    (feat : Features) (hfeat : feat.committedInstances = true)
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (vk' : VerifyingKey (Midfall.Fr p) G₁) (hvk : RelKey RF RC vk vk') (hs : Small vk')
    {ci : Slice (alloc.vec.Vec C)} {ci' : Array (Array G₁)}
    (hci : List.Forall₂ (fun (r : alloc.vec.Vec C) (r' : Array G₁) => List.Forall₂ RC r.val r'.toList)
      ci.val ci'.toList)
    {inst : Slice (alloc.vec.Vec (alloc.vec.Vec F))} {inst' : Array (Array (Array (Midfall.Fr p)))}
    (hinst : List.Forall₂ (fun (r : alloc.vec.Vec (alloc.vec.Vec F)) (r' : Array (Array (Midfall.Fr p))) =>
      List.Forall₂ (fun (c : alloc.vec.Vec F) (c' : Array (Midfall.Fr p)) =>
        List.Forall₂ RF c.val c'.toList) r.val r'.toList) inst.val inst'.toList)
    (hsum : ∀ pr ∈ List.zip ci'.toList inst'.toList, pr.1.size + pr.2.size ≤ 2 ^ 29) :
    SameM RelT (RelTrace RF RC) (RelErr' RelIo)
      (Extracted.plonk.verifier.parse_trace w hdF sd fub ord pcs ti hdC tib vk ci inst)
      (parseTrace g1 feat vk' ci' inst')
```

Why each hypothesis:

- `hF''`: the length of an instance column is absorbed as `from_u128` of a cast (`Funs.lean:7571-7573`), and
  that call goes through a **third** path to the field, `fub.PrimeFieldInst`. Nothing in the types says it is
  `w.PrimeFieldInst`. In the generic theorem both paths get their hypothesis; at the instantiation they are
  the same dictionary.
- `hcommonC`, `hcommonF`: Rust's `common` returns a `Result`; the Reference's `tmCommon` cannot fail.
- `hsq`: one squeeze; it has no error case, so it is not a `SameM` (§2.2).
- `hcloneC`, `hdefault`: the pre-fill `vec![default; n]` (`from_elem_global`, `Funs.lean:7461, 7465, 7471`).
  Aeneas's `alloc.vec.from_elem_global_spec` (`Std/Alloc/Vec.lean:413`) needs `clone x = ok x` and gives
  `List.replicate n x`. The field's `clone` is in `FieldMore`.
- `hfeat`: the Reference replaces the committed instances by empty rows when the feature is off
  (`Verifier.lean:158-160`). The extraction has the feature on (`extract.sh` gives no
  `--no-default-features`; patch 03 removes the `cfg`). `Features.solidity` has it on.
- `hsum`: `check_instances` adds two lengths with a checked sum (`Funs.lean:7841`); the Reference adds two
  `Nat`. Without a bound Rust panics where the Reference returns `invalidInstances`. **A fact about the call
  data**, not about the key.
- No hypothesis for the phases: the maximum phase is a `u8`, so `+ 1` cannot overflow.

One more statement, on the Reference's side only: `parseTrace_shape` (new): a successful `parseTrace` gives a
trace with the sizes below, and, with at least one proof, `hchunk` of §2.8.2. The sizes (by reading):

- `advice_commitments`: one row for each proof, each of `cs.num_advice_columns` items;
- `challenges`: `cs.num_challenges` items;
- `lookups`: one row for each proof, each of `cs.lookups.len` items; each `helper_polys` has the number of
  chunks of its lookup;
- `permutations`: one for each proof, each with `numChunksOf columns.size (csDegree - 2)` product
  commitments;
- `trashcans`: one row for each proof, each of `cs.trashcans.len` items.

The number of proofs is `instances.len`, not `committed_instances.len`.

A structure `TraceShape` **already exists** for one proof (`Midfall/Proofs/Algebra/Schedule/Walk.lean:62`,
proved by `reads_parseTrace`, `:76`). Either generalise it to `inst.size` proofs, or state S10 for one proof
and use it as it is. The sizes on Rust's side then follow from `RelTrace` by `List.Forall₂.length_eq`.

#### 2.9.3 The proof strategy

1. **The checks.** `check_same_len` and `check_instances` do not touch the transcript. State them as
   equations: the result is `.ok (.Err InvalidInstances)` or `.ok (.Ok ())` by the truth of the Reference's
   three tests. All three exits give the same error, so the proof need not say which one was taken.
2. **The four `common_*` and `hash_into`.** Under `CommonAs` the error arm is dead. Model:
   `VerifyingKey_evaluate_loop_same` (`Equivalence/Permutation.lean:248`); with the kit,
   `SameRun.loop_yields` at `yields_sliceIter`. The Reference's `for … in row` iterate an `Array`: rewrite
   with `← Array.forIn_toList`, as `Midfall/Proofs/Algebra/Stages/TranscriptVTrace.lean` does, then
   `forIn_yield_run`. The length: a `U128` twin of `cast_u64_val` (`Equivalence/Rules.lean:91`), then
   `FieldMore.from_u128`.
3. **The seven read-and-push functions** (`read_multiplicities`, `…_of_proof`, `read_product_commitments`,
   `read_lookup_commitments`, `…_of_proof`, `read_trashcans`, `…_of_proof`; the first version said ten).
   Each is one `SameRun.pushLoop` (kit, §2.0) with `StepRun.try_last`: the worked example of §2.0.4 is the
   inner call of `read_product_commitments`. Two use `IntoIter` (`yields_intoIter`).
   `read_lookup_commitments_of_proof_loop` has a counter `l` and a second stop test `l = n`
   (`Funs.lean:6129-6130`) that is never taken first, because the row has the length of `cs.lookups`: it
   needs `SameRun.loop_yields` directly, with the counter in the invariant.
4. **`chunk_by_degree` is called twice by Rust** (multiplicities, 6639–6642; lookups, 6135–6138) **and once
   by the Reference**, which keeps the value in the row (`Verifier.lean:232, 252`). The relation on the rows
   of multiplicities must remember it: for item `l`, `lookups'[l].chunkByDegree csDegree = .ok chunked`. Then
   the second call succeeds with a related value, by `chunk_by_degree_same` again.
5. **`read_phases`** (the hard part; no model in the tree). Invariant, for proof `k`, with `pairs_k` the
   Reference's pairs so far (sketch, unchecked):
   ```lean
   List.Forall₂ RC (rows.val[k]).val (scatterIndexed vk'.cs.numAdviceColumns 1 pairs_k).toList
   ```
   with three lemmas on the Reference's side: (a) `scatterIndexed n d (ps ++ [(i, v)])` is the scatter of
   `ps` with place `i` set, for `i < n`; (b) a scan of `List.range n` that reads when a test holds is
   `tmReadN` of the length of the filtered list, zipped with it (by `readN_go_succ`, `readN_go_zero`,
   `Equivalence/Same.lean:85, 96`; Rust's loop goes up, so recurse on the rest of the range); (c)
   `acc.take k ++ [..] ++ acc.drop (k + 1)` is `acc.set k ..`. On Rust's side: `Vec.index_mut_usize_spec`,
   and "the length is unchanged" in every invariant, so that no `index_mut` can fail.
6. **`parse_trace`**: nine `?` in a row and five squeezes. Each `?` is one `SameRun.bind_try`; each squeeze
   one step from `SqueezeAs` (a second, simpler bind rule, new). The proof is then a list of about fourteen
   steps in the order of the table in §2.9.1.

#### 2.9.4 Pitfalls

- **`read_phase` and `read_advice_of_phase` return a triple** `(Result, Vec, T)`, not the pair `SameRun`
  takes. Either state them through a reordering `fun (r, v, t) => ((r, v), t)` (and a relation that ignores
  the vector on an error: Rust returns it partly written, `Funs.lean:6965, 7158`), or add a `SameRun` variant
  for triples to the kit. Decide once, in S0.
- **The challenge loop is inside the `none` arm of the proof loop** of `read_phase` (`Funs.lean:7126-7135`):
  the stop case of the outer rule holds a whole loop.
- **`read_phases_loop` takes the key as about 25 separate arguments** and rebuilds two records at each step
  (7321–7350). In its body `vk` is the permutation key.
- **`transcriptHashableInst` is the field's, `transcriptHashableInst1` the commitment's.** The number in a
  dictionary's name changes between functions (`Clause1` in `check_instances`, `Clause3` in the readers).
- **`parseTrace` never calls `adviceReadOrder`** (`Verifier.lean:110`); it writes the `filterMap` inline. The
  first version named it as the counterpart.
- Names that need French quotes: `«instance»`, `«end»`, `«from»`.

#### 2.9.5 Done when

- A new `Equivalence/Trace.lean` (and `Equivalence/Phases.lean` if it passes 800 lines) with `RelTrace`, the
  extended `RelErr`, the eighteen statements, `parse_trace_same`; on the Reference's side `parseTrace_shape`.
- `#print axioms parse_trace_same` shows Lean's three.
- Budget: 424 Rust lines; stop and ask above 4,200 lines. With the kit the aim is 5 lines a line or less.

### 2.10 S10: `verify_algebraic_constraints` and `prepare`

**Estimate of the first version: 1,500–2,000 lines, 4 sessions. Revised: 1,800–2,500 lines, 5–6 sessions**: four
relations and three lemmas on lists are new, and the pure half needs its own rule. 457 Rust lines (confirmed by
the dossier), 19 loops. Dossier: `dossier-E.md`. Needs every slice before it. This is where the pieces are
joined.

#### 2.10.1 What is being related

| Extracted (`Funs.lean`, line of the `def`) | Reference (`Exec/Verifier.lean`) |
|---|---|
| `push_all` (8186) | the `++` of `collectQueries` (833, 845) |
| `evaluate_trashcans` (8473), `…_of_proof` (8305) | `mapM` (973–975) |
| `evaluate_lookups` (8799), `…_of_proof` (8631) | `mapM` (970–972) |
| `evaluate_permutations` (8961) | `mapM` (967–969) |
| `read_advice_evals` (9077) | `mapM` over `List.range numProofs` (959–961) |
| `instance_evals` (9395), `…_of_proof` (9250) | `oneInstanceQuery` (930–954), `mapM` (955–957) |
| `verify_algebraic_constraints` (10514–10842; 10 loops) | `verifyAlgebraicConstraints` (1052–1099) |
| — its `loop0`, `loop1` (rotation bounds, longest column) | `readAlgebra` (881–976), lines 903–913 |
| — its `loop2` (ones for the simple selectors) | `readFixedEvals` (737–751) |
| — its `loop3` with four inner loops, `loop4` | `collectQueries` (774–845) |
| — the three pure calls (10707–10780) | `linearize` (985–1026) |
| `prepare_owned` (10847) | `Verifier.prepare` (1108) |

The Reference cuts one Rust function in four (`readFixedEvals`, `readAlgebra`, `collectQueries`, `linearize`).
The first version spoke of a "1,400-line definition": the `def` is about 330 lines (10514–10842); 1,400 is the
span with its ten loops.

**A real divergence, on the error class.** Rust subtracts with a check:

Tree: `extraction/lean/Extracted/Funs.lean:10626-10630`
```lean
          let i6 ←
            plonk.circuit.ConstraintSystem.num_simple_selectors
              ffWithSmallOrderMulGroupFClause0_Clause0_Repr3Inst.PrimeFieldInst.FieldInst
              vk.cs
          let i7 ← i5 - i6
```

The Reference models the release build, where the subtraction wraps and the read then runs out of bytes:

Tree: `Midfall/Reference/Exec/Verifier.lean:740-743`
```lean
  let nSimple := cs.numSimpleSelectors
  -- :400, the wrapped usize subtraction described above
  if nSimple > nRead then
    throw (Fault.error (Error.transcript IoErrorKind.unexpectedEof))
```

With more simple selectors than fixed columns Rust gives `.fail` and the Reference gives `Fault.error`.
`SameRun` keeps a panic and an error apart, so the theorem is false without
`numSimpleSelectors ≤ numFixedColumns`. That is the field `fixedSelectorBound` of `VerifyingKey.WellFormed`
(`Midfall/Reference/Exec/VerifyingKey.lean:195`).

**The end.** The scheme is called through the dictionary, and any error becomes `Opening`:

Tree: `extraction/lean/Extracted/Funs.lean:10783-10794`
```lean
                    let (r8, transcript10) ←
                      polycommitmentPolynomialCommitmentSchemeInst.multi_prepare
                        transcriptTranscriptInst transcriptSampleableInst
                        corehashHashInst corecmpOrdInst transcriptHashableInst
                        transcriptHashableInst1
                        transcriptTranscriptInputBytesInst s10 transcript9
                    match r8 with
                    | core.result.Result.Ok guard =>
                      ok (core.result.Result.Ok guard, transcript10)
                    | core.result.Result.Err _ =>
                      ok (core.result.Result.Err plonk.error.Error.Opening,
                        transcript10)
```

Tree: `Midfall/Reference/Exec/Verifier.lean:1093-1099`
```lean
  let t ← StateT.get
  match (pcs.multiPrepare queries).run t with
  | .ok (guard, t2) =>
      StateT.set t2
      pure guard
  | .error (Fault.panic site) => throw (Fault.panic site)
  | .error (Fault.error _) => throw (Fault.error Error.opening)
```

#### 2.10.2 The statements

Sketch (checked; `Sketches.lean`; inside a section with the Reference's instances on `G₁ G₂ Gₜ`):
```lean
def MultiPrepareAs {τ F C VG : Type} (RelT : τ → Transcript → Prop)
    (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop)
    (RelGuard : VG → DualMSM (Midfall.Fr p) G₁ G₂ Gₜ → Prop)
    (mp : Slice (Extracted.poly.query.VerifierQuery F C) → τ →
      Result (core.result.Result VG Extracted.poly.Error × τ))
    (pcs : Pcs p G₁ G₂ Gₜ) : Prop :=
  ∀ (qs : Slice (Extracted.poly.query.VerifierQuery F C)) (qs' : Array (VerifierQuery (Midfall.Fr p) G₁)),
    List.Forall₂ (RelQuery RF RC) qs.val qs'.toList →
      SameM RelT RelGuard (fun _ _ => True) (mp qs) (pcs.multiPrepare qs')

def SmallInstances {α : Type} (inst' : Array (Array (Array α))) : Prop :=
  ∀ row ∈ inst'.toList, ∀ col ∈ row.toList, col.size ≤ 2 ^ 29
```

The error relation of `MultiPrepareAs` is `True`: both callers discard the scheme's error. A panic of the
scheme stays a panic on both sides. `RelGuard` is free in S10; S11 fixes it for KZG.

Sketch (checked in full in `Sketches.lean`, Appendix B; abbreviated here: each `--` line stands for the
hypotheses it names):
```lean
theorem prepare_same {F CS T Repr Repr5 Par VPar C VG CRepr CRepr2 H I O : Type} [One G₁]
    (w : Extracted.ff.WithSmallOrderMulGroup F Repr 3#u8)
    (pcsd : Extracted.poly.commitment.PolynomialCommitmentScheme CS F Par VPar C VG CRepr CRepr2)
    (ti : Extracted.transcript.Transcript T H I O) (hdF : Extracted.transcript.Hashable F H)
    (sd : Extracted.transcript.Sampleable F H) (fub : Extracted.ff.FromUniformBytes F Repr5 64#usize)
    (hh : core.hash.Hash F) (ord : core.cmp.Ord F) (hdC : Extracted.transcript.Hashable C H)
    (tib : Extracted.transcript.TranscriptInputBytes I)
    -- RelT RelIo RF RC g1, hF hF' hF'' hreadC hcommonC hcommonF hsq hcloneC hdefault: as in §2.9.2
    (RelGuard : VG → DualMSM (Midfall.Fr p) G₁ G₂ Gₜ → Prop)
    (hreadF : ReadAs RelT RelIo RF (ti.read hdF) hashableFr)
    (pcs : Pcs p G₁ G₂ Gₜ)
    (hmp : MultiPrepareAs RelT RF RC RelGuard (pcsd.multi_prepare ti sd hh ord hdF hdC tib) pcs)
    (feat : Features) (hfeat : feat = Features.solidity)
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (vk' : VerifyingKey (Midfall.Fr p) G₁) (hvk : RelKey RF RC vk vk') (hwf : vk'.WellFormed feat)
    (hs : Small vk')
    -- hci hinst: the committed instances and the instances, related
    (hsi : SmallInstances inst') (hone : inst'.size = 1) :
    SameM RelT RelGuard (RelErr' RelIo)
      (Extracted.plonk.verifier.prepare_owned w pcsd ti hdF sd fub hh ord hdC tib vk ci inst)
      (Verifier.prepare g1 delta feat pcs vk' ci' inst')
```

Why each new hypothesis:

- `hwf.fixedSelectorBound`: the divergence above. `hwf.domainConsistent` gives `n = 2 ^ k`, so `1 ≤ n`: Rust
  computes `n - 1` with a check (`Funs.lean:10573`), which fails at `n = 0` where the Reference has 0.
  `hwf.fixedQueriesBound` gives room for the `Vec::insert` of `loop2`.
- `hwf.instanceRotZero` (`VerifyingKey.lean:212`): with every instance rotation 0 the smallest and largest
  rotations are 0 and three checked `i32` operations are trivial (`-. min_rotation` 10590,
  `max_rotation - rotation` 9207, and the cast). Without it a bound `max_rotation + |min_rotation| ≤ i32::MAX`
  is needed; it is not in `Small`.
- `hsi`: `i3 + min_rotation_abs` (`Funs.lean:10594`) is a checked `i32` sum of the longest instance column
  and a rotation; the Reference wraps (`Verifier.lean:921`). **A fact about the call data.** The first version
  put all bounds on the key.
- `hwf` is the Reference's own class of keys. The final theorem has the generator's class instead
  (`Supported`, `Midfall/Spec/Supported.lean:297`), which has `instanceQueriesCur` (309), the twin of
  `instanceRotZero`. No theorem derives `WellFormed` from `Supported` today; whether `Supported` gives
  `fixedSelectorBound` was not checked. If it does not, the bound is a new condition on the key (§3.4).
- `hfeat`: fixes the two `if` on features in the Reference (`Verifier.lean:890-891, 1065`).
- `hone`: one proof. It is what lets the existing `TraceShape` serve (§2.9.2) and what the generator emits.
  Drop it if `parseTrace_shape` is proved for any number.
- `-. max_rotation` (10592) needs nothing: the loop keeps `max_rotation ≥ 0`. The first version listed it as
  a divergence.

#### 2.10.3 The proof strategy

Never unfold `verify_algebraic_constraints` whole in one `simp`. The proof is a chain of steps in the order
of the body; each step is a lemma proved before.

1. **The helpers.** `push_all`: an `IntoIter` *is* the vector of the items left
   (`Aeneas/Std/Alloc/Vec/IntoIter.lean:14`), so the loop is `out ++ items` by `SameV.loop_yields` at
   `yields_intoIter` (no failure but the push bound). The five `evaluate_*` and `read_advice_evals`: one
   `SameRun.pushLoop` each, with `Committed_evaluate_same` (`Equivalence/Permutation.lean:441`),
   `trash_Committed_evaluate_same` (`Equivalence/Trash.lean:196`), S5's `logup_Committed_evaluate_same`, and
   `read_n_same` (S2). `instance_evals_of_proof`: a read or an inner product per query
   (`Committed_evaluate_loop_same`, `Equivalence/Permutation.lean:340`, is the model of "a read under a
   condition"); the window `Slice.index … SliceIndexRangeUsizeSlice` against `(drop offset).take size`.
2. **`loop0`, `loop1`**: pure folds; `SameV.loop_yields` with a step that cannot fail. `loop0`'s invariant
   includes `min_rotation ≤ 0 ≤ max_rotation`.
3. **`loop2` against `readFixedEvals`.** Restate the Reference's fold over `zip (range n) queries` as a fold
   from item `k`. One lemma: `i ≤ l.length → l.insertIdx i v = l.take i ++ [v] ++ l.drop i` (not found in
   core or Mathlib in this form; an induction with `List.insertIdx_zero`, `List.insertIdx_succ_cons`). Rust's
   `if idx > len { panic }` became a `massert` placed before the `if` (`Funs.lean:9639`). The main library
   has `insertOnes` and `readFixedEvals_simple` (`Midfall/Proofs/Quotient/Selector.lean:47, 93`).
4. **`loop3` against `collectQueries`.** Rust appends to one vector; the Reference builds `perProof`, then
   `flatten`, then `++`. Prove the append form: from `queries` the loop returns `queries ++ q`, with `q`
   related to the Reference's list (the shape of `expressions_loop0_same`,
   `Equivalence/Expressions.lean:263`; the nested model is `gates_loop_same`, `Equivalence/Gates.lean:401`).
   `nb6` is the minimum of seven lengths by six `core.cmp.min` (10725–10735) against six `List.zip`
   (785–788): `usize_min_ok` six times; state once a lemma that gives the seven items from `proof < nb6`.
   The four inner pieces use S6's theorems.
5. **`loop4`** skips a query by `cont`; the Reference filters before `mapM` (835–837). One lemma turns
   `filter` then `mapM` into `mapM` with `pure []` and `flatten`.
6. **The pure half.** The three calls (S8, S7, and the push) are in the same `do` as the reads; the Reference
   has `StateT.lift (linearize …)`. `SameRun.lift_bind` (kit) carries a `SameV` into a `SameRun`; it needs
   `hne`: the Reference's pure half never returns `Fault.error`. Prove that once for `linearize` (by reading,
   its faults are all panics).
7. **The chain**: eight `?` (`cf` to `cf7`), each one `SameRun.bind_try`; the squeeze of `x` by `SqueezeAs`;
   then the ninth match, `match r8`, by `hmp`: three cases of `SameRun`. The first version counted nine `?`.
8. **`prepare_owned`**: `SameRun.bind_try` with `parse_trace_same`, then step 7's theorem. The shape facts
   that the second half needs (`hchunk`, the row lengths) come from `parseTrace_shape` at the Reference's
   value and move to Rust's side through `RelTrace`.

#### 2.10.4 Pitfalls

- **The loops rebuild the constraint system.** `loop2`, `loop3`, `loop3_loop2`, `loop4` take the 20 fields of
  `ConstraintSystem` one by one and rebuild the record in the body (`Funs.lean:9586-9605, 10228-10257,
  9967-9995, 10418-10437`). `simp` shows the whole record at each use. State each body lemma with `vk.cs` in
  place of the rebuilt record (equal by `rfl`, eta for structures) and generalise.
- **The dictionaries come in another order** than in the helpers: `prepare_owned` and
  `verify_algebraic_constraints` take ten (`w pcs ti hdF sd fub hash ord hdC tib`), the helpers nine
  (`w hdF sd fub ord pcs ti hdC tib`). See the call at `Funs.lean:10889-10895`.
- **`partially_evaluate_identities_verifier` takes the whole `Evaluated` vectors** (10711–10713); the
  Reference passes `.map (·.sets)`, `.map (·.evaluated)` (1009–1011). §2.8.2 states its relations through
  the projections for this reason.
- **An `Err` keeps no promise on the transcript.** The eight `Break` arms return eight different transcripts;
  `SameRun` ignores them.
- **Elaboration time.** A lemma that mentions `loop3.body` elaborates the body. Keep one loop per file
  section and build with a long timeout.
- **Three axioms are reached through callees**: `Option`'s `eq` in `has_simple_selector_col`
  (`Funs.lean:893`), `unsigned_abs` in `rotate_omega` (2860), `CtOption.unwrap_or` in `l_i_range_between`
  (3628). Without S1's models, `loop2`, `loop4` and the window cannot be proved at all.

#### 2.10.5 Done when

- New `Equivalence/Algebra.lean` (helpers, `loop0`–`loop2`), `Equivalence/Collect.lean` (`loop3`, `loop4`),
  `Equivalence/Prepare.lean` (`verify_algebraic_constraints_same`, `prepare_same`).
- `#print axioms prepare_same` shows Lean's three.
- Budget: 457 Rust lines; stop and ask above 4,600 lines. This slice ends milestone M4 (§5).

### 2.11 S11: multi-open

**Estimate: 2,500–3,500 lines, 6–8 sessions** (the first version's; kept, with more doubt: §2.11.2 and the
new relation `SameE` are not in it). 545 Rust lines by the `Source:` comments (577 with the opaque
`msm_specific` and `pi_label`; the first version said 570), 37 loops. Dossier: `dossier-F.md`, part S11.
Needs S0–S3 only; it can run beside S4–S10. **Read §2.11.2 first: one decision is due before this slice
starts.**

#### 2.11.1 What is being related

The slice has five steps; the lines are those of the `def` in `Funs.lean`.

- **(a) Queries, equalities, terms** (41 Rust lines, 1 loop). `CommitSlot`'s `eq` (12176),
  `CommitmentReference`'s `eq` (12355), the accessors (12047–12125), `as_terms` (12522). Reference:
  `kzgCommitBeq` (`Exec/Kzg/MultiOpen.lean:88`), `asTerms` (`Exec/Query.lean:152`).
- **(b) The grouping** (202 lines, 14 loops). `same_indices` (12579), `position_of_set` (12623),
  `points_of_set` (12664), `set_eval` (12728), `insert_sorted` (12770), `sorted_set` (12818),
  `group_by_sets` (12882), `position_of_commitment` (12934), `position` (12977), `CommitmentData.new`
  (12988), `group_by_commitments` (13087), `position_of_index` (13131), `construct_intermediate_sets`
  (13314). Reference: `constructIntermediateSets` (`Exec/Kzg/Utils.lean:153-225`), with its local `pass1`,
  `pass2`, `pass3`.
- **(c) The MSM operations** (80 lines, 9 loops). `scale` (11084), `msm_inner_product` (11342), `add_msm`
  (13511), `append_term` (13539), `eval` (13560), `labels_collapsible` (13623), `collapse` (13631), `init`
  (13667). Reference: `Exec/Kzg/Msm.lean:108-195`.
- **(d) The order** (15 lines, 2 loops). `order_by_size` (13796). Reference: `sortById`
  (`Exec/Kzg/MultiOpen.lean:133`).
- **(e) The function** (207 lines, 11 loops). `read_evals` (13808), `multi_prepare` (14804; body
  14832–15067). Reference: `multiPrepare` (`Exec/Kzg/MultiOpen.lean:389`), which is `phaseA` (297), `phaseB`
  (334), `phaseC` (351).

The first version's line numbers for this slice were those of first loop bodies. The `def` keyword of the
`<KZG>` definitions stands alone on its line: search the names with leading blanks.

The grouping keeps a sorted vector of point indexes. Rust drops a value that is already there:

Tree: `extraction/lean/Extracted/Funs.lean:12776-12783`
```lean
  if p = i
  then alloc.vec.Vec.push v x
  else
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v p
    if i1 != x
    then alloc.vec.Vec.insert v p x
    else ok v
```

The Reference keeps it:

Tree: `Midfall/Reference/Exec/Kzg/Utils.lean:103-109`
```lean
def natSort : List Nat -> List Nat
  | [] => []
  | x :: xs => insert x (natSort xs)
where
  insert : Nat -> List Nat -> List Nat
    | x, [] => [x]
    | x, y :: ys => if x <= y then x :: y :: ys else y :: insert x ys
```

They agree on lists without duplicates. Pass 1 gives that.

#### 2.11.2 The `debug_assert!` of `collapse`: decide first

Rust, as extracted (a debug build):

Tree: `extraction/lean/Extracted/Funs.lean:13642-13644`
```lean
  let s := alloc.vec.Vec.deref self.labels
  let b ← poly.kzg.msm.labels_collapsible s
  massert b
```

The Reference, on purpose (it models the release build):

Tree: `Midfall/Reference/Exec/Kzg/Msm.lean:179-181`
```lean
def collapse {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    (m : MSMKZG (Fr p) G₁) : Except Fault (MSMKZG (Fr p) G₁) := do
  pure (fromBase (← evalChecked m))
```

`labels_collapsible` is true when every label is `Advice` or `NoLabel` (`Funs.lean:13596-13610`).
`multi_prepare` collapses the MSM of every point set but the first of the sorted order. So **the extracted
function fails where the Reference succeeds** as soon as a commitment labelled `Instance`, `Fixed` or
`Permutation`, or the linearization commitment (whose terms carry `Fixed` labels), lies in a point set that is
not sorted first. Without a hypothesis `multi_prepare_same` is false, and so are `verify_same` and
`gen_certified_extracted` as equivalences. The first version listed this assert among "other risks".

When it happens (by reading, in the dossier S11.8; not tested): a committed instance column or a fixed column
opened at a rotation other than the current one, or at two rotations; or another one-point set met by the
grouping before `{x}`. `CountsAgree` (`Midfall/Spec/Schedule.lean:214`, required by
`Midfall/Spec/Supported.lean:347`) excludes only part of this. Whether Nightfall's key satisfies the condition
was not checked. The call test does not show it: `extraction/rusttest/run.sh:40` builds with `--release`,
where the assert is compiled out.

Three ways out. **Log the choice as a decision of PLAN §3 before any proof of step (e).**

1. **A hypothesis on the key**, decidable, stated on the Reference's side (for example with `labelsCollapsible`
   below, over the labels that `multiPrepare` collapses), carried up to the final theorem.
2. **Drop the assert from the copy** (patch 04, at its line 537). The copy is then the release build, which is
   what the Reference models and what the on-chain comparison is about. It changes the extracted program, so
   it needs the patch's entry in `EXTRACTION-PLAN.md` and a new extraction.
3. **One direction only**: "the extraction accepts → the Reference accepts" holds without the hypothesis,
   since the assert can only make the extraction fail (not proved).

A cheap check before deciding: run the existing call test once without `--release`.

#### 2.11.3 The statements

Sketch (checked; `Sketches.lean`):
```lean
def SameE {α β ε : Type} (R : α → β → Prop) (x : Result (core.result.Result α ε)) (y : Except Fault β) :
    Prop :=
  match y with
  | .ok b => ∃ a, x = .ok (.Ok a) ∧ R a b
  | .error (.error _) => ∃ e, x = .ok (.Err e)
  | .error (.panic _) => ∃ e, x = .fail e

def labelsCollapsible (ls : List CommitmentLabel) : Bool :=
  ls.all fun l => match l with
    | .advice _ | .noLabel => true
    | _ => false

theorem labels_collapsible_same (ls : Slice Extracted.poly.query.CommitmentLabel)
    (ls' : List CommitmentLabel) (h : List.Forall₂ RelLabel ls.val ls') :
    Extracted.poly.kzg.msm.labels_collapsible ls = .ok (labelsCollapsible ls')

structure RelMsm {E Fr G1 G2 G2P R1 R2 : Type} (RF : Fr → Midfall.Fr p → Prop) (RC : G1 → G₁ → Prop)
    (m : Extracted.poly.kzg.msm.MSMKZG E Fr G1 G2 G2P R1 R2) (m' : MSMKZG (Midfall.Fr p) G₁) : Prop where
  scalars : List.Forall₂ RF m.scalars.val m'.scalars.toList
  bases : List.Forall₂ RC m.bases.val m'.bases.toList
  labels : List.Forall₂ RelLabel m.labels.val m'.labels.toList

structure RelDual {E Fr G1 G2 G2P R1 R2 : Type} (RF : Fr → Midfall.Fr p → Prop) (RC : G1 → G₁ → Prop)
    (d : Extracted.poly.kzg.msm.DualMSM E Fr G1 G2 G2P R1 R2)
    (d' : DualMSM (Midfall.Fr p) G₁ G₂ Gₜ) : Prop where
  left : RelMsm RF RC d.left d'.left
  right : RelMsm RF RC d.right d'.right
```

`SameE` is **new and needed**: `construct_intermediate_sets` and `group_by_commitments` are pure and return a
Rust `Result`. `SameV` sends every `Fault` to `.fail`; `SameM` wants a transcript. `SameE` says nothing of
which error: a duplicate is `DuplicatedQuery` in Rust and `Error.opening` in the Reference, a failed read is
`SamplingError` against `Error.transcript k`. That is enough, because both callers replace any error by
`Opening` (§2.10.1).

Sketch (unchecked; the dictionaries of `multi_prepare` are eleven, `Funs.lean:14810-14825`):
```lean
theorem multi_prepare_same … (hF : FieldAs ke.ffPrimeFieldInst RF delta) (hF' : FieldMore …)
    (hG : GroupAs ke.groupGroupInst RC) (hreadF : ReadAs …) (hreadC : ReadAs …) (hsq : SqueezeAs …)
    (hcollapse : …)                      -- §2.11.2, if way 1 is chosen
    (hterms : total number of terms ≤ 2 ^ 29) :
    MultiPrepareAs RelT RF RC (RelDual RF RC)
      (… .multi_prepare ke … ti sd ord hh hdF hdC tib) (Pcs.kzg g1 fc Features.solidity false)
```

It is stated as `MultiPrepareAs` (§2.10.2), so that it plugs into `prepare_same` with no glue. `Pcs.kzg` is
`Midfall/Reference/Exec/Pcs.lean:101`. `dummyQueries = false` and `Features.solidity` remove four `if` of the
Reference. `hterms` belongs in `Small`: the pushes of `msm_inner_product` and `add_msm` add the sizes of all
MSMs; the Reference has no bound.

#### 2.11.4 The proof strategy

In the order (a) to (e); each step is usable alone.

- **(a)** `CommitSlot.eq` is 165 lines, almost all unreachable arms (the discriminants are compared first,
  `Funs.lean:12182`): prove `= .ok (decide (s = s'))` by `cases` on both and `simp`. `CommitmentReference.eq`
  against `kzgCommitBeq`: needs the dictionary's `eq` on points total and equal to the Reference's `==`
  (`GroupAs`), and `PartialEqVec.eq`'s lemma. `as_terms`: one push loop.
- **(b) The grouping**, with `SameE`. Two routes:
  1. *Through the specifications.* `Midfall/Proofs/Grouping/` already has `Inv1` and `pass1_spec`
     (`Pass1.lean:138, 339`), `pass2_spec`, `pass3_spec` (`Passes.lean:96, 230`), `grouping_ok`,
     `grouping_err` (`Result.lean:75, 65`). Prove that Rust's three loops meet the same specification. Limit:
     `grouping_err` says only "some `.error e`"; the equivalence must know it is a `Fault.error`, not a panic.
     A sharper lemma is needed.
  2. *A simulation*, pass by pass, with no specification: relate Rust's three parallel vectors
     (`commitment_map`, `set_map_commitments`, `set_map_sets`) to the Reference's two lists at each step.
     The invariants to carry (by reading; the lines of `Funs.lean` were checked, the claims were not proved):
     - `points` has no duplicates (pass 1 pushes a point only when `position` finds none);
     - each `point_indices` has no duplicates and each of its items is `< points.len()` (needed for
       `sorted_set = natSort` and for the index at `Funs.lean:12645` against `listAt`);
     - the commitments of `commitment_map` are pairwise different under `eq` (so the first match is the only
       match; `set_eval` rewrites every match);
     - `sets` has no duplicates, each set is the sorted `point_indices` of its commitment, and none is empty
       (the `massert (¬ b)` at 13229);
     - `evals.len() = point_indices.len()` (so the write at 12701 is in range and `arraySetD` writes);
     - every lookup of pass 3 succeeds (the four `Option.unwrap` at 13218, 13224, 13233, 13236);
     - every set number below `sets.len()` has at least one commitment (`evals_set[0]` at 11001).
     The `unwrap` and `massert` lines need these only to show that the two sides succeed together. Since the
     relation lets both sides panic together, a lighter proof is open: show "both find, or both fail" for
     each lookup with no invariant, and keep the invariants for the places where the Reference does not
     panic: `natSort`, `arraySetD`, `listAt`.
  Start with route 2 for pass 1 (it is where the error arises), and decide after it.
  The four risks of the first version, each with what it needs:
  - `set_eval` writes in place against `arraySetD` (`Utils.lean:223`): position `<` length;
    `size_arraySetD`, `getElem?_arraySetD` exist (`Midfall/Proofs/Grouping/Passes.lean:155, 161`).
  - `insert_sorted` against `natSort.insert`: no duplicates in `point_indices`; `natSort_perm`,
    `natSort_sorted` exist (`Midfall/Proofs/Lists.lean:98, 122`).
  - `set_eval` calls `eq c cd.commitment`, the Reference `eqC cd.commitment q.commitment`
    (`Funs.lean:12694`, `Utils.lean:221`): symmetry of the related `eq`.
  - `position` is used on points (the field's `eq`) **and** on commitments (`Funs.lean:13221-13223`).
- **(c) The MSM operations.** `scale`, `add_msm`, `append_term`, `init`: push loops and field operations
  (`SameV.pushLoop`). `msm_inner_product`: both sides stop at the shorter of the MSMs and the scalars
  (`Funs.lean:11357`, `Msm.lean:199`). `eval`: through `msm_specific`, an axiom: needs S1's model or a
  hypothesis `MsmAs`. `collapse`: §2.11.2. The Reference's side has `collapse_ok`, `wf_addMsm`, `wf_scale`
  (`Midfall/Proofs/Algebra/Stages/OpeningMsm.lean:155, 113, 119`).
- **(d) `order_by_size`** inserts the indexes `0, 1, 2, …` forwards, past every entry whose set is not longer;
  `sortById` inserts from the right with the key `(size, index)`. Both give the list ordered by
  `(size, index)`. Prove: both results are sorted for that order and are permutations of `range n`
  (`sortById_perm` exists, `Midfall/Proofs/Lists.lean:132`); a sorted permutation is unique. Note: `≤` on
  `Nat × Nat` is componentwise in Mathlib, not lexicographic; on `List.range n` the inserted index is smaller
  than all those in the list, so the test is `size i ≤ size j`. The proof needs that remark.
- **(e) `multi_prepare`**: do not unfold it whole. Follow the Reference's cut: `phaseA` (to the read of
  `f_com`), `phaseB` (the reads; it mentions neither the group nor the pairing: prove it first), `phaseC`.
  State one lemma per phase on the corresponding segment of the body. The reads go through `map_err` and a
  closure that returns `SamplingError` (`Funs.lean:13848-13850`); `read_error_case` does not apply; Aeneas has
  the two lemmas of `Result.map_err` (`Std/Core/CoreResult.lean:84, 90`). `read_evals` is `read_n`; the
  Reference has `(List.range n).mapM (fun _ => tmRead hashableFr)` (`MultiOpen.lean:344`), not `tmReadN`: one
  lemma joins them. The fold for `f_eval` counts down (`Funs.lean:14677-14679`) against a fold over a reversed
  zip: at `set = k` the items left are `(l.take k).reverse`. `invert().unwrap()` (14707–14708) as in S5.

#### 2.11.5 Pitfalls

- **Loop 6 indexes three vectors by `order[k]`** with `Vec.index` (`Funs.lean:14541-14559`); the Reference
  uses `filterMap (fun i => xs[i]?)` (`MultiOpen.lean:197`), which drops a missing entry. Equal only because
  `order` is a permutation of `0..n` and the three vectors have length `n`. Carry both facts.
- **Clones everywhere.** Loop 4 clones a vector of MSMs before the inner product (14396–14400); the call for
  `final_com` does not (14986). Each `clone` must be the identity: derived `Clone`s of `CommitmentLabel`
  (through the `String` clone axiom), `CommitSlot`, `CommitmentReference`, `VerifierQuery`, `MSMKZG`.
- **Three axioms must return `.ok`**: `String`'s `clone`, `String::from`, `pi_label`. S1 models them.
- **The dictionaries differ from loop to loop**: loops 0, 2, 3 take none; `loop1_loop0` and loop 8 take only
  `KzgEngineInst`. The method in the KZG instance takes its dictionaries in another order than the trait's
  field; look at the instance record.
- **The three `closure` definitions** (13820, 13893, 13966) run backwards in the file and forwards in the
  function.

#### 2.11.6 Done when

- New `Equivalence/Kzg/` with `QueryEq.lean` (a), `Grouping.lean` (b), `Msm.lean` (c), `Order.lean` (d),
  `MultiPrepare.lean` (e); `SameE` in `Equivalence/Same.lean`.
- `#print axioms multi_prepare_same` shows Lean's three (with `msm_specific` a definition, §2.1), or those and
  nothing of `Extracted`.
- The decision of §2.11.2 is in PLAN §3.
- Budget: 545 Rust lines; stop and ask above 5,400 lines. Step (b) alone: 202 Rust lines, stop above 2,000.

### 2.12 S12: the verdict, the entry point, the final theorem

**Estimate of the first version: 400–600 lines, 2 sessions. Revised: 800–1,200 lines, 3–4 sessions**: the
instantiation needs about seven dictionary records written by hand and a function from the Reference's key to
Rust's. 18 extracted Rust lines, about 30 with the entry point that is still to be written. Dossier:
`dossier-F.md`, part S12.

#### 2.12.1 What is being related

| Extracted (`Funs.lean`) | Reference |
|---|---|
| `DualMSM.check` (15072; body 15085–15111) | `DualMSM.check` (`Exec/Kzg/Msm.lean:265`) |
| `…Guard…verify` (15116; body 15130–15133) | `DualMSM.verify` (`Exec/Kzg/Msm.lean:291`) |
| `KzgEngine.pairing_check` (a field, `Types.lean:1080`) | the sum of two `P.e` (`Msm.lean:273-276`) |
| **`verify_bytes`: does not exist** | `Reference.verify` (`Midfall/Reference/Verdict.lean:88`) |

Tree: `extraction/lean/Extracted/Funs.lean:15130-15133`
```lean
  let b ← poly.kzg.msm.DualMSM.check KzgEngineInst self params
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err poly.Error.OpeningError)
```

Tree: `Midfall/Reference/Verdict.lean:88-94`
```lean
def verify (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (π : Bytes) : Except Fault Unit := do
  let (g, t) ← (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
    (Transcript.initWithHash H π)
  t.assertEmpty
  unless DualMSM.check g params do throw (Fault.error Error.opening)
```

The first version compared with `verifyNativeWith` (`Midfall/Reference/Exec/Native.lean:143`). That function
starts from `Transcript.initFromBytes`, which fixes Keccak. The generic theorem has a hash `H` (through
`HashAs`), so its target is `Reference.verify`, which is also what `docs/AENEAS-PLAN.md` §4.3 states and what
`gen_certified`'s `S.RustAccepts H …` unfolds to. `verify_keccak` (`Verdict.lean:143`) joins the two by `rfl`.

#### 2.12.2 The entry point: patch `06-K9-verify-bytes`

Nothing extracted composes `init_from_bytes`, `prepare`, `assert_empty`, `verify`. The composition is in the
test of the generator's crate (`proofs/solidity-verifier/src/test.rs:362-374` at the pin), outside the copy.
The patch adds one function to the copied crate. What it must settle:

- It calls `prepare_owned` (`Funs.lean:10847`), the extracted root, not `prepare`.
- It returns `Err` where the test has `expect`, so that the theorem can read `= .ok (.Ok ())`.
- The committed instance is `[identity]`, one proof, one public column, as the Reference's
  `[[1]] [[inst.toList]]`.
- It takes the verifier's parameters as an argument: `params.verifier_params()` stays outside.
- Sketch of the Rust (unchecked; names of the crate not verified):
  ```rust
  pub fn verify_bytes<F, CS, T>(vk: &VerifyingKey<F, CS>, params: &CS::VerifierParameters,
      instances: &[F], proof: &[u8]) -> Result<(), Error> {
      let mut transcript = T::init_from_bytes(proof);
      let guard = prepare_owned(vk, &[vec![CS::Commitment::default()]], &[vec![instances.to_vec()]],
          &mut transcript)?;
      transcript.assert_empty().map_err(Error::from)?;
      guard.verify(params).map_err(|_| Error::Opening)
  }
  ```
- Procedure: `EXTRACTION-PLAN.md` §3 (kind K9), one entry there with what it changes and why; then
  `python3 tools/gates.py --regenerate` must reproduce the files byte for byte.

**Write this patch at milestone M1, not at the end** (§5): it is the cheapest test that Charon and
Aeneas accept the composition.

#### 2.12.3 The statements

Sketch (checked; `Sketches.lean`):
```lean
def PairingAs {E Fr G1 G2 G2P R1 R2 : Type} (ke : Extracted.poly.kzg.KzgEngine E Fr G1 G2 G2P R1 R2)
    (RC : G1 → G₁ → Prop) (RP : G2P → G₂ → Prop) : Prop :=
  ∀ l r s n l' r' s' n', RC l l' → RC r r' → RP s s' → RP n n' →
    ke.pairing_check l r s n = .ok (decideBool (P.decEqGₜ
      (Additive.toMul (P.e (Additive.ofMul l') (Additive.ofMul s') +
        P.e (Additive.ofMul r') (Additive.ofMul n'))) 1))

theorem check_same {E Fr G1 G2 G2P R1 R2 : Type} (ke : Extracted.poly.kzg.KzgEngine E Fr G1 G2 G2P R1 R2)
    (RF : Fr → Midfall.Fr p → Prop) (RC : G1 → G₁ → Prop) (RP : G2P → G₂ → Prop)
    {delta : Midfall.Fr p} {numBits : Nat}
    (hF : FieldAs ke.ffPrimeFieldInst RF delta) (hF' : FieldMore ke.ffPrimeFieldInst RF numBits)
    (hpair : PairingAs (Gₜ := Gₜ) ke RC RP)
    (d : Extracted.poly.kzg.msm.DualMSM E Fr G1 G2 G2P R1 R2) (d' : DualMSM (Midfall.Fr p) G₁ G₂ Gₜ)
    (hd : RelDual RF RC d d')
    (hleft : d'.left.bases.size = 1 ∧ d'.left.scalars.size = 1) (hright : 2 ≤ d'.right.scalars.size)
    (hrw : d'.right.scalars.size = d'.right.bases.size)
    (params : Extracted.poly.kzg.params.ParamsVerifierKZG E Fr G1 G2 G2P R1 R2)
    (params' : ParamsVerifierKZG G₁ G₂)
    (hs : RP params.s_g2_prepared params'.sG2Prepared) (hn : RP params.n_g2_prepared params'.nG2Prepared) :
    Extracted.poly.kzg.msm.DualMSM.check ke d params = .ok (DualMSM.check d' params')
```

`RP` relates a prepared point of `G2` to a point: Rust's parameters hold prepared points, the Reference's plain
ones. `hleft`, `hright`, `hrw`: Rust's `check` indexes `bases[0]` (`Funs.lean:15099-15100`) and `eval` does
too (13582); the Reference's `check` is a `Bool` and uses `getD`. The three facts hold for the result of
`multi_prepare` (`Funs.lean:15010-15036`): add them to the conclusion of `multi_prepare_same` (strengthen
`RelGuard`) rather than prove them here. Not in the sketch: the hypothesis on the group (`GroupAs`, §2.1) and,
if `msm_specific` stays an axiom, `MsmAs`; `eval` reaches it at 13587 and 13591.

The final theorem, generic (sketch, unchecked; `verify_bytes` does not exist yet):
```lean
theorem verify_same … (hash : HashAs th RH RI RO H) (hrepr : field and point encodings, §2.2)
    (hF : FieldAs …) (hF' : FieldMore …) (hG : GroupAs …) (hpair : PairingAs ke RC RP)
    (hvk : RelKey RF RC vk vk') (hpar : RelParams RP params params') (hinst : Forall₂ RF inst.val inst'.toList)
    (hb : RelBytes proof.val π)
    (hwf : vk'.WellFormed Features.solidity) (hs : Small vk') (hsi : inst'.size ≤ 2 ^ 29)
    (hcollapse : …)   -- §2.11.2, if way 1 is chosen
    (hE : E.dummyQueries = false) (hc : RustConstants E) :
    Extracted.verify_bytes … vk params inst proof = .ok (.Ok ()) ↔
      Reference.verify (Gₜ := Gₜ) E H Features.solidity params' vk' inst' π = .ok ()
```

and instantiated: the same with the model dictionaries of S1 (`RF := Eq`, `RC := Eq`), where `FieldAs`,
`FieldMore`, `GroupAs`, `HashAs` and the encodings are proved, and only `PairingAs` and the curve's MSM (if not
a definition) remain. Then `gen_certified_extracted` (the statement is in `docs/AENEAS-PLAN.md` §4.3, lines
479–492) follows from `gen_certified` (`Midfall/Proofs/Main.lean:105`) by rewriting `S.RustAccepts` with
`verify_same`.

Names of `AENEAS-PLAN.md` §4.3 that do not exist in the tree yet: `RustKey`, `Extracted.features`,
`Extracted.verify_bytes`, `ExtractedVerdict`, `ExtractedAccepts`, `verify_same`, `gen_certified_extracted`,
`dict`, `RelParams`, `RelInst`. (`RelKey`, `RelBytes`, `RelDual` exist only in the scratch file.) Take
`Extracted.features` to be `Features.solidity`.

#### 2.12.4 The proof strategy

1. `check_same`: unfold `check` (40 lines). The one-term shortcut on the left is written twice in Rust (in
   `check` and in `eval`) and once in the Reference (in `eval`, `Msm.lean:148-152`): unfold both. Then
   `eval`'s equation from S11(c), twice, and `hpair`.
2. `Guard::verify`: `check_same` and an `if`.
3. `verify_same`, left to right and right to left at once, as a `SameRun` chain of four steps:
   `init_from_bytes_same` (S2), `prepare_same` (S10) with `multi_prepare_same` (S11) for `hmp`,
   `assert_empty_same` (S2), step 2. The Reference's `prepare (Gₜ := Gₜ) E F vk …`
   (`Midfall/Reference/Exec/Native.lean:164`) unfolds to `Verifier.prepare` at `Pcs.kzg`; check that by `rfl`
   first.
4. The instantiation: build the dictionary records by hand (no record is generated for `CircuitTranscript`,
   the scheme, `Guard`, `Hashable`, `Sampleable`, `KzgEngine`, `ff.Field`; §2.1), and prove each `…As` at
   them.
5. `gen_certified_extracted`: needs, for the direction "the Reference accepts → the extraction accepts", Rust
   values related to the Reference's key. `ExtractedVerdict` quantifies over them existentially. With
   `RF := Eq` this is a function from the Reference's key to Rust's structure (new, about 100 lines: one
   `Usize.ofNat` per count, under `Small`), or a hypothesis that one exists. `AENEAS-PLAN.md` §4.3 does not mention it.

#### 2.12.5 Pitfalls

- **The equivalence is false without the hypothesis of §2.11.2**, unless the assert is dropped.
- **`gen_certified_extracted` does not cover the calldata conversion nor the accumulator**:
  `Reference.repack` and `Reference.accumulatorOk` stay the Reference's (§4).
- **`Features.of I.render = Features.solidity`** is a condition on the generator's input: truncated challenges
  and none of the two `outer…` features. State it; do not hide it in a definition.
- **"No trusted file changes"** (first version) needs a caveat: S1's models are written in
  `Extracted/FunsExternal.lean`, hand-written text that the theorem then depends on. It is trusted text of
  the extraction package (decision 149 treats it so). List the models in `extraction/README.md`.
- The group is written multiplicatively in the Reference: `P.g₁⁻¹` (`MultiOpen.lean:372`) is Rust's
  `-generator`.

#### 2.12.6 Done when

- Patch 06 exists and the extraction regenerates byte for byte.
- `Equivalence/Verdict.lean` has `check_same`, `verify_same`; `Equivalence/Instance.lean` the instantiation.
- `#print axioms` of the instantiated theorem shows Lean's three, the pairing (and the MSM if it stayed an
  axiom), and no axiom of `Extracted` besides.
- `gen_certified_extracted` is in the main package or in the extraction package (decide where: the main
  package cannot import the extraction package today).
- `EXTRACTION-PLAN.md` §5, `extraction/README.md` and `docs/design/24-status.tex` say what is proved and under which
  hypotheses.

## 3. Architecture of the composition, and the fix for the stop rule

### 3.1 The kit (S0)

Gates' loops cost 127 lines for 5 Rust lines, because each loop redoes an induction, `next_lt`/`next_ge`,
`push_ok` and a bound. The kit removes the repeated part. Its design, its statements and a worked example are
in §2.0; its text, checked by Lean, is Appendix A. In short:

- one fact per iterator (`yields_range`, `yields_sliceIter`, `yields_intoIter`, `yields_enumerate`): what the
  iterator yields, as a list;
- one loop rule per kind of relation (`SameRun.loop_yields`, `SameV.loop_yields`), by induction on that list;
  two corollaries for the commonest loop, "do something for each item and push the result"
  (`SameRun.pushLoop`, `SameV.pushLoop`); `loop_spec` for a `while`;
- one rule for Rust's `?` (`StepRun.bind_try`, `SameRun.bind_try`), one for a pure call inside a reader
  (`SameRun.lift_bind`);
- rewrites of the Reference's loops into folds over lists (`readN_go_eq_foldlM`,
  `mapExceptArray_go_eq_foldlM`, `forIn_yield_run`, `foldlM_push_eq_mapM`).

The first version planned two stages (normalise every loop to a structural fold, then relate the fold). The
one-stage form is shorter to use; the two-stage form is kept for the cases where an equation is wanted
(`IterBody`, `loop_yields_eq`). §2.0.2 maps the first version's names (`loop_range_eq`, `RangeBody`,
`SameV.foldRangeM`, `SameM.mapM_push`, `SameM.bind_try`, `SameM.lift`, `SameM.squeeze`, `SameM.common`) to
what was written.

Supporting files, as the first version planned them:

- `RefShapes.lean`: the Reference-side rewrites, written once (`foldlM … acc.push` is `mapM`; `acc ++` is
  `flatMap`; the `forIn` forms).
- `Relations.lean`: one `RelKey` (containing `RelCs`, `RelQueries`, `RelGate`, `RelTrashArg`, a new
  `RelLookup`, `RelDomain`, commitments) and one `Small` predicate, which replaces the per-theorem size bounds
  and excludes every wrap site. Appendix B has a first text of both, checked by Lean; §3.4 lists what `Small`
  must contain by the end.

### 3.2 The stop rule

Stage 6 of `EXTRACTION-PLAN.md` §3 says: stop and ask when a proof passes 10 Lean lines per line of Rust.
The measures so far (`EXTRACTION-PLAN.md` §5): `Expressions` 8.8, `Queries` 9.3, `Gates` 8.9 (or 16, counted
on the 15 lines of the two loops alone), `Permutation` 3.8, `Evaluate` and `Trash` 4.5.

**Proposed stop rule** (first version; not yet a decision): at most 6 Lean lines per Rust line cumulatively,
and at most 10 per slice file, with the kit and the `rfl` copies of Reference closures counted apart. To be
logged in PLAN §3 if adopted; the next free number is 153 (§6.5).

The budget of each slice under the rule, and the ratio its estimate assumes:

| Slice | Rust lines | Stop above (10 a line) | Estimate | Ratio of the estimate |
|---|---|---|---|---|
| S2 | 55 | 550 | 400–500 | 7.3–9.1 |
| S3 | 171 | 1,700 | 700–900 | 4.1–5.3 |
| S4 | 305 | 3,000 | 900–1,200 | 3.0–3.9 |
| S5 | 169 | 1,700 | 1,000–1,400 | 5.9–8.3 |
| S6 | 163 | 1,600 | 600–800 | 3.7–4.9 |
| S7 | 90 | 900 | 500–700 | 5.6–7.8 |
| S8 | 87 | 900 | 500–700 | 5.7–8.0 |
| S9 | 424 | 4,200 | 1,700–2,300 | 4.0–5.4 |
| S10 | 457 | 4,600 | 1,800–2,500 | 3.9–5.5 |
| S11 | 545 | 5,400 | 2,500–3,500 | 4.6–6.4 |

S1 and S12 have few Rust lines of their own (models, dictionaries, the composition); the rule does not apply
to them as a ratio. For them: stop and ask at twice the estimate.

The cumulative ratio is measured with the script of §6.4 after every slice and written in
`EXTRACTION-PLAN.md` §5.

### 3.3 The composition

Which slice needs which. A slice can start when every slice it needs is done; slices of one layer can be
worked in any order, or side by side.

```text
layer 0   S0   kit
layer 1   S1   dictionaries, models         needs S0
layer 2   S2   transcript                   needs S0, S1
          S3   arithmetic, domain           needs S0, S1
          S4   key functions                needs S0, S1
layer 3   S5   logup                        needs S1, S2, S4
          S6   query builders               needs S3, S4
          S11  multi-open                   needs S0, S1, S2, S3     (can run beside S4 to S10)
layer 4   S7   linearization                needs S1, S4, S6
          S8   identities, composed         needs S3, S4, S5
          S9   parse_trace                  needs S1, S2, S4, S5
layer 5   S10  algebraic half, prepare      needs S2 to S9
layer 6   S12  verdict, entry, final        needs S10, S11 (so all)

the longest chain:   S0 ─► S1 ─► S2 ─► S5 ─► S9 ─► S10 ─► S12        (S4 before S5)
beside it:           S0 ─► S1 ─► S3 ─► S11 ───────────────► S12
```

The flow of the theorems, as the first version wrote it:

```text
S2 ─► ReadAs / SqueezeAs / CommonAs
S3, S4 ─► S5, S6, S7 ─► S8
S9 (parse_trace_same + the shape of the trace) ─┐
S8 + S6 + S7 + MultiPrepareAs ─► S10 (verify_algebraic_constraints_same) ─► prepare_same
S11 discharges MultiPrepareAs for the KZG dictionary
S12: check ; verify_same
```

Which hypothesis each slice introduces, uses and discharges. "At the models" means: proved for the model
dictionaries of S1 with `RF := Eq`, `RC := Eq`; what is then trusted is that the Rust crate behaves as the
model (§4).

| Hypothesis | Defined | Introduced by | Used by | Discharged by |
|---|---|---|---|---|
| `ReadAs` | `Equivalence/Permutation.lean:49` | decision 146 | S5, S9, S10, S11 | S2, from `HashableAs` and `HashAs` |
| `QueryIndexAs` | `Equivalence/Expressions.lean:89` | decision 147 | `expressions_same` | done (decision 149) |
| `EvalShape` | `Equivalence/Evaluate.lean:79` | decision 150 | `evaluate_field_same` | S5, for logup |
| `FieldAs` | `Equivalence/Expressions.lean:52` | decision 147 | every slice | S1, at the models |
| `FieldMore` (new; to merge into `FieldAs`) | Appendix B | S1 | S3–S12 | S1, at the models |
| `GroupAs` (new) | §2.1 | S1 | S11, S12 | S1, at the models |
| commitment `clone` and `default` (new) | §2.6.2, §2.9.2 | S6, S9 | S6, S7, S9, S10 | S1, at the models |
| `MsmAs` (new) | §2.1 | S1 | S11, S12 | by `rfl` if `msm_specific` becomes a definition; else stays |
| `HashAs`, `HashableAs`, `SampleAs` (new) | §2.2, Appendix B | S2 | S2 | S12, at the models |
| `SqueezeAs`, `CommonAs` (new) | §2.2, Appendix B | S2 | S9, S10, S11 | S2, from the three above |
| `MultiPrepareAs` (new) | §2.10.2 | S10 | S10 | S11, at the KZG dictionary |
| `PairingAs` (new) | §2.12.3 | S12 | S12 | never (§4) |
| `RelKey`, `RelParams`, `RelBytes` (new) | Appendix B, §2.12 | S0 | every slice | S12: built from the Reference's key |
| `Small`, `SmallInstances` (new) | Appendix B, §2.10.2 | S0, S10 | S4–S11 | §3.4 |
| every lookup chunks (`hchunk`) | §2.8.2 | S8 | S8 | S9's shape lemma, or `Supported.lookups` |
| the shape of the trace | §2.9.2 | S9 | S8, S10 | S9, on the Reference's side |
| four facts of the key (`hwf`) | §2.10.2 | S10 | S10 | §3.4 |
| the labels that `collapse` meets | §2.11.2 | S11 | S11, S12 | a decision: hypothesis, patch, or one direction |
| `feat = Features.solidity`, `dummyQueries = false` | §2.9.2, §2.11.3 | S9, S11 | S9–S12 | stay |

### 3.4 `Small`: every bound in one place

The first version asked for a "wrap audit" at milestone M1 (gate G3). This is its first text: every site
found where the extracted code fails and the Reference does not, with the bound that excludes it. The sites
inside the proved slices have their own premises already (`hsize`, `hsz`); `Small` must imply those too.

| Site | `Funs.lean` | Reference (`Exec/Verifier.lean`) | Bound | A fact about |
|---|---|---|---|---|
| fixed columns minus simple selectors | 10630 | a `Fault.error` (742–743) | selectors `≤` fixed columns | the key |
| `n - 1` | 10573 | `Nat` subtraction | `1 ≤ n` | the key |
| `i3 + min_rotation_abs` | 10594 | `wrapI32` (921) | longest column + abs(min rot) `≤ i32::MAX` | key, call data |
| `max_rotation - rotation` (`i32`) | 9207 | `Int` | max rot + abs(min rot) `≤ i32::MAX` | the key |
| `-(bf + 1)` as `i32` | 4933, 5548 | `negI32 (asI32 …)` | `bf + 1 < 2^31` | the key |
| `start + i` in `l_i_range_between` | 3672 | `Int` | window `≤ 2^31` (follows from the line above) | the key |
| `committed[p].len + instances[p].len` | 7841 | `Nat` | the sum `≤ Usize.max` | the call data |
| degree sums and products (S4) | §2.4 | `Nat` | degrees and counts `≤ 2^29` | the key |
| capacities `len + 2`, `sel + limbs + 1` | 3532, 2405–2410 | none | lengths `≤ 2^29` | key and proof shape |
| every `Vec::push`, `Vec::insert` | many | no bound | each output `≤ Usize.max` | key, proof shape |
| `quotient_poly_degree` cast `u64 → usize` | 8155 | `Nat` | the degree `≤ Usize.max` | the key |
| terms of the MSMs (S11) | 11342 ff. | none | total terms `≤ 2^29` | key and proof shape |

Notes:

- **`Usize.max`.** Aeneas's `Usize` has a width that is a parameter; the bounds above are written with
  `2 ^ 29` in the sketches so that sums and small products stay below `2 ^ 32`. Whether `2 ^ 29` or a bound in
  terms of `Usize.max` is the better form is open; decide it when writing `Relations.lean`.
- **Where the bounds come from.** The generator's class `Supported` (`Midfall/Spec/Supported.lean:297`) has
  `instanceQueriesCur` (309: every instance rotation is 0), `lookups` (340: every lookup chunks), `blinding`
  (342), and `size` (380: `keySize I.vk ≤ 2^15`, with `keySize` at 240). The Reference has
  `VerifyingKey.WellFormed` (`Exec/VerifyingKey.lean:154`) with `fixedSelectorBound` (195),
  `fixedQueriesBound` (201), `instanceRotZero` (212), `domainConsistent` (157). No theorem derives
  `WellFormed` from `Supported` today (by `grep`). On paper `size`, with `degree` (337) and `lookups`, gives
  the bounds of S4; **rotations of advice and fixed queries are not bounded by anything in `Supported`**, but
  no site above needs them (only the instance rotations and `bf`).
- **The call data.** Two bounds are on the instances, not on the key. They follow from the length of the
  calldata if that is bounded; the first version's `Small vk'` cannot state them. Take them as hypotheses of
  the final theorem (`SmallInstances`), or derive them from `inst.size = I.ni` and `size`.
- The cost of showing `Supported → Small` was put at 1 session by the first version. With the list above it
  is more likely 1–2.

### 3.5 The entry point, the final theorem, the join

- **Entry point.** Add patch `06-K9-verify-bytes` so the four calls of `test.rs:362–374` are extracted as
  `verify_bytes` (§2.12.2). The alternative, a six-line Lean composition, would be trusted statement text.
- **Final theorem, generic form.** For all dictionaries satisfying `FieldAs` and `FieldMore` (on the three
  paths), `GroupAs`, `PairingAs`, `MsmAs`, `HashAs`, `HashableAs`, `SampleAs`, and for `RelKey vk vk'`,
  `Small vk'`, `RelParams`, `RelInst`, `RelBytes`, and the choice of §2.11.2:
  `verify_bytes … = .ok (.Ok ())` ↔ `Reference.verify E H Features.solidity params vk' inst π = .ok ()`, with
  `E.dummyQueries = false`. (The first version wrote `verifyNativeWith`, which fixes Keccak; §2.12.1.) The
  stronger three-way `SameRun` form is a corollary.
- **Final theorem, instantiated form.** At the model dictionaries of S1, with no dictionary hypothesis but
  `PairingAs` (and `MsmAs`, unless `msm_specific` has become a definition). This is `verify_same` of
  `docs/AENEAS-PLAN.md` §4.3.
- **Join to the generator.** `gen_certified_extracted` joins to `gen_certified`
  (`Midfall/Proofs/Main.lean:105`) inside the extraction package. The first version said "no trusted file
  changes"; S1's models are hand-written text in `Extracted/FunsExternal.lean` that the theorem depends on
  (§2.12.5).

## 4. What remains assumed at the end

For each assumption: its form at the end, then the option to discharge it and the cost (an estimate).

- **Field.** `FieldAs` and `FieldMore` proved for the model dictionary; trust that `midnight-curves`' `Fq`
  implements it.
  - To discharge: extraction is impossible (blst FFI). A differential test of each operation against `Fr p`:
    1 session.
- **Curve and MSM.** `GroupAs`, `MsmAs` (`msm_specific` is the sum).
  - To discharge: the same; not extractable. A Rust property test.
- **Pairing.** `PairingAs`: `KzgEngine::pairing_check` is the Reference's `AdmissiblePairing` check.
  - Stays; already an assumption of the main project.
- **Hash and codecs.** `HashAs` (Keccak as `H`), `HashableAs` (point and scalar formats), `SampleAs`.
  - To discharge: extract `transcript/implementors.rs` (342 lines) with `sha3` and curve calls opaque: 1–2
    sessions plus a patch; it narrows the assumption to "`from_bytes` is the codec". Extracting `sha3` itself:
    10+ sessions, not recommended.
- **External axioms (27).** The 12 that the path calls become models in S1 (trusted; ten are one line, two
  are not: §2.1). The seven `Debug::fmt` stay: named, never called; the gate allows five of them today, for
  four theorems. The other 8 are unused and should not appear in `#print axioms`.
  - To check: add the final theorem to `Checks.lean` with an explicit allow-list (§6.6).
- **`TypesExternal.lean`.** Nine hand models. `Cursor`, `io::Error`, `CtOption` and `Choice` are not inspected
  by translated code; S1's models of the axioms and `RelT` read their fields, so they become load-bearing.
  - Review; small.
- **Hand-written dictionary records.** The records for `CircuitTranscript`, the scheme, the guard,
  `Hashable`, `Sampleable`, `KzgEngine` and `ff.Field` are not generated (§2.1).
  - Review against the Rust `impl`s; small. Or a patch that makes Charon emit them (not tried).
- **Patch faithfulness.** The 784-call test. Changed proofs and the `rust.accumulator` verdict are not yet
  covered (`extraction/README.md`). The test builds with `--release`, so it does not exercise the debug
  assertions that the extraction keeps.
  - To discharge: add mutated proofs: 1 session. Run once without `--release`. A proof is not feasible.
- **Aeneas and Charon.** Trusted; the translation describes the debug build.
  - To discharge: the stage-5 run of extracted against Reference (not written yet), if the code can be made
    computable: 1–2 sessions.
- **Key and bounds.** `RelKey`, `Small`, the S4 fallback if used; `SmallInstances` on the call data.
  - To discharge: show that the generator's `size` conjunct (≤ 2^15, `docs/COVERAGE.md`) implies `Small`:
    1–2 sessions (§3.4; the first version said 1). A rotation `i32` bound may be a new hypothesis
    (`AENEAS-PLAN.md` §3.1 lists it as open); with `Supported.instanceQueriesCur` no site found needs one.
- **The labels at `collapse`.** Depends on the decision of §2.11.2: a hypothesis on the key, or nothing (the
  assert dropped from the copy), or a one-way theorem.
- **Slot equality is pointer equality (patch 02).** A person's argument plus the test.
  - Stays.
- **Features.** Fixed: `Features.solidity`, `dummyQueries = false`.
  - Another build needs another extraction.
- **Not covered.** The accumulator check (`Exec/Accumulator.lean`; no extracted counterpart), and the
  conversion of the calldata (`Reference.repack`).
  - A separate track.

## 5. Milestones, ETA, risks, go/no-go

The milestones and the session counts are the first version's. The fourth column is the check at the end.

| Milestone | Slices | Sessions (cumulative) | Check at the end |
|---|---|---|---|
| M0 Kit | S0 | 2 (2) | **G1** |
| M1 Leaves | S1, S2 | 3 (5) | **G2**, **G3**; patch 06 extracted |
| M2 Pure layers | S3, S4, S5, S6, S7 | 11 (16) | cumulative ratio at most 6 |
| M3 Identities and parse | S8, S9 | 5 (21) | the two theorems, with the shape of the trace |
| M4 `prepare` up to the scheme | S10 | 4 (25) | `prepare_same`, conditional on `MultiPrepareAs` |
| M5 Multi-open | S11 | 7 (32) | **G4**, taken early |
| M6 Verdict | S12 | 3 (35) | `#print axioms`: Lean's three plus the allow-list |

- **M2** is five slices that the first version called independent, for parallel sessions. They are not
  fully so: S5 needs S2 and S4; S6 needs S3 and S4; S7 needs S6's `RelQuery`. S3 and S4 can start together
  (§3.3).
- **M3** ends with `partially_evaluate_identities_same` and `parse_trace_same`.
- **M4** is an honest stopping point: everything up to the scheme, with `MultiPrepareAs` as a hypothesis.
- **M6** is S12, patch 06 (moved to M1 in this version, below), `verify_same`, `gen_certified_extracted`, the
  docs and `Checks.lean`.

The checks:

- **G1** (after M0): `read_product_commitments_loop_same` and `gates_loop_same` re-proved in half the lines
  or fewer. If not, take the S4 fallback and plan for `MultiPrepareAs` as a final hypothesis.
  - **Measured for this guide, in the scratch kit:** `read_product_commitments_loop_same` 31 proof lines to
    17; `trash_loop_same` 24 to 13 (§2.0.4). That is 45% fewer, a little short of half. `gates_loop_same`
    was not re-proved. The statements do not shrink. Read G1 as: at 60% or less on three loops, go on; else
    take the fallback. This reading is a proposal (log it with decision 166).
- **G2** (after M1): `ReadAs` proved for `CircuitTranscript`; every `…As` proved for the model dictionaries.
- **G3** (after M1): the wrap audit written: every site (`readFixedEvals`, `wrapI32`, `asI32`, `negI32`,
  `i32Abs`, `cs_degree − 2`) excluded by `Small`. §3.4 is its first text.
- **Added to M1 in this version:** patch `06-K9-verify-bytes` written and extracted (§2.12.2). It is cheap,
  and it is the only test that Charon and Aeneas accept the composition. Waiting for M6 would risk finding a
  refusal at the end.
- **Added before M5:** the decision of §2.11.2 on `collapse`'s assert, and one run of the call test without
  `--release`.
- **G4** (taken early, during M2): a one-session spike proving `group_by_commitments` against `pass1`. Over
  10 lines per line: stop at M4, or re-shape patch 04 towards the Reference's three passes.

The first version's range is 30–45 sessions: about 35 if the kit holds the ratio near 5, 45 at the current
9. The revised range of §0 is 35–50.

**Calendar, from 2026-12-23** (working days, skipping 25 December and 1 January; the first version's, for
its 30–45 sessions):

| Pace | Working days | Done around |
|---|---|---|
| 3 sessions a day, serial | 10–15 | mid-January 2027 |
| 2 a day, serial | 15–23 | late January 2027 |
| 1 a day | 30–45 | February to early March 2027 |
| 3 a day, M2 in parallel sessions | 12–15 rounds, about 5–7 days | early January 2027 |

The M4 stopping point comes about 10 sessions earlier. G1, after M0, is the first real test of these numbers.

**Top risks, in order** (the first version's six, then three found since):

1. The multi-open's size and its grouping invariants (S11).
2. Debug against release arithmetic, which makes `Small` a real precondition of the theorem.
3. Eager against lazy order, and zip truncation. (Corrected: the zips need nothing; only the eager chunking
   needs a hypothesis, and the generator's class has it: `Supported.lookups`.)
4. Elaboration cost on the two long definitions (`verify_algebraic_constraints`, about 330 lines, 1,400 with
   its loops; `multi_prepare`, 264 lines, 1,030 with its loops).
5. The dictionary paths to the field (three, not two).
6. A regeneration with a newer Aeneas renames definitions and breaks proofs; keep the pin.
7. `collapse`'s `debug_assert!` (§2.11.2): it decides whether the final statement is an equivalence.
8. The hand-written dictionary records of the instantiation (§2.12.4): about 7 records, each a place where
   the model can differ from the Rust `impl` with nothing to check it.
9. Generated matchers (§2.0.3): a kit lemma that names a `match` does not apply. Every new kit lemma must be
   tried on one real loop before it is relied on.

**Why slower than the compiler's proofs.** The compiler's ~4,950 theorems relate Lean programs written together
for proof. Here one side is Aeneas's fixed translation of Rust (`Result` everywhere, checked `usize`, one
recursive function per loop, trait dictionaries), written independently of the Reference; each loop needs a
bridge and each divergence a hypothesis. The kit (S0) is meant to supply the shared groundwork the compiler
track already had.

## 6. Session protocol

A session is one block of 1.5–2 hours on one slice, or one part of a slice. It ends with the tree building,
the numbers written down and the decisions logged.

### 6.1 Before the first line

1. **Rules that do not change.** The Rust crates are never edited: Rust changes only through
   `extraction/patches/*.patch` (decision 134), and the pin stays at `33281c58`. The generator of the main
   project is not touched by this track. Every definition and theorem gets a docstring: what it says in plain
   words, and for a theorem how the proof goes (SPEC §13.4). No `sorry` is committed.
2. **Read**, in this order: this section; the slice's part of §2; §2.0 and Appendix A if the kit is new to
   you; `EXTRACTION-PLAN.md` §5 (what is proved, with which hypotheses); decisions 146–151 of `docs/PLAN.md`
   §3; the proof that the slice names as its model, whole.
3. **Check the state.**
   ```text
   git status --short          # nothing unexpected
   git log --oneline -5
   ```
4. **Check the line numbers of this guide** before trusting them: they are those of commit 422c0892. If
   `Funs.lean` was regenerated since (a new patch, such as patch 06), every `Funs.lean` line number here has
   moved. Find a definition by name:
   ```text
   grep -n "^def plonk.verifier.parse_trace" extraction/lean/Extracted/Funs.lean
   grep -n "multi_prepare$" extraction/lean/Extracted/Funs.lean     # the <KZG> names: `def` is alone on its line
   ```

### 6.2 Commands

```text
cd formal
export PATH="$PWD/.toolchain/lean-4.36.0-darwin_aarch64/bin:$PATH"
cd extraction/lean
lake build                                   # the whole package; a few seconds when nothing changed
lake env lean Equivalence/Logup.lean         # one file, while working (20 s and more)
lake env lean Checks.lean                    # the axioms of the listed theorems
cd ../.. && python3 tools/gates.py           # the check of `formal/`, the extraction included
python3 tools/gates.py --key K --verifier V  # the full check: adds the parts on Nightfall's key and verifier
python3 tools/gates.py --regenerate          # only after a change of a patch: about four minutes
```

- **Never run `lake update`** in `extraction/lean`: its `packagesDir` is the main package's
  (`extraction/lean/lakefile.toml`), and an update would move those checkouts.
- Run one `lake build` at a time.
- The main package must be built first (`formal/.lake/build`); the extraction package uses its built files.
- A file that unfolds a long definition of `Funs.lean` can take minutes. Use a long timeout.
- A new file under `Equivalence/` must be imported in `extraction/lean/Equivalence.lean`, after the files it
  needs.
- Try a statement before proving anything: write it with `:= by sorry`, elaborate the file, read the
  errors. Most of the first hour of a slice goes into the statement (the implicit types of a dictionary, the
  order of the arguments, `Vec` against `Slice`).

### 6.3 The order of work inside a slice

1. Write the relations and the statement of the slice's last theorem, with `sorry`. Elaborate.
2. List the loops (`grep -n "rust_loop" …` in the slice's range). For each: its iterator, its state, what
   the Reference has in its place. The dossiers have these tables (§9), if they still exist.
3. Prove the innermost loops first, each as a lemma of its own. Use the kit; if a kit rule does not apply,
   find out why before working around it (§2.0.6), and say so in the session's notes.
4. Prove the function from its loops. Do not `unfold` a caller and its loops in one step: state the loop
   lemma for the call as it appears in the caller (the same arguments in the same order), then rewrite.
5. Remove every `sorry`; `lake build`; add the theorems to `Checks.lean` (§6.6); measure (§6.4); write the
   results (§6.7).

### 6.4 Measuring the line ratio

Lean lines, without comments and blank lines (this is the script that gave 2,327 in §0):

```python
import pathlib, re, sys
total = 0
for f in sorted(pathlib.Path(sys.argv[1]).rglob("*.lean")):
    s = re.sub(r"/-.*?-/", "", f.read_text(), flags=re.S)          # block comments and docstrings
    n = sum(1 for l in s.splitlines() if l.strip() and not l.strip().startswith("--"))
    total += n
    print(f"{n:6d}  {f}")
print(f"{total:6d}  total")
```

Run it as `python3 ratio.py extraction/lean/Equivalence` from `formal/` (the script is not in the tree; paste
it into a scratch file).

Rust lines of a function, from the `Source:` comment above its `def` (last line minus first line plus one;
loops and loop bodies lie inside the function's span, so name only functions):

```python
import re, sys
src = open(sys.argv[1]).read()
total = 0
for name in sys.argv[2:]:
    m = re.search(r"lines (\d+):\d+-(\d+):\d+[^\n]*\n(?:[^\n]*\n){0,3}?def\s+" + re.escape(name) + r"\s", src)
    n = int(m.group(2)) - int(m.group(1)) + 1 if m else 0
    total += n
    print(f"{n:5d}  {name}" + ("" if m else "   (not found)"))
print(f"{total:5d}  total")
```

For example `python3 rustlines.py extraction/lean/Extracted/Funs.lean plonk.verifier.parse_trace` prints 83.

Report three numbers after a slice: the slice's file (Lean lines over Rust lines), the cumulative ratio over
all slice files, and the kit apart (`Same`, `Rules`, `Loops`, `Bind`, `RefShapes`, `Relations`). The copies
of Reference closures proved by `rfl` are counted apart too (as the 62 lines of `Gates.lean` are in
`EXTRACTION-PLAN.md` §5).

### 6.5 When to stop and ask

Stop, write down where you are, and ask the user, when one of these holds:

- A slice file passes its budget (§3.2: ten Lean lines per Rust line), or the cumulative ratio passes 6 once
  that rule is adopted.
- A statement of this guide turns out false, or needs a hypothesis that is not listed in §3.3. (Add it to
  §3.3 and to the slice's part; say how it was found.)
- A hypothesis would have to speak of behaviour where the guide has data (a new `…As`).
- A patch would have to change (any change of the extracted program), or a trusted file of the main package.
- The decision of §2.11.2 has not been taken and the work reaches `collapse`.
- A difference between the extraction and the Reference that is a bug of one of them, not a modelling choice.
  It goes in the bug register (`docs/contract-improvements.md`) with how it was found.

Decisions that do not need the user are logged for veto. In `docs/PLAN.md` §3, add an entry with the next
free number (153 on 2026-12-23; check the end of the section first), in the form of the entries there:

```text
153. **The kit for the extraction's loops** (my decision, for veto). One paragraph: what was decided, the
    alternatives, why. Then a list if there are several choices:
    - **First choice.** …
    - **Second choice.** …
```

One decision per slice is the habit so far (146–151): it names the theorems, the hypotheses and the choices
that a reader could dispute.

### 6.6 The gate: `Checks.lean` and `tools/gates.py`

`tools/gates.py` builds the package, runs `lake env lean Checks.lean`, and reads every report
`'thm' depends on axioms: [...]`. A theorem may name Lean's three axioms; a theorem listed in `MAY_NAME` may
also name those of `UNTRANSLATED`. The gate fails on any other name and when there is no report at all.

Tree: `tools/gates.py:586-590`
```python
UNTRANSLATED = {"Str.Insts.CoreFmtDebug.fmt",
                "plonk.circuit.Advice.Insts.CoreFmtDebug.fmt", "plonk.circuit.Any.Insts.CoreFmtDebug.fmt",
                "plonk.circuit.Fixed.Insts.CoreFmtDebug.fmt", "plonk.circuit.Instance.Insts.CoreFmtDebug.fmt"}
MAY_NAME = {f"Midfall.Extraction.{t}": STANDARD | UNTRANSLATED for t in
            ("expressions_same", "get_any_query_index_same", "queryIndexAs", "expressions_same_of_queries")}
```

For every theorem that a slice adds and that is a result (not a helper lemma):

1. Add `#print axioms <name>` to `extraction/lean/Checks.lean`, and update the sentence of its header if the
   allowed axioms change.
2. Run `lake env lean Checks.lean` and read the report.
3. If the theorem names only Lean's three: nothing else to do.
4. If it names a `Debug::fmt`: it reaches the query lookup. Add its name to the tuple of `MAY_NAME`. If it is
   one of the two `Debug::fmt` not yet in `UNTRANSLATED` (`poly.query.VerifierQuery…`,
   `poly.query.CommitmentReference…`; S6, S10, S11 may name them), add that too, and say so in the decision.
5. If it names any other axiom of `Extracted`: the theorem depends on an untranslated function that it
   *calls*. That is a missing model (S1). Do not add it to the allow-list; write the model, or state the
   function's behaviour as a hypothesis.
6. For the final theorem, the allow-list is its own entry: Lean's three and, by name, what §4 leaves.

After a change of a patch: `python3 tools/gates.py --regenerate` must find `Extracted/Types.lean`,
`Extracted/Funs.lean` and the two templates byte for byte (`tools/gates.py:622-626`).
`Extracted/FunsExternal.lean` is the template plus the hand-written models and is not compared; when a patch
adds an external function, copy its declaration from `templates/FunsExternal_Template.lean` by hand.

The header of `Checks.lean` cites decisions 147 and 149 for the five `Debug::fmt` (it said "147 and 133"
until commit 095da227; §8, item 43).

### 6.7 When a slice is done

1. `lake build` and `python3 tools/gates.py` pass.
2. `docs/EXTRACTION-PLAN.md` §5: add the theorems to the table (theorem, file, axioms, hypotheses), one
   paragraph "The n-th slice, … (date)" in the style of those there, and the slice's numbers in the paragraph
   "Size, against the stop rule".
3. `extraction/README.md`: add a numbered item to "The order of the work" (the list ends at item 7, the
   gates), and a row or a sentence in "What is here" for a new file kind. If S1 added models, list them where
   the README speaks of `FunsExternal.lean`.
4. `docs/PLAN.md` §3: the slice's decision (§6.5).
5. This file: in the slice's part, replace "Sketch" by the names in the tree; update §3.3 (hypotheses
   discharged), §3.4 (bounds actually needed), §5 (sessions spent against the estimate), and §8 if a
   statement of the guide was wrong.
6. `docs/design/24-status.tex` (the status chapter) when a milestone of §5 is reached.
7. Commit on a branch; do not push before the user says so (stage 8 of `EXTRACTION-PLAN.md` §3).

## 7. Glossary

Lines are those of commit 422c0892. "In the tree" files are under `extraction/lean/Equivalence/`. A name marked
**new** exists only in this guide or its scratch files. Every new name that §9 lists as checked has its text
in Appendix A (the kit) or Appendix B (the relations and hypotheses), whatever section is named here.

### 7.1 The three relations of results (in the tree)

- `SameRun` (`Same.lean:43`): One run of a reader: Rust's `Result (Result α ε × τ)` against the Reference's
  `Except Fault (β × Transcript)`. Three cases: a value and a transcript against related ones; an `Err`
  against a `Fault.error`, related; `.fail` against a `Fault.panic`. Nothing is said of the transcript after
  an error.
- `SameM` (`Same.lean:52`): `SameRun` from every pair of related transcripts. The relation of a function that reads.
- `SameV` (`Same.lean:60`): A pure function: `.ok` against `.ok` with related values; any `Fault` against `.fail`. It
  does not tell a `Fault.error` from a panic.

New, proposed by this guide:

- `SameE` (new) (§2.11.3): A pure function that returns a Rust `Result`: a value, any `Err` against any `Fault.error`,
  a panic against a panic.
- `SameS` (new) (§2.2, Appendix B): A step that changes the transcript and cannot fail in Rust's type (a squeeze).
- `StepRun` (new) (Appendix A): One step of a loop over a reader's state, against one step of a `foldlM`.
- `Yields` (new) (Appendix A): `Yields next it l`: calling `next` from `it` gives the items of `l` in order, then
  `none`.
- `bindRun` (new) (Appendix A): a run of the Reference's `>>=` with its `match` under a name, so that a rule
  can speak of it (§2.0.3).
- `IterBody`, `foldListM`, `loop_yields_eq` (new) (Appendix A): the two-stage form: a loop equals a
  structural fold over what its iterator yields.

### 7.2 Relations of data

- `RF`, `RC` (parameters of every theorem): a field element of Rust to one of `Fr p`; a commitment to a point of `G₁`.
  At the models both are `Eq`.
- `RelT` (a parameter of every theorem that reads): Rust's transcript to the Reference's `Transcript`.
- `RelCT` (new) (§2.2.2): `RelT` for the extracted `CircuitTranscript`: the hash state, the bytes, the
  position, `pos ≤ size`, and the hash function.
- `RelIo`, `RelIoErr` (a parameter; `Permutation.lean:34`): an `io::Error` to an `IoErrorKind`; `RelIoErr` is the
  error relation of a raw read.
- `RelErr` (`Permutation.lean:41`): `plonk::Error` to the Reference's `Error`: today only `Transcript`. To extend with
  `InvalidInstances` (S9) and `Opening` (S10): `RelErr'` in §2.9.2.
- `RelSet` (`Permutation.lean:57`): one evaluated permutation set.
- `RelAny`, `RelCol` (`Expressions.lean:76, 83`): a column kind; a column.
- `RelRot`, `RelAdviceQuery`, `RelFixedQuery`, `RelInstanceQuery`, `RelQueries` (`Queries.lean:47–72`): a rotation; a
  query of each kind; the three query lists of the constraint system.
- `RelIdx` (`Evaluate.lean:43`): `Option Usize` to `Option Nat`.
- `RelExpr` (`Evaluate.lean:50`): an `Expression` of Rust to one of the Reference, constructor by constructor.
- `RelTrashArg` (`Trash.lean:47`): a trash argument.
- `RelSel`, `RelTerm`, `RelGate` (`Gates.lean:197, 202, 209`): a selector; a term `(Option usize, F)` of the batched
  identity; a gate.
- `RelBytes` (new) (Appendix B): `List U8` to `Bytes`.
- `RelLookup`, `RelFlag`, `RelPhase`, `RelCs`, `RelKey` (new) (Appendix B): a lookup argument; a selector flag; a
  phase; the constraint system; the verifying key.
- `RelDomain` (new) (§2.3): the evaluation domain (a part of `RelKey`).
- `RelChunked` (new) (§2.4): a chunked lookup argument.
- `RelSlot`, `RelLabel`, `RelRef`, `RelQuery` (new) (§2.6.2): a commit slot; a label; a commitment reference; a
  verifier query.
- `RelLogupEvals`, `RelLogupCommitted` (new) (§2.5.2, §2.9): the evaluations and the commitments of one lookup.
- `RelTrace` (new) (§2.9.2): the trace that `parse_trace` returns.
- `RelMsm`, `RelDual` (new) (§2.11.3): an MSM; the guard.
- `RelParams`, `RelInst` (new, not written) (§2.12.3): the verifier's parameters (prepared points of `G2` to points);
  the instances.

### 7.3 Hypotheses on dictionaries (`…As`)

- `FieldAs pf RF delta` (`Expressions.lean:52–73`): the field dictionary computes in `Fr p`: `zero`, `one`, `delta`,
  `add`, `neg`, `sub`, `sub_val`, `mul`, `mul_val`, `mul_assign`, `square`, `pow`.
- `FieldMore pf RF numBits` (new) (Appendix B): the 14 operations that `FieldAs` lacks: by-value `add`, the in-place
  additions and subtraction, `clone`, `eq`, `ne`, `default`, `invert` (two cases), `from(u64)`, `from_u128`,
  `NUM_BITS`, `to_repr`. To be merged into `FieldAs`.
- `QueryIndexAs` (`Expressions.lean:89`): the query lookup is the Reference's. Discharged by `queryIndexAs`
  (`Queries.lean:503`).
- `ReadAs RelT RelIo R read h` (`Permutation.lean:49`): one transcript read is `tmRead h`, a `SameM` with `RelIoErr`.
- `EvalShape` (`Evaluate.lean:79`): a record of Reference callbacks has the verifier's shape. Proved for the gates'
  (`:99`) and the trash argument's (`:128`).
- `LookupBody` (`Queries.lean:257`): the two behaviours of a search loop's body. The pattern the kit's `M`/`hC`/`hB`
  generalises.
- `HashAs`, `HashableAs`, `SampleAs` (new) (§2.2, Appendix B): the hash dictionary absorbs and squeezes as `H`; a
  type's `to_input` and `read` are the Reference's `Hashable`; `sample` is the Reference's.
- `SqueezeAs`, `CommonAs` (new) (§2.2, Appendix B): `squeeze_challenge` is `tmSqueezeChallenge`; `common` is
  `tmCommon` and returns `Ok`.
- `GroupAs`, `MsmAs` (new, unchecked) (§2.1): the group dictionary computes in `G₁`; `msm_specific` is the sum.
- commitment `clone`, `default` (new) (§2.6.2, §2.9.2): the scheme's `clone` returns its argument; `default` is
  related to `1`.
- `MultiPrepareAs` (new) (§2.10.2): the scheme's `multi_prepare` is `pcs.multiPrepare`, any error against any error.
- `PairingAs` (new) (§2.12.3): `pairing_check` computes the Reference's pairing test.

### 7.4 Bounds and facts of the key

- `Small`, `SmallCs` (new) (Appendix B; §3.4): the counts and degrees of the key are small enough that no checked
  operation of Rust fails where the Reference goes on.
- `SmallInstances` (new) (§2.10.2): the same for the lengths of the instance columns (call data).
- `VerifyingKey.WellFormed` (`Midfall/Reference/Exec/VerifyingKey.lean:154`): the Reference's own class of keys; S10
  uses four of its fields.
- `Supported` (`Midfall/Spec/Supported.lean:297`): the generator's class of inputs; the source of the bounds at the
  end (§3.4).
- `CountsAgree` (`Midfall/Spec/Schedule.lean:214`): the verifier's and the generator's message counts agree; part of
  `Supported`.
- `Features.solidity` (`Midfall/Reference/Exec/Features.lean:84`): the feature set of the extracted build.

### 7.5 Words

- **The Reference**: `Midfall/Reference/`, the hand-written Lean port of the Rust verifier, in `Except Fault`
  and `TranscriptM := StateT Transcript (Except Fault)`.
- **The extraction**: `extraction/lean/Extracted/`, what Charon and Aeneas give for the patched copy.
- **A model**: a hand-written definition in place of an axiom of `FunsExternal.lean` or of a type of
  `TypesExternal.lean`. Trusted text (decision 149).
- **A dictionary**: the structure Aeneas makes of a trait; an instance is a record of it, passed as an
  argument.
- **At the models**: instantiated at the model dictionaries of S1, with `RF := Eq`, `RC := Eq`.
- **A slice**: a set of extracted functions proved equal to their Reference counterparts, with one decision
  in PLAN §3.
- **The kit**: the shared lemmas of S0.
- **The pin**: commit `33281c58` of the Rust workspace, which the patches apply to.
- **A dossier**: one of six reading reports written for this guide (§9); they are scratch files and may be
  gone.

## 8. Corrections to the first version

Every statement of the first version that the reading found wrong or incomplete, with the evidence. The text
above already has the corrected form. Line numbers of `Funs.lean` are at commit 422c0892.

**§0 and §1 (numbers and lines)**

1. *"about 125 of the 138 extracted loops."* There are 149 (`grep -c "@\[rust_loop\]" Funs.lean`); 14 are
   proved; 135 remain.
2. *"Funs.lean ≈10617: `i5 - i6`."* It is line 10630. Line 10617 is an argument of a call.
3. *"`-. max_rotation` and `i3 + min_rotation_abs` are checked"*, given as two divergences. Only the second
   is one: `max_rotation` starts at 0 and only grows (`Funs.lean:10584`), so its negation never fails. Two
   sites were missing: `max_rotation - rotation` (9207) and `n - 1` (10573).
4. *"false without bounds on the key."* Also on the call data: the longest instance column (10593–10594) and
   the sum of two lengths in `check_instances` (7841).
5. *"(Verifier.lean:381–382)"* for the eager chunking. It is 373–374; 381–382 is the start of the trash fold.
6. *"They agree only when the lengths are equal."* Equal lengths are sufficient, not necessary: they agree
   whenever every lookup of the key chunks.
7. The inventory gave, for many functions, the line of the first loop body, not of the `def`. Corrected in
   each §2.x.1. Examples: `transcript.read_n` 2666 (not 2627); `l_i_range_between` 3728 (not 3604);
   `chunk_by_degree` 3103 (not 3006); `read_commitment` 2591 (not 2496); `compress_expressions` 3222 (not
   3154); logup `expressions` 3484 (not 3243); permutation `queries` 5517 (not 5339), `CommonEvaluated.queries`
   5630 (not 5568), logup `queries` 2940 (not 2871); `partially_evaluate_identities_verifier` 4892 (not 4348);
   `as_terms` 12522 (not 12486); `scale` 11084 (not 11038); `msm_inner_product` 11342 (not 11105);
   `order_by_size` 13796 (not 13725); `multi_prepare` 14804 (14041 is its first loop body).
8. Rust line counts: S3 171 (not 174); S4 305 (not 290); S11 545, or 577 with the two opaque functions (not
   570); S12 18 extracted, about 30 with the entry point (the first version's 30 counted the entry point as
   if extracted).
9. *"(5771–7911)"* for S9. `hash_into` is at 3566, outside; 5771 is a loop body, the first `def` is 5871.
10. *"`Exec/Kzg/Utils.lean:153–232`."* `constructIntermediateSets` ends at line 225.

**S1**

11. The list of on-path axioms missed `String::from(&str)` (`FunsExternal.lean:197`; called at
    `Funs.lean:2445` and 15025). `msm_specific` is called at 13587 and 13591. `Vec…as_ref` (206) is named at
    15195.
12. *"about 10 one-line models."* Twelve axioms are called on the path; two of them are not one line.
13. The additions to `FieldAs` were incomplete: also the two `add_assign`, `sub_assign`, `ne`, `clone`,
    `from_u128`. `default` is not a method of the group: it is the scheme's
    `CommitmentBounds.coredefaultDefaultInst`.
14. *"the field arrives by two dictionary paths."* Three: the third is `ffFromUniformBytes….PrimeFieldInst`
    (`from_u128`, `Funs.lean:7573`).
15. *"`MsmAs`"* as a hypothesis and a hypothesis-free instantiated theorem are consistent only if
    `msm_specific` becomes a definition.
16. Not said: no dictionary record is generated for the concrete types, so the instantiation writes them by
    hand.

**S2**

17. `RelT` as written (`t.buffer.inner = u.buffer`, …) lacks `pos ≤ size` and the hash function, and needs a
    relation of bytes, not an equality of types.
18. `SqueezeAs` cannot be a `SameM`: `squeeze_challenge` has no error in its type. `init_from_bytes`,
    `assert_empty` and `read_n` need statements of their own.
19. *"`Cursor` and `io::Error` are inspected by S2."* No translated code inspects them; the models of the
    axioms and `RelT` do.

**S3, S4**

20. *"checked `r += 1`"* in `l_i_range_between`. It cannot overflow; only `start + i as i32` needs a bound.
21. *"Patch 03 replaced `batch_invert`."* True for `l_i_range_between`; the one of `lagrange_interpolate`
    is replaced by patch 04 (`utils/arithmetic.rs`). And the lemma asked for already exists: `batchInvert_eq`
    (`Midfall/Proofs/Algebra/Field/Interpolation.lean:74`).
22. *"`next_power_of_two` with a division."* It has none; the divisions are at `Funs.lean:1445` and 1717.

**S5, S6, S7**

23. *"Risks: … `swapRemove0` and zip truncation."* Neither is a risk: one lemma for the first, and both sides
    truncate alike. Not said: S5 needs S2 (`read_n`).
24. S6 did not name the commitment's `clone` through the scheme dictionary (a new hypothesis), nor
    `unsigned_abs` reached through `x_last`, nor the room for pushes. The bound is exactly `bf + 1 < 2^31`.
25. *"`Option<usize>` ordering through the `Option` `eq` model."* The ordering is the translated `option_lt`;
    only equality uses the axiom. And no sortedness invariant is needed: both sides run the same scan. The
    real costs are the Reference's early column check, `index_mut`, and the label (`String::from`).

**S8, S9**

26. *"The same for trashcans, harmlessly."* No hypothesis is needed for trashcans, nor for the five-way zip.
    Not named: the `i32` bound on `bf + 1`, the room in the output, the by-value `add`.
27. *"Ten functions are 'for each proof, for each argument, read and push'."* Seven are.
28. *"against `scatterIndexed` and `adviceReadOrder`."* `parseTrace` never calls `adviceReadOrder`.
29. `TraceShape` was presented as new. A structure of that name exists and is proved for one proof
    (`Midfall/Proofs/Algebra/Schedule/Walk.lean:62, 76`).
30. The extension of `RelErr` to `InvalidInstances` was placed in S10. S9 needs it.
31. Not said: the feature hypothesis, the checked sum of `check_instances`, the triple that `read_phase`
    returns.

**S10**

32. *"the nine nested `match cf`."* Eight `?`; the ninth match is `match r8`, the error map after
    `multi_prepare`.
33. *"unfolding a 1,400-line definition."* The `def` is 10514–10842, about 330 lines; 1,400 is the span with
    its ten loops.
34. Not said: the commitment's `clone` (9742, 9844, 10449); `SameM.lift` needs "the pure half never returns
    `Fault.error`".

**S11, S12, §3**

35. *"Other risks: … `collapse`'s `debug_assert`."* Understated: it makes `multi_prepare_same` false without a
    hypothesis or a change of the patch (§2.11.2).
36. The grouping was planned as `SameV`. Neither `SameV` nor `SameM` fits a pure function that returns `Err`.
37. *"`position` uses the field's `eq` dictionary."* Also the commitments' (`Funs.lean:13221-13223`).
38. *"`verifyNativeWith E Features.solidity …`"* as the target. It fixes Keccak; with `HashAs` for a hash `H`
    the target is `Reference.verify`, as in `AENEAS-PLAN.md` §4.3.
39. *"No trusted file changes."* S1's models are hand-written text in `Extracted/FunsExternal.lean`.
40. The kit's two stages (`RangeBody`, `loop_range_eq`, then `foldRangeM` rules) duplicate each body's text
    in a step function. The one-stage rule of §2.0 replaced them; the two-stage form is kept as
    `loop_yields_eq`.

**§5**

41. G1 asks for "half the lines or fewer". Measured on two loops in the scratch kit: 45% fewer.
42. *"the two 1,000+ line definitions."* They are 330 and 264 lines; over 1,000 only with their loops.

**Noted, in a file this guide does not edit** (both fixed since, in commit 095da227)

43. `extraction/lean/Checks.lean`, header: "decisions 147 and 133"; decision 149 was meant. Fixed.
44. `docs/AENEAS-PLAN.md:495` cited `Midfall/Proofs/Main.lean:82` for `gen_certified`; it is at line 90. Fixed.

**Changed by the merge with the changes after the fourth review** (commit 3eb2a914, merged 2026-12-24). That
commit added theorems to `Midfall/Proofs/Main.lean`, checks to `tools/gates.py` and decisions 153 to 165 to
`PLAN.md`. This guide was written before it.

45. `gen_certified` moved from line 90 to line 105 of `Midfall/Proofs/Main.lean`. Corrected in §2.12.3 and
    §3.5 of this guide and in `docs/AENEAS-PLAN.md:495`.
46. The lines of `tools/gates.py` cited in §6.6 moved: 493-497 to 586-590, and 529-533 to 622-626. Corrected.
47. This guide asked for a decision 153, the one-stage rule and what G1 measured (§2.0.7, §5). That number went
    to the fourth review. The decision is to be logged under the next free number, 166. Corrected.

## 9. The scratch files, and what was checked

Nothing of this section is in the repository. The files were written in a scratch directory outside the
repository, which a reboot or a cleanup clears. The two that matter are copied whole into this guide:
`Kit2.lean` is Appendix A and `Sketches.lean` is Appendix B.

**To check them again.** Paste an appendix into a file outside the repository, then:

```text
cd formal
export PATH="$PWD/.toolchain/lean-4.36.0-darwin_aarch64/bin:$PATH"
cd extraction/lean
lake env lean /path/to/Kit2.lean          # 7 s on the machine of this session
lake env lean /path/to/Sketches.lean      # 6 s
```

**Result on 2026-12-23**, at commit 422c0892, Lean 4.36.0, with the text of the two appendices taken back
out of this file by a script: no error in either; `Kit2.lean` has 5 warnings "declaration uses `sorry`",
`Sketches.lean` has 14 (one for each theorem); no other warning.

**The status of every sample.**

Appendix A (the kit):

- *Proved (statement and proof checked):* `run_foldlM_cons`, `SameRun.loop_yields`, `usizeOfNatD_val`,
  `usizeRange_of_ge`, `usizeRange_of_lt`, `usizeRange_length`, `yields_range`, `yields_sliceIter`,
  `run_bind_eq`, `StepRun.bind_try`, `SameRun.bind_try`, `conv_io`, `readN_go_eq_foldlM`,
  `SameV.loop_yields`, `loop_spec`, `bindRun_pure`, `StepRun.try_last`, `SameRun.pushLoop`,
  `SameRun.lift_bind`, `mapExceptArray_go_eq_foldlM`, `loop_yields_eq`; and the two worked examples,
  `read_product_commitments_loop_same''` and `trash_loop_same'`, which are the tree's
  `read_product_commitments_loop_same` and `trash_loop_same` proved again with the kit.
- *Checked (statement elaborates, proof `sorry`):* `yields_intoIter` (its `nil` case is proved, its `cons`
  case is not), `SameV.pushLoop`, `foldlM_push_eq_mapM`, `forIn_yield_run`, `yields_enumerate`.
- *Definitions (checked):* `Yields`, `StepRun`, `usizeOfNatD`, `usizeRange`, `bindRun`, `foldListM`,
  `IterBody`.

Appendix B (the slices):

- *Checked (statement elaborates, proof `sorry`):* `rotate_omega_same`, `l_i_range_between_same` (S3);
  `degree_same`, `cs_degree_same`, `blinding_factors_same`, `chunk_by_degree_same` (S4);
  `logup_expressions_same` (S5); `permutation_queries_same` (S6); `compute_linearization_commitment_same`
  (S7); `partially_evaluate_identities_same` (S8); `parse_trace_same` (S9); `prepare_same` (S10);
  `labels_collapsible_same` (S11); `check_same` (S12).
- *Definitions (checked):* `RelBytes`, `FieldMore`, `RelCT`, `HashAs`, `cursorRead`, `HashableAs`,
  `SampleAs`, `SameS`, `SqueezeAs`, `CommonAs`, `RelLookup`, `RelFlag`, `RelPhase`, `RelCs`, `RelKey`,
  `SmallCs`, `Small`, `RelDomain`, `RelChunked`, `RelSlot`, `RelLabel`, `RelRef`, `RelQuery`,
  `RelLogupEvals`, `RelLogupCommitted`, `RelTrace`, `RelErr'`, `MultiPrepareAs`, `SmallInstances`, `SameE`,
  `labelsCollapsible`, `RelMsm`, `RelDual`, `PairingAs`.
- *Proved:* none.

Unchecked sketches, in §2 only: the model definitions of S1 and `GroupAs`, `MsmAs`, `CommitAs` (§2.1); the
six transcript theorems (§2.2); the three logup reads (§2.5.2); `grouped_add_same` (§2.7.2); the invariant of
`read_phases` (§2.9.3); `multi_prepare_same` (§2.11.3); `verify_same` and the Rust of patch 06 (§2.12).

"Checked" means that Lean accepted the statement's types against the real definitions. It does not mean the
statement is true: a hypothesis may be missing. §2 says, for each, which divergences were looked for.

**The quotes of the tree.** A script took every block that follows a `Tree:` line in this file (37 blocks) and
compared it with the lines named, at commit 422c0892. All agree. A second script took every block labelled
"proved" or "checked" in §2 and looked for each of its lines in the two scratch files: all are there, the
closing `:= by` apart. A third looked at every `file:line` in the text (312 references to files of the tree):
for 241 the line found there holds a name of the sentence; the other 71 were printed and read by eye (most
point inside a function). Bare line numbers in the tables (229) were checked the same way against `Funs.lean`
and the Reference. The references to Rust files (`test.rs:362-374`, `curves/Cargo.toml:16`, `mod.rs:511`,
`domain.rs:456-464` and the like) are the first version's or the generated comments'; they were not checked
again.

**The other scratch files** (not copied here):

- `dossier-A.md` to `dossier-F.md`: six reading reports, one for two slices or so, written by sub-agents for
  this guide: tables of functions and loops, excerpts, divergences with line numbers, the proofs to reuse.
  §2 holds what was taken from them; each of its parts names its dossier. Their line references went through
  the scripts above. Their claims about behaviour (which side fails where, which lengths agree) are readings
  of the code by a sub-agent: the ones this guide looked at again itself are those shown as `Tree:` blocks,
  and a claim that nobody tested says "by reading" or "not checked". Treat the others as a careful reading,
  not as a proof: the first `sorry`-free statement of each slice is the real test.
- `Kit.lean`: a first, two-stage version of the kit for ranges only; superseded by Appendix A.
- `ratio.py`, `rustlines.py`: the two scripts of §6.4.
- `ROADMAP-v1.md`: the first version of this file.

## Appendix A. The kit, as checked

The text of the scratch file `Kit2.lean` (§9), whole. It elaborates against commit 422c0892 with five
`sorry` (§9 names them). Everything else in it is proved. It is one file here; §2.0.5 says how to split it
into `Equivalence/Loops.lean`, `Bind.lean` and `RefShapes.lean`. The docstrings are those of a scratch
file: in the tree each needs the plain reading and the proof's plan that SPEC §13.4 asks for. This
appendix is here because the scratch directory does not last; delete it once S0 has put the kit in the
tree, and point §2.0 at the files.

Sketch (proved, but for the five `sorry`; `Kit2.lean`):
```lean
import Equivalence

/-!
Appendix A of `docs/EXTRACTION-ROADMAP.md`: the kit of §2.0 (the one-stage loop rule `Yields`, the rule for
Rust's `?`, the Reference's loops as folds) and two worked examples. A scratch file, not part of the
repository. Elaborate it with `lake env lean <this file>` from `formal/extraction/lean`.
-/

namespace Midfall.Extraction

open Aeneas Aeneas.Std
open Midfall.Halo2 (Transcript TranscriptM Fault IoErrorKind tmRead tmReadN PermutationArgument)

/-- **What an iterator yields.** `Yields next it l`: calling `next` from the state `it` gives the items of
    `l`, in order, and then `none`. -/
inductive Yields {I α : Type} (next : I → Result (Option α × I)) : I → List α → Prop
  | nil {it it' : I} : next it = .ok (none, it') → Yields next it []
  | cons {it it' : I} {a : α} {l : List α} :
      next it = .ok (some a, it') → Yields next it' l → Yields next it (a :: l)

/-- One step of a loop that carries the transcript, against one step of the Reference: the loop goes on
    with a state that `Inv` relates to the Reference's, or returns an `Err` where the Reference has an
    error, or panics where it panics. -/
def StepRun {τ σ σ' β ε : Type} (RelE : ε → Midfall.Halo2.Error → Prop)
    (Inv : σ → σ' → Transcript → Prop)
    (r : Result (ControlFlow σ (core.result.Result β ε × τ))) : Except Fault (σ' × Transcript) → Prop
  | .ok (s1', u1) => ∃ s1, r = .ok (.cont s1) ∧ Inv s1 s1' u1
  | .error (.error e) => ∃ e' t', r = .ok (.done (.Err e', t')) ∧ RelE e' e
  | .error (.panic _) => ∃ e, r = .fail e

/-- Running a `foldlM` over `a :: l`: the step on `a`, then the rest. -/
theorem run_foldlM_cons {α σ : Type} (f : σ → α → TranscriptM σ) (a : α) (l : List α) (s : σ)
    (u : Transcript) :
    ((a :: l).foldlM f s).run u =
      match (f s a).run u with
      | .ok (s1, u1) => (l.foldlM f s1).run u1
      | .error e => .error e := by
  rw [List.foldlM_cons, run_bind]
  rcases (f s a).run u with e | ⟨s1, u1⟩ <;> rfl

/-- **A loop that carries the transcript is the Reference's `foldlM`.** -/
theorem SameRun.loop_yields {I α α' τ σ σ' β ε : Type}
    {next : I → Result (Option α × I)}
    {body : I × σ → Result (ControlFlow (I × σ) (core.result.Result β ε × τ))}
    {RelT : τ → Transcript → Prop} {RelE : ε → Midfall.Halo2.Error → Prop}
    {RA : α → α' → Prop} {R : β → σ' → Prop} {f : σ' → α' → TranscriptM σ'}
    (Inv : Nat → σ → σ' → Transcript → Prop)
    (hstop : ∀ it it' s s' u, next it = .ok (none, it') → Inv 0 s s' u →
      ∃ a t', body (it, s) = .ok (.done (.Ok a, t')) ∧ R a s' ∧ RelT t' u)
    (hstep : ∀ m it it' a a' s s' u, next it = .ok (some a, it') → RA a a' → Inv (m + 1) s s' u →
      StepRun RelE (fun x s1' u1 => x.1 = it' ∧ Inv m x.2 s1' u1) (body (it, s)) ((f s' a').run u))
    {it : I} {l : List α} (hy : Yields next it l) :
    ∀ {l' : List α'} {s : σ} {s' : σ'} {u : Transcript}, List.Forall₂ RA l l' → Inv l.length s s' u →
      SameRun RelT R RelE (loop body (it, s)) ((l'.foldlM f s').run u) := by
  induction hy with
  | nil hn =>
    intro l' s s' u hl hinv
    cases hl
    obtain ⟨a, t', hb, hR, ht⟩ := hstop _ _ s s' u hn hinv
    rw [loop.eq_1, hb, bind_ok]
    exact ⟨a, t', rfl, hR, ht⟩
  | @cons it it' a l hn _ ih =>
    intro l' s s' u hl hinv
    cases hl with
    | cons ha hl =>
      rename_i a' l'
      have hs := hstep l.length it it' a a' s s' u hn ha hinv
      rw [loop.eq_1, run_foldlM_cons]
      revert hs
      cases hf : (f s' a').run u with
      | ok q =>
        obtain ⟨s1', u1⟩ := q
        rintro ⟨⟨it1, s1⟩, hb, hit, hinv1⟩
        subst hit
        rw [hb, bind_ok]
        exact ih hl hinv1
      | error e =>
        cases e with
        | error e =>
          rintro ⟨e', t', hb, hE⟩
          rw [hb, bind_ok]
          exact ⟨e', t', rfl, hE⟩
        | panic s =>
          rintro ⟨e, hb⟩
          rw [hb, bind_fail]
          exact ⟨e, rfl⟩

/-! ## What the iterators yield -/

/-- A natural number as a `usize`; `0` when it does not fit (never the case where the kit uses it). -/
def usizeOfNatD (k : Nat) : Usize :=
  if h : k < 2 ^ UScalarTy.Usize.numBits then UScalar.ofNatCore k h else 0#usize

theorem usizeOfNatD_val (i : Usize) : usizeOfNatD i.val = i := by
  have h := i.hBounds
  simp only [usizeOfNatD, h, ↓reduceDIte]
  exact UScalar.eq_of_val_eq (by simp)

/-- The `usize` values `i, i+1, …, n-1`, in order. -/
def usizeRange (i n : Usize) : List Usize :=
  (List.range' i.val (n.val - i.val)).map usizeOfNatD

theorem usizeRange_of_ge (i n : Usize) (h : n.val ≤ i.val) : usizeRange i n = [] := by
  simp [usizeRange, show n.val - i.val = 0 by omega]

theorem usizeRange_of_lt (i i' n : Usize) (h : i.val < n.val) (hi' : i'.val = i.val + 1) :
    usizeRange i n = i :: usizeRange i' n := by
  have e : n.val - i.val = (n.val - i'.val) + 1 := by omega
  simp only [usizeRange, e, List.range'_succ, List.map_cons, usizeOfNatD_val, hi']

theorem usizeRange_length (i n : Usize) : (usizeRange i n).length = n.val - i.val := by
  simp [usizeRange]

/-- The range `i..n` yields `i, …, n-1`. -/
theorem yields_range (n : Usize) : ∀ (m : Nat) (i : Usize), n.val - i.val = m →
    Yields (core.iter.range.IteratorRange.next core.iter.range.StepUsize)
      { start := i, «end» := n } (usizeRange i n) := by
  intro m
  induction m with
  | zero =>
    intro i hm
    rw [usizeRange_of_ge i n (by omega)]
    exact .nil (next_ge i n (by omega))
  | succ m ih =>
    intro i hm
    obtain ⟨i', hi', hnext⟩ := next_lt i n (by omega)
    rw [usizeRange_of_lt i i' n (by omega) hi']
    exact .cons hnext (ih i' (by omega))

/-- A slice's iterator at position `k` yields the items from `k` on. -/
theorem yields_sliceIter {α : Type} (s : Slice α) : ∀ (m k : Nat), s.val.length - k = m →
    Yields (core.slice.iter.IteratorSliceIter.next (T := α)) ⟨s, k⟩ (s.val.drop k) := by
  intro m
  induction m with
  | zero =>
    intro k hm
    have hk : ¬ k < (s.len : Nat) := by simp; omega
    rw [List.drop_eq_nil_of_le (by omega)]
    exact .nil (it' := ⟨s, k⟩) (by simp only [core.slice.iter.IteratorSliceIter.next, dite_eq_right hk])
  | succ m ih =>
    intro k hm
    have hk : k < s.val.length := by omega
    have hk' : k < (s.len : Nat) := by simpa using hk
    rw [List.drop_eq_getElem_cons hk]
    refine .cons (it' := ⟨s, k + 1⟩) ?_ (ih (k + 1) (by omega))
    simp only [core.slice.iter.IteratorSliceIter.next, dite_eq_left hk']
    rfl

/-- A vector's owning iterator yields its items. -/
theorem yields_intoIter {α : Type} : ∀ (l : List α) (v : alloc.vec.into_iter.IntoIter α), v.val = l →
    Yields (alloc.vec.into_iter.IteratorIntoIter.next (T := α)) v l := by
  intro l
  induction l with
  | nil =>
    intro v hv
    refine .nil (it' := v) ?_
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · rfl
    · simp_all
  | cons a l ih =>
    intro v hv
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    sorry

/-! ## Rust's `?` -/

/-- A run of the Reference, then a continuation on its value and transcript; an error stops. -/
def bindRun {β γ : Type} (y : Except Fault (β × Transcript))
    (k : β → Transcript → Except Fault (γ × Transcript)) : Except Fault (γ × Transcript) :=
  match y with
  | .ok (b, u') => k b u'
  | .error e => .error e

/-- Running `m >>= f` is `bindRun`: `run_bind` of `Same.lean` with the `match` named. -/
theorem run_bind_eq {β γ : Type} (m : TranscriptM β) (f : β → TranscriptM γ) (u : Transcript) :
    (m >>= f).run u = bindRun (m.run u) fun a u' => (f a).run u' := by
  rw [run_bind]; rfl

/-- **Rust's `?` on a call that carries the transcript, inside a loop.** The call `x` is the Reference's
    `y` (`SameRun`); on a value both go on (`hk`); on an `Err`, Rust converts it with `conv` and leaves the
    loop, and the Reference has the error; on a panic both panic.

    `M` is the generated `match cf with`, taken through its two behaviours (`hC`, `hB`, both `rfl` at a
    use): each generated `match` is a constant of its own, which Lean does not unify with a `match`
    written in a lemma (decision 149 met the same). -/
theorem StepRun.bind_try {τ α α' σ σ' β ε₀ ε : Type} {RelT : τ → Transcript → Prop}
    {R0 : α → α' → Prop} {RelE0 : ε₀ → Midfall.Halo2.Error → Prop}
    {RelE : ε → Midfall.Halo2.Error → Prop} {Inv : σ → σ' → Transcript → Prop}
    {x : Result (core.result.Result α ε₀ × τ)} {y : Except Fault (α' × Transcript)}
    {conv : core.convert.From ε ε₀}
    {M : τ → core.ops.control_flow.ControlFlow (core.result.Result Never ε₀) α →
      Result (ControlFlow σ (core.result.Result β ε × τ))}
    {K : α → τ → Result (ControlFlow σ (core.result.Result β ε × τ))}
    {k : α' → Transcript → Except Fault (σ' × Transcript)}
    (hC : ∀ t1 v, M t1 (.Continue v) = K v t1)
    (hB : ∀ t1 res, M t1 (.Break res) = Aeneas.Std.bind
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β conv res)
      fun r1 => .ok (.done (r1, t1)))
    (hconv : ∀ e0 e, RelE0 e0 e → ∃ e', conv.from e0 = .ok e' ∧ RelE e' e)
    (h : SameRun RelT R0 RelE0 x y)
    (hk : ∀ a a' t u, R0 a a' → RelT t u → StepRun RelE Inv (K a t) (k a' u)) :
    StepRun RelE Inv
      (Aeneas.Std.bind x (uncurry fun r t1 =>
        Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) (M t1)))
      (bindRun y k) := by
  match y, h with
  | .ok (b, u'), ⟨a, t', hx, hR, hT⟩ =>
    simp only [hx, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hC]
    exact hk a b t' u' hR hT
  | .error (.error e), ⟨e0, t', hx, hE⟩ =>
    obtain ⟨e', he', hRe⟩ := hconv e0 e hE
    simp only [hx, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hB,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_tc_ok, he']
    exact ⟨e', t', rfl, hRe⟩
  | .error (.panic _), ⟨e, hx⟩ =>
    simp only [hx, bind_fail]
    exact ⟨e, rfl⟩

/-- **Rust's `?` on a call that carries the transcript, outside a loop**: as `StepRun.bind_try`, with the
    function's own result in place of the loop's step. -/
theorem SameRun.bind_try {τ α α' β β' ε₀ ε : Type} {RelT : τ → Transcript → Prop}
    {R0 : α → α' → Prop} {R : β → β' → Prop} {RelE0 : ε₀ → Midfall.Halo2.Error → Prop}
    {RelE : ε → Midfall.Halo2.Error → Prop}
    {x : Result (core.result.Result α ε₀ × τ)} {y : Except Fault (α' × Transcript)}
    {conv : core.convert.From ε ε₀}
    {M : τ → core.ops.control_flow.ControlFlow (core.result.Result Never ε₀) α →
      Result (core.result.Result β ε × τ)}
    {K : α → τ → Result (core.result.Result β ε × τ)}
    {k : α' → Transcript → Except Fault (β' × Transcript)}
    (hC : ∀ t1 v, M t1 (.Continue v) = K v t1)
    (hB : ∀ t1 res, M t1 (.Break res) = Aeneas.Std.bind
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β conv res)
      fun r1 => .ok (r1, t1))
    (hconv : ∀ e0 e, RelE0 e0 e → ∃ e', conv.from e0 = .ok e' ∧ RelE e' e)
    (h : SameRun RelT R0 RelE0 x y)
    (hk : ∀ a a' t u, R0 a a' → RelT t u → SameRun RelT R RelE (K a t) (k a' u)) :
    SameRun RelT R RelE
      (Aeneas.Std.bind x (uncurry fun r t1 =>
        Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) (M t1)))
      (bindRun y k) := by
  match y, h with
  | .ok (b, u'), ⟨a, t', hx, hR, hT⟩ =>
    simp only [hx, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hC]
    exact hk a b t' u' hR hT
  | .error (.error e), ⟨e0, t', hx, hE⟩ =>
    obtain ⟨e', he', hRe⟩ := hconv e0 e hE
    simp only [hx, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hB,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_tc_ok, he']
    exact ⟨e', t', rfl, hRe⟩
  | .error (.panic _), ⟨e, hx⟩ =>
    simp only [hx, bind_fail]
    exact ⟨e, rfl⟩

/-- A read's `io::Error` becomes the verifier's `Error::Transcript` (`plonk/error.rs:44-49`). -/
theorem conv_io {RelIo : _root_.core.io.error.Error → IoErrorKind → Prop} :
    ∀ e0 e, RelIoErr RelIo e0 e →
      ∃ e', core.convert.From.from Extracted.plonk.error.Error.Insts.CoreConvertFromError e0 = .ok e' ∧
        RelErr RelIo e' e :=
  fun e0 _ h => ⟨.Transcript e0, rfl, relErr_of_relIoErr h⟩

/-! ## The Reference's shapes -/

/-- `m` reads in a row are a `foldlM` over any list of `m` items. -/
theorem readN_go_eq_foldlM {ι β : Type} (h : Midfall.Halo2.Hashable β) :
    ∀ (l : List ι) (u : Transcript) (acc : Array β),
      Transcript.readN.go h u acc l.length =
        (l.foldlM (fun (acc : Array β) (_ : ι) => do let v ← tmRead h; pure (acc.push v)) acc).run u := by
  intro l
  induction l with
  | nil => intro u acc; rw [List.length_nil, readN_go_zero]; rfl
  | cons a l ih =>
    intro u acc
    rw [List.length_cons, readN_go_succ, run_foldlM_cons, run_bind_pure, tmRead_run]
    rcases u.read h with e | ⟨v, u1⟩
    · rfl
    · exact ih u1 (acc.push v)

/-! ## The pure loop rule -/

/-- **A pure loop is the Reference's `foldlM`** (in `Except Fault`). The pure analogue of
    `SameRun.loop_yields`: no transcript, no `Err`; a panic of the Reference's step is a failure of the
    body. -/
theorem SameV.loop_yields {I α α' σ σ' β : Type}
    {next : I → Result (Option α × I)} {body : I × σ → Result (ControlFlow (I × σ) β)}
    {RA : α → α' → Prop} {R : β → σ' → Prop} {f : σ' → α' → Except Fault σ'}
    (Inv : Nat → σ → σ' → Prop)
    (hstop : ∀ it it' s s', next it = .ok (none, it') → Inv 0 s s' →
      ∃ b, body (it, s) = .ok (.done b) ∧ R b s')
    (hstep : ∀ m it it' a a' s s', next it = .ok (some a, it') → RA a a' → Inv (m + 1) s s' →
      SameV (fun r s1' => ∃ s1, r = .cont (it', s1) ∧ Inv m s1 s1') (body (it, s)) (f s' a'))
    {it : I} {l : List α} (hy : Yields next it l) :
    ∀ {l' : List α'} {s : σ} {s' : σ'}, List.Forall₂ RA l l' → Inv l.length s s' →
      SameV R (loop body (it, s)) (l'.foldlM f s') := by
  induction hy with
  | nil hn =>
    intro l' s s' hl hinv
    cases hl
    obtain ⟨b, hb, hR⟩ := hstop _ _ s s' hn hinv
    rw [loop.eq_1, hb, bind_ok]
    exact ⟨b, rfl, hR⟩
  | @cons it it' a l hn _ ih =>
    intro l' s s' hl hinv
    cases hl with
    | cons ha hl =>
      rename_i a' l'
      have hs := hstep l.length it it' a a' s s' hn ha hinv
      rw [loop.eq_1, List.foldlM_cons]
      revert hs
      cases hf : f s' a' with
      | ok s1' =>
        rintro ⟨r, hb, s1, rfl, hinv1⟩
        rw [hb, bind_ok]
        exact ih hl hinv1
      | error e =>
        rintro ⟨e', hb⟩
        rw [hb, bind_fail]
        exact ⟨e', rfl⟩

/-- **A loop without an iterator**: a `while` whose condition reads the state. `μ` goes down at each turn;
    `Inv` holds at each turn; `Post` holds of the value the loop leaves with. The loop then returns. -/
theorem loop_spec {σ β : Type} {body : σ → Result (ControlFlow σ β)} (μ : σ → Nat) (Inv : σ → Prop)
    (Post : β → Prop)
    (hbody : ∀ s, Inv s → (∃ s1, body s = .ok (.cont s1) ∧ Inv s1 ∧ μ s1 < μ s) ∨
      (∃ b, body s = .ok (.done b) ∧ Post b)) :
    ∀ s, Inv s → ∃ b, loop body s = .ok b ∧ Post b := by
  intro s
  induction h : μ s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro hinv
    rcases hbody s hinv with ⟨s1, hb, hinv1, hlt⟩ | ⟨b, hb, hP⟩
    · rw [loop.eq_1, hb, bind_ok]
      exact ih (μ s1) (h ▸ hlt) s1 rfl hinv1
    · rw [loop.eq_1, hb, bind_ok]
      exact ⟨b, rfl, hP⟩

/-- **A loop that pushes one item per turn is the Reference's `mapM`.** The step is given per item: on
    the item `a`, with the vector `acc` so far, the body pushes one value `c` related to `g a'`. -/
theorem SameV.pushLoop {I α α' γ γ' : Type}
    {next : I → Result (Option α × I)}
    {body : I × alloc.vec.Vec γ → Result (ControlFlow (I × alloc.vec.Vec γ) (alloc.vec.Vec γ))}
    {RA : α → α' → Prop} {RC : γ → γ' → Prop} {g : α' → Except Fault γ'}
    (hstop : ∀ it it' acc, next it = .ok (none, it') → body (it, acc) = .ok (.done acc))
    (hstep : ∀ it it' a a' (acc : alloc.vec.Vec γ), next it = .ok (some a, it') → RA a a' →
      acc.length < Usize.max →
      SameV (fun r c' => ∃ acc1 c, r = .cont (it', acc1) ∧ acc1.val = acc.val ++ [c] ∧ RC c c')
        (body (it, acc)) (g a'))
    {it : I} {l : List α} (hy : Yields next it l) {l' : List α'} (hl : List.Forall₂ RA l l')
    {acc : alloc.vec.Vec γ} {acc' : List γ'} (hacc : List.Forall₂ RC acc.val acc')
    (hroom : acc.length + l.length ≤ Usize.max) :
    SameV (fun v out => List.Forall₂ RC v.val out) (loop body (it, acc))
      ((l'.mapM g).map fun cs => acc' ++ cs) := by
  sorry

/-- The Reference's step with nothing after it: `bindRun` with the identity. -/
theorem bindRun_pure {β : Type} (y : Except Fault (β × Transcript)) :
    bindRun y (fun a u => .ok (a, u)) = y := by
  rcases y with e | ⟨a, u⟩ <;> rfl

/-- **Rust's `?` on the last call of a loop's step**: `StepRun.bind_try` when the Reference's step is the
    call alone. -/
theorem StepRun.try_last {τ α α' σ β ε₀ ε : Type} {RelT : τ → Transcript → Prop}
    {R0 : α → α' → Prop} {RelE0 : ε₀ → Midfall.Halo2.Error → Prop}
    {RelE : ε → Midfall.Halo2.Error → Prop} {Inv : σ → α' → Transcript → Prop}
    {x : Result (core.result.Result α ε₀ × τ)} {y : Except Fault (α' × Transcript)}
    {conv : core.convert.From ε ε₀}
    {M : τ → core.ops.control_flow.ControlFlow (core.result.Result Never ε₀) α →
      Result (ControlFlow σ (core.result.Result β ε × τ))}
    {K : α → τ → Result (ControlFlow σ (core.result.Result β ε × τ))}
    (hC : ∀ t1 v, M t1 (.Continue v) = K v t1)
    (hB : ∀ t1 res, M t1 (.Break res) = Aeneas.Std.bind
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β conv res)
      fun r1 => .ok (.done (r1, t1)))
    (hconv : ∀ e0 e, RelE0 e0 e → ∃ e', conv.from e0 = .ok e' ∧ RelE e' e)
    (h : SameRun RelT R0 RelE0 x y)
    (hk : ∀ a a' t u, R0 a a' → RelT t u → ∃ s1, K a t = .ok (.cont s1) ∧ Inv s1 a' u) :
    StepRun RelE Inv
      (Aeneas.Std.bind x (uncurry fun r t1 =>
        Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) (M t1)))
      y := by
  rw [← bindRun_pure y]
  exact StepRun.bind_try hC hB hconv h hk

/-- **`SameM.mapM_push` of the roadmap's first version**: a loop that reads or computes one item per turn with the
    transcript and pushes it is the Reference's `foldlM` that pushes (the form `Transcript.readN.go`,
    `mapExceptArray.go` and a `for` with `acc.push` are brought to). The prover gives the stop and one
    step; the vector, its room and the transcript are carried here. -/
theorem SameRun.pushLoop {I α α' τ γ γ' β ε : Type}
    {next : I → Result (Option α × I)}
    {body : I × τ × alloc.vec.Vec γ →
      Result (ControlFlow (I × τ × alloc.vec.Vec γ) (core.result.Result β ε × τ))}
    {RelT : τ → Transcript → Prop} {RelE : ε → Midfall.Halo2.Error → Prop}
    {RA : α → α' → Prop} {RC : γ → γ' → Prop} {R : β → Array γ' → Prop} {g : α' → TranscriptM γ'}
    (hstop : ∀ it it' t (acc : alloc.vec.Vec γ) (acc' : Array γ'), next it = .ok (none, it') →
      List.Forall₂ RC acc.val acc'.toList → ∃ b, body (it, t, acc) = .ok (.done (.Ok b, t)) ∧ R b acc')
    (hstep : ∀ it it' a a' t u (acc : alloc.vec.Vec γ), next it = .ok (some a, it') → RA a a' →
      RelT t u → acc.length < Usize.max →
      StepRun RelE (fun (x : I × τ × alloc.vec.Vec γ) (c' : γ') u1 =>
          x.1 = it' ∧ RelT x.2.1 u1 ∧ ∃ c, x.2.2.val = acc.val ++ [c] ∧ RC c c')
        (body (it, t, acc)) ((g a').run u))
    {it : I} {l : List α} (hy : Yields next it l) {l' : List α'} (hl : List.Forall₂ RA l l')
    {acc : alloc.vec.Vec γ} {acc' : Array γ'} (hacc : List.Forall₂ RC acc.val acc'.toList)
    (hroom : acc.length + l.length ≤ Usize.max) {t : τ} {u : Transcript} (htu : RelT t u) :
    SameRun RelT R RelE (loop body (it, t, acc))
      ((l'.foldlM (fun (acc' : Array γ') a' => do let c ← g a'; pure (acc'.push c)) acc').run u) := by
  refine SameRun.loop_yields (σ := τ × alloc.vec.Vec γ) (σ' := Array γ')
    (f := fun acc' a' => do let c ← g a'; pure (acc'.push c))
    (fun m s acc' u => s.2.length + m ≤ Usize.max ∧ List.Forall₂ RC s.2.val acc'.toList ∧ RelT s.1 u)
    ?_ ?_ hy hl ⟨hroom, hacc, htu⟩
  · rintro it it' ⟨t, acc⟩ acc' u hn ⟨_, hrel, htu⟩
    obtain ⟨b, hb, hR⟩ := hstop it it' t acc acc' hn hrel
    exact ⟨b, t, hb, hR, htu⟩
  · rintro m it it' a a' ⟨t, acc⟩ acc' u hn ha ⟨hlen, hrel, htu⟩
    have hs := hstep it it' a a' t u acc hn ha htu (by simp [alloc.vec.Vec.length] at hlen ⊢; omega)
    rw [run_bind_pure]
    revert hs
    cases (g a').run u with
    | ok q =>
      obtain ⟨c', u1⟩ := q
      rintro ⟨s1, hb, hit, htu1, c, hval, hRc⟩
      refine ⟨s1, hb, hit, ?_, ?_, htu1⟩
      · simp [alloc.vec.Vec.length, hval] at hlen ⊢; omega
      · rw [hval, Array.toList_push]
        exact List.rel_append hrel (List.Forall₂.cons hRc List.Forall₂.nil)
    | error e =>
      cases e with
      | error e => exact id
      | panic s => exact id

/-- **`SameM.lift` of the roadmap's first version**: a pure call in the middle of a function that carries the
    transcript.
    The Reference lifts a pure function with `StateT.lift`; when the pure function cannot return
    `Fault.error` (`hne`), a `SameV` fact about the call is enough, and the transcript does not move. -/
theorem SameRun.lift_bind {τ α α' β β' ε : Type} {RelT : τ → Transcript → Prop} {R0 : α → α' → Prop}
    {R : β → β' → Prop} {RelE : ε → Midfall.Halo2.Error → Prop}
    {x : Result α} {y : Except Fault α'} {K : α → Result (core.result.Result β ε × τ)}
    {k : α' → TranscriptM β'} {u : Transcript}
    (hne : ∀ e, y ≠ .error (.error e))
    (h : SameV R0 x y)
    (hk : ∀ a a', R0 a a' → SameRun RelT R RelE (K a) ((k a').run u)) :
    SameRun RelT R RelE (Aeneas.Std.bind x K) ((StateT.lift y >>= k).run u) := by
  rw [run_bind_eq]
  cases y with
  | ok a' =>
    obtain ⟨a, hx, hR⟩ := h
    rw [hx, bind_ok]
    exact hk a a' hR
  | error e =>
    cases e with
    | error e => exact absurd rfl (hne e)
    | panic m =>
      obtain ⟨e, hx⟩ := h
      rw [hx, bind_fail]
      exact ⟨e, rfl⟩

/-! ## More shapes of the Reference -/

/-- `mapExceptArray.go` is a `foldlM` that pushes. -/
theorem mapExceptArray_go_eq_foldlM {α β : Type} (f : α → Except Fault β) :
    ∀ (l : List α) (acc : Array β),
      Midfall.Halo2.mapExceptArray.go f l acc =
        l.foldlM (fun (acc : Array β) x => do let y ← f x; pure (acc.push y)) acc := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    rw [Midfall.Halo2.mapExceptArray.go, List.foldlM_cons]
    cases f a with
    | error e => rfl
    | ok y => exact ih (acc.push y)

/-- A `foldlM` that pushes `g a` at each step is `mapM g`, after what was there. -/
theorem foldlM_push_eq_mapM {α β : Type} (g : α → Except Fault β) :
    ∀ (l : List α) (acc : Array β),
      l.foldlM (fun (acc : Array β) x => do let y ← g x; pure (acc.push y)) acc =
        (l.mapM g).map fun ys => acc ++ ys.toArray := by
  sorry

/-- A `for` of the Reference that never breaks is a `foldlM`. -/
theorem forIn_yield_run {α σ : Type} (f : σ → α → TranscriptM σ) (l : List α) (s : σ) :
    (forIn l s fun a s => do let s1 ← f s a; pure (ForInStep.yield s1)) = l.foldlM f s := by
  sorry

/-! ## What `enumerate` yields -/

/-- `enumerate` over an iterator that yields `l` yields `l` with its positions from `c` on. -/
theorem yields_enumerate {I Item : Type} (inst : core.iter.traits.iterator.Iterator I Item) :
    ∀ {it : I} {l : List Item}, Yields inst.next it l → ∀ (c : Usize), c.val + l.length ≤ Usize.max →
      Yields (core.iter.adapters.enumerate.IteratorEnumerate.next inst) { iter := it, count := c }
        (((List.range' c.val l.length).map usizeOfNatD).zip l) := by
  sorry


/-! ## The two-stage form: a loop as a structural fold -/

/-- A fold over a list with early exit, in `Result`: the shape every iterator loop is brought to. -/
def foldListM {α σ β : Type} (step : α → σ → Result (ControlFlow σ β)) (fin : σ → Result β) :
    List α → σ → Result β
  | [], s => fin s
  | a :: l, s => Aeneas.Std.bind (step a s) fun r =>
      match r with
      | .cont s' => foldListM step fin l s'
      | .done b => .ok b

/-- `body` is `step` on an item and `fin` at the end, for the iterator `next`. -/
structure IterBody {I α σ β : Type} (next : I → Result (Option α × I))
    (body : I × σ → Result (ControlFlow (I × σ) β))
    (step : α → σ → Result (ControlFlow σ β)) (fin : σ → Result β) : Prop where
  stop : ∀ it it' s, next it = .ok (none, it') →
    body (it, s) = Aeneas.Std.bind (fin s) fun b => .ok (.done b)
  step : ∀ it it' a s, next it = .ok (some a, it') →
    body (it, s) = Aeneas.Std.bind (step a s) fun r =>
      match r with
      | .cont s' => .ok (.cont (it', s'))
      | .done b => .ok (.done b)

/-- **The normal form of an iterator loop** (`loop_range_eq` of the roadmap's first version, for any iterator). -/
theorem loop_yields_eq {I α σ β : Type} {next : I → Result (Option α × I)}
    {body : I × σ → Result (ControlFlow (I × σ) β)}
    {step : α → σ → Result (ControlFlow σ β)} {fin : σ → Result β}
    (hb : IterBody next body step fin) {it : I} {l : List α} (hy : Yields next it l) :
    ∀ s, loop body (it, s) = foldListM step fin l s := by
  induction hy with
  | nil hn =>
    intro s
    rw [loop.eq_1, hb.stop _ _ s hn, foldListM]
    cases fin s <;> simp
  | @cons it it' a l hn _ ih =>
    intro s
    rw [loop.eq_1, hb.step _ _ a s hn, foldListM, Aeneas.Std.bind_assoc]
    congr 1
    funext r
    cases r with
    | cont s' => simp only [bind_ok]; exact ih s'
    | done b => simp only [bind_ok]

/-! ## Worked examples -/

variable {F CS T Repr Par VPar C VG CRepr CRepr2 H I O : Type}
  (ti : Extracted.transcript.Transcript T H I O)
  (RelT : T → Transcript → Prop) (RelIo : _root_.core.io.error.Error → IoErrorKind → Prop)

/-- The first worked example again, with `SameRun.pushLoop` and `StepRun.try_last`. -/
theorem read_product_commitments_loop_same''
    (hc : Extracted.transcript.Hashable C H) {G₁ : Type} (hG : Midfall.Halo2.Hashable G₁)
    (RC : C → G₁ → Prop) (hread : ReadAs RelT RelIo RC (ti.read hc) hG) (n i : Usize)
    (acc : alloc.vec.Vec C) (acc' : Array G₁) (t : T) (u : Transcript)
    (hacc : acc.length ≤ i.val) (hrel : List.Forall₂ RC acc.val acc'.toList) (htu : RelT t u) :
    SameRun RelT
      (fun c (a : Array G₁) => List.Forall₂ RC c.permutation_product_commitments.val a.toList)
      (RelErr RelIo)
      (Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop F CS Repr Par VPar VG
        CRepr CRepr2 ti hc { start := i, «end» := n } t acc)
      (Transcript.readN.go hG u acc' (n.val - i.val)) := by
  rw [← usizeRange_length i n, readN_go_eq_foldlM,
    Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop]
  refine SameRun.pushLoop (RA := fun _ _ => True) ?_ ?_ (yields_range n _ i rfl)
    (List.forall₂_same.mpr fun _ _ => trivial) hrel (by rw [usizeRange_length]; scalar_tac) htu
  · rintro it it' t acc acc' hnext hrel
    simp only [Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop.body, hnext,
      bind_ok, uncurry_apply_pair]
    exact ⟨_, rfl, hrel⟩
  · rintro it it' a - t u acc hnext - htu hroom
    simp only [Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop.body, hnext,
      bind_ok, uncurry_apply_pair]
    rw [tmRead_run]
    refine StepRun.try_last (fun _ _ => rfl) (fun _ _ => rfl) conv_io (hread.at htu)
      fun a b t2 u2 hR htu2 => ?_
    obtain ⟨acc1, hacc1, hpush⟩ := push_ok acc a hroom
    simp only [hpush, bind_ok]
    exact ⟨_, rfl, rfl, htu2, a, hacc1, hR⟩

theorem trash_loop_same' {F Repr : Type} {p : ℕ} [Fact (Nat.Prime p)]
    (pf : Extracted.ff.PrimeField F Repr) (RF : F → Midfall.Fr p → Prop)
    {delta : Midfall.Fr p} (hF : FieldAs pf RF delta)
    {cb : Midfall.Halo2.Expression.Callbacks (Midfall.Fr p) (Except Fault (Midfall.Fr p))}
    {adv' fix' inst' ch' : Array (Midfall.Fr p)} (hcb : EvalShape cb adv' fix' inst' ch')
    {adv fix inst ch : Slice F}
    (hadv : List.Forall₂ RF adv.val adv'.toList) (hfix : List.Forall₂ RF fix.val fix'.toList)
    (hinst : List.Forall₂ RF inst.val inst'.toList) (hch : List.Forall₂ RF ch.val ch'.toList)
    (tc : F) (tc' : Midfall.Fr p) (htc : RF tc tc')
    (s : Slice (Extracted.plonk.circuit.Expression F))
    (l' : List (Midfall.Halo2.Expression (Midfall.Fr p)))
    (hl : List.Forall₂ (RelExpr RF) s.val l') (k : Nat) (acc : F) (acc' : Midfall.Fr p)
    (hacc : RF acc acc') :
    SameV RF
      (loop (fun x => Extracted.plonk.trash.Evaluated.expressions_loop.body pf tc adv fix inst ch x.1 x.2)
        (⟨s, k⟩, acc))
      ((l'.drop k).foldlM (fun acc e => do
          let v ← Midfall.Halo2.Expression.evaluate cb e
          pure (acc * tc' + v)) acc') := by
  refine SameV.loop_yields (Inv := fun _ acc acc' => RF acc acc') ?_ ?_ (yields_sliceIter s _ k rfl)
    (List.forall₂_drop k hl) hacc
  · rintro it it' acc acc' hnext hacc
    simp only [Extracted.plonk.trash.Evaluated.expressions_loop.body, hnext, bind_ok, uncurry_apply_pair]
    exact ⟨acc, rfl, hacc⟩
  · rintro m it it' e e' acc acc' hnext he hacc
    simp only [Extracted.plonk.trash.Evaluated.expressions_loop.body, hnext, bind_ok, uncurry_apply_pair]
    refine SameV.std_bind (evaluate_field_same pf RF hF hcb hadv hfix hinst hch _ _ he)
      fun v v' hv => ?_
    obtain ⟨t, ht, hRt⟩ := hF.mul hacc htc
    obtain ⟨c1, hc1, hRc1⟩ := hF.add hRt hv
    simp only [ht, hc1, bind_ok]
    exact ⟨_, rfl, _, rfl, hRc1⟩


end Midfall.Extraction
```

## Appendix B. The relations and the statements, as checked

The text of the scratch file `Sketches.lean` (§9), whole. It elaborates against commit 422c0892; every
theorem's proof is `sorry`. The definitions marked NEW are proposals: `RelKey`, `RelCs` and `Small` are a
first text of `Equivalence/Relations.lean` (§3.1, §3.4), and each slice will add fields to them. Delete
a part of this appendix when its slice has put the statement in the tree.

Sketch (checked; `Sketches.lean`):
```lean
import Equivalence

/-!
Appendix B of `docs/EXTRACTION-ROADMAP.md`: the hypotheses, relations and statements of the slices (§2), as
sketches that elaborate; every proof is `sorry`. A scratch file, not part of the repository. Elaborate it with
`lake env lean <this file>` from `formal/extraction/lean`.
-/

namespace Midfall.Extraction

open Aeneas Aeneas.Std
open Midfall.Halo2

/-- NEW. The same bytes, in Aeneas's type and in the Reference's. -/
def RelBytes (v : List Std.U8) (b : Midfall.Bytes) : Prop :=
  v.map (fun x => x.val) = b.data.toList.map (fun x => x.toNat)

/-- NEW. What S3 to S11 need of the field beyond `FieldAs` (`Equivalence/Expressions.lean:52`). To be merged
    into `FieldAs`. -/
structure FieldMore {F Repr : Type} {p : ℕ} [Fact (Nat.Prime p)] (pf : Extracted.ff.PrimeField F Repr)
    (RF : F → Midfall.Fr p → Prop) (numBits : Nat) : Prop where
  add_val : ∀ {a a' b b'}, RF a a' → RF b b' →
    ∃ c, pf.FieldInst.coreopsarithAddInst.add a b = .ok c ∧ RF c (a' + b')
  add_assign : ∀ {a a' b b'}, RF a a' → RF b b' →
    ∃ c, pf.FieldInst.coreopsarithAddAssignInst.add_assign a b = .ok c ∧ RF c (a' + b')
  add_assign_ref : ∀ {a a' b b'}, RF a a' → RF b b' →
    ∃ c, pf.FieldInst.coreopsarithAddAssignSelfSharedSelfInst.add_assign a b = .ok c ∧ RF c (a' + b')
  sub_assign : ∀ {a a' b b'}, RF a a' → RF b b' →
    ∃ c, pf.FieldInst.coreopsarithSubAssignInst.sub_assign a b = .ok c ∧ RF c (a' - b')
  clone : ∀ a, pf.FieldInst.corecloneCloneInst.clone a = .ok a
  eq : ∀ {a a' b b'}, RF a a' → RF b b' →
    pf.FieldInst.corecmpEqInst.partialEqInst.eq a b = .ok (decide (a' = b'))
  ne : ∀ {a a' b b'}, RF a a' → RF b b' →
    pf.FieldInst.corecmpEqInst.partialEqInst.ne a b = .ok (decide (a' ≠ b'))
  default : ∃ d, pf.FieldInst.coredefaultDefaultInst.default = .ok d ∧ RF d 0
  invert_ok : ∀ {a a'}, RF a a' → a' ≠ 0 →
    ∃ c, pf.FieldInst.invert a = .ok c ∧ c.is_some.val = 1#u8 ∧ RF c.value a'⁻¹
  invert_zero : ∀ {a}, RF a 0 → ∃ c, pf.FieldInst.invert a = .ok c ∧ c.is_some.val = 0#u8
  from_u64 : ∀ n : Std.U64, ∃ c, pf.coreconvertFromSelfU64Inst.from n = .ok c ∧ RF c (n.val : Midfall.Fr p)
  from_u128 : ∀ n : Std.U128, ∃ c, pf.from_u128 n = .ok c ∧ RF c (n.val : Midfall.Fr p)
  num_bits : ∃ n, pf.NUM_BITS = .ok n ∧ n.val = numBits
  repr : ∀ {a a'}, RF a a' → ∃ r s, pf.to_repr a = .ok r ∧
    pf.coreconvertAsRefSelf_ReprSliceU8Inst.as_ref r = .ok s ∧ RelBytes s.val (Midfall.frToRepr a')

/-- NEW. **The transcript of Rust against the Reference's.** -/
structure RelCT {H I O : Type} (RH : H → Midfall.Bytes → Prop) (Hfun : Midfall.Bytes → Midfall.H256)
    (t : Extracted.transcript.CircuitTranscript H I O) (u : Transcript) : Prop where
  state : RH t.state u.state
  buffer : RelBytes t.buffer.inner.val u.buffer
  pos : t.buffer.pos.val = u.pos
  bound : u.pos ≤ u.buffer.size
  hash : u.hash = Hfun

/-- NEW. **The hasher is the Reference's hash function.** -/
structure HashAs {H I O : Type} (th : Extracted.transcript.TranscriptHash H I O)
    (RH : H → Midfall.Bytes → Prop) (RI : I → Midfall.Bytes → Prop) (RO : O → Midfall.Bytes → Prop)
    (Hfun : Midfall.Bytes → Midfall.H256) : Prop where
  init : ∃ s, th.init = .ok s ∧ RH s Midfall.Bytes.empty
  absorb : ∀ {s b i j}, RH s b → RI i j → ∃ s', th.absorb s i = .ok s' ∧ RH s' (ByteArray.append b j)
  squeeze : ∀ {s b}, RH s b → ∃ o s', th.squeeze s = .ok (o, s') ∧
    RO o (Midfall.wordToBytesBE (Hfun b)) ∧ RH s' (Midfall.wordToBytesBE (Hfun b))

/-- The one `Read` record the transcript passes to `Hashable.read` (`Funs.lean:15194-15195`). -/
noncomputable abbrev cursorRead : Extracted.alloc.io.read.Read (_root_.core.io.cursor.Cursor (alloc.vec.Vec Std.U8)) :=
  Extracted.core.io.cursor.Cursor.Insts.AllocIoReadRead
    (Extracted.alloc.vec.Vec.Insts.CoreConvertAsRefSlice Std.U8 alloc.alloc.Global)

/-- NEW. **A codec of Rust is the Reference's.** -/
structure HashableAs {α β H I O : Type} (hd : Extracted.transcript.Hashable α H)
    (th : Extracted.transcript.TranscriptHash H I O) (RI : I → Midfall.Bytes → Prop)
    (RelIo : _root_.core.io.error.Error → IoErrorKind → Prop) (R : α → β → Prop)
    (h : Midfall.Halo2.Hashable β) : Prop where
  to_input : ∀ {a b}, R a b → ∃ i, hd.to_input th a = .ok i ∧ RI i (h.toInput b)
  read_short : ∀ {c : _root_.core.io.cursor.Cursor (alloc.vec.Vec Std.U8)} {buf},
    RelBytes c.inner.val buf → Midfall.bytesTake buf c.pos.val h.width = none →
    ∃ e c', hd.read cursorRead c = .ok (.Err e, c') ∧ RelIo e .unexpectedEof
  read_bad : ∀ {c : _root_.core.io.cursor.Cursor (alloc.vec.Vec Std.U8)} {buf repr},
    RelBytes c.inner.val buf → Midfall.bytesTake buf c.pos.val h.width = some repr →
    h.readRepr? repr = none → ∃ e c', hd.read cursorRead c = .ok (.Err e, c') ∧ RelIo e .other
  read_ok : ∀ {c : _root_.core.io.cursor.Cursor (alloc.vec.Vec Std.U8)} {buf repr b},
    RelBytes c.inner.val buf → Midfall.bytesTake buf c.pos.val h.width = some repr →
    h.readRepr? repr = some b → ∃ a c', hd.read cursorRead c = .ok (.Ok a, c') ∧ R a b ∧
      c'.inner = c.inner ∧ c'.pos.val = c.pos.val + h.width

/-- NEW. **The sampler is the Reference's reduction of the digest.** -/
def SampleAs {F H I O : Type} {p : ℕ} [Fact (Nat.Prime p)] (sd : Extracted.transcript.Sampleable F H)
    (th : Extracted.transcript.TranscriptHash H I O) (RO : O → Midfall.Bytes → Prop)
    (RF : F → Midfall.Fr p → Prop) : Prop :=
  ∀ {o d}, RO o d → d.size = 32 →
    ∃ x, sd.sample th o = .ok x ∧ RF x (Midfall.frOfDigest (Midfall.bytesToWordBE d))

/-- NEW. `SameM` for a function that takes the transcript and cannot return `Err`. -/
def SameS {τ α β : Type} (RelT : τ → Transcript → Prop) (R : α → β → Prop) (x : τ → Result (α × τ))
    (y : TranscriptM β) : Prop :=
  ∀ t u, RelT t u → match y.run u with
    | .ok (b, u') => ∃ a t', x t = .ok (a, t') ∧ R a b ∧ RelT t' u'
    | .error _ => ∃ e, x t = .fail e

/-- NEW. **The transcript's `squeeze_challenge` is the Reference's.** -/
def SqueezeAs {T H I O F : Type} {p : ℕ} [Fact (Nat.Prime p)] (ti : Extracted.transcript.Transcript T H I O)
    (RelT : T → Transcript → Prop) (RF : F → Midfall.Fr p → Prop)
    (sd : Extracted.transcript.Sampleable F H) : Prop :=
  SameS RelT RF (ti.squeeze_challenge sd) tmSqueezeChallenge

/-- NEW. **The transcript's `common` is the Reference's.** -/
def CommonAs {T H I O α β : Type} (ti : Extracted.transcript.Transcript T H I O)
    (RelT : T → Transcript → Prop) (RelIo : _root_.core.io.error.Error → IoErrorKind → Prop)
    (R : α → β → Prop) (hd : Extracted.transcript.Hashable α H) (h : Midfall.Halo2.Hashable β) : Prop :=
  ∀ {a b}, R a b → SameM RelT (fun _ _ => True) (RelIoErr RelIo) (fun t => ti.common hd t a) (tmCommon h b)

/-- NEW. A lookup of Rust against the Reference's: related selector, inputs and table. Name left free. -/
structure RelLookup {F : Type} {p : ℕ} (RF : F → Midfall.Fr p → Prop)
    (a : Extracted.plonk.logup.BatchedArgument F) (a' : LogupBatchedArgument (Midfall.Fr p)) : Prop where
  selector : RelExpr RF a.selector a'.selector
  inputs : List.Forall₂
    (fun (x : alloc.vec.Vec (Extracted.plonk.circuit.Expression F))
        (x' : Array (Expression (Midfall.Fr p))) => List.Forall₂ (RelExpr RF) x.val x'.toList)
    a.input_expressions.val a'.inputExpressions.toList
  table : List.Forall₂ (RelExpr RF) a.table_expressions.val a'.tableExpressions.toList

/-- NEW. A selector flag: Rust's pair `(bool, Option<usize>)` against the Reference's structure. -/
def RelFlag (s : Extracted.plonk.circuit.SelectorFlag) (s' : Midfall.Halo2.SelectorFlag) : Prop :=
  s.1 = s'.isSimple ∧ RelIdx s.2 s'.colIdx

/-- NEW. A phase: Rust's `u8` against the Reference's `Nat`. -/
def RelPhase (q : Extracted.plonk.circuit.sealed.Phase) (q' : Midfall.Halo2.Phase) : Prop :=
  (q : Std.U8).val = q'.val

/-- NEW. **The constraint system of Rust against the Reference's**: every field that the verifier reads. -/
structure RelCs {F : Type} {p : ℕ} (RF : F → Midfall.Fr p → Prop)
    (cs : Extracted.plonk.circuit.ConstraintSystem F) (cs' : ConstraintSystem (Midfall.Fr p)) : Prop where
  numFixed : cs.num_fixed_columns.val = cs'.numFixedColumns
  numAdvice : cs.num_advice_columns.val = cs'.numAdviceColumns
  numInstance : cs.num_instance_columns.val = cs'.numInstanceColumns
  numChallenges : cs.num_challenges.val = cs'.numChallenges
  flags : List.Forall₂ RelFlag cs.selector_flags.val cs'.selectorFlags.toList
  advicePhase : List.Forall₂ RelPhase cs.advice_column_phase.val cs'.adviceColumnPhase.toList
  challengePhase : List.Forall₂ RelPhase cs.challenge_phase.val cs'.challengePhase.toList
  gates : List.Forall₂ (RelGate RF) cs.gates.val cs'.gates.toList
  queries : RelQueries cs cs'
  numAdviceQueries : List.Forall₂ (fun (a : Usize) (b : Nat) => a.val = b)
    cs.num_advice_queries.val cs'.numAdviceQueries.toList
  permutation : List.Forall₂ RelCol cs.permutation.columns.val cs'.permutation.columns.toList
  lookups : List.Forall₂ (RelLookup RF) cs.lookups.val cs'.lookups.toList
  trashcans : List.Forall₂ (RelTrashArg RF) cs.trashcans.val cs'.trashcans.toList
  minimumDegree : RelIdx cs.minimum_degree cs'.minimumDegree

/-- NEW. **The verifying key of Rust against the Reference's.** -/
structure RelKey {F CS Repr Par VPar C VG CRepr CRepr2 G₁ : Type} {p : ℕ}
    (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop)
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (vk' : VerifyingKey (Midfall.Fr p) G₁) : Prop where
  cs : RelCs RF vk.cs vk'.cs
  n : vk.domain.n.val = vk'.domain.n
  quotientPolyDegree : vk.domain.quotient_poly_degree.val = vk'.domain.quotientPolyDegree
  omega : RF vk.domain.omega vk'.domain.omega
  omegaInv : RF vk.domain.omega_inv vk'.domain.omegaInv
  barycentricWeight : RF vk.domain.barycentric_weight vk'.domain.barycentricWeight
  fixedCommitments : List.Forall₂ RC vk.fixed_commitments.val vk'.fixedCommitments.toList
  permutationCommitments :
    List.Forall₂ RC vk.permutation.commitments.val vk'.permutation.commitments.toList
  csDegree : vk.cs_degree.val = vk'.csDegree
  transcriptRepr : RF vk.transcript_repr vk'.transcriptRepr


/-- NEW. **The constraint system is small**: the bounds under which no checked operation of the key
    functions overflows where the Reference goes on. `2 ^ 29` is below the largest `usize` of a 32-bit
    target as well. -/
structure SmallCs {F : Type} (cs' : ConstraintSystem F) : Prop where
  gateDegrees : ∀ g ∈ cs'.gates.toList, ∀ e ∈ g.polys.toList, e.degree ≤ 2 ^ 29
  trashDegrees : ∀ a ∈ cs'.trashcans.toList, ∀ e ∈ a.constraintExpressions.toList, e.degree ≤ 2 ^ 29
  lookupSelector : ∀ a ∈ cs'.lookups.toList, a.selector.degree ≤ 2 ^ 29
  lookupTable : ∀ a ∈ cs'.lookups.toList, ∀ e ∈ a.tableExpressions.toList, e.degree ≤ 2 ^ 29
  lookupInputs : ∀ a ∈ cs'.lookups.toList, ∀ row ∈ a.inputExpressions.toList, ∀ e ∈ row.toList,
    e.degree ≤ 2 ^ 29
  lookupCount : ∀ a ∈ cs'.lookups.toList, a.inputExpressions.size ≤ 2 ^ 29
  fixedSelectors : cs'.numSimpleSelectors ≤ cs'.numFixedColumns

/-- NEW. **The key is small.** -/
structure Small {G₁ : Type} {p : ℕ} (vk' : VerifyingKey (Midfall.Fr p) G₁) : Prop where
  cs : SmallCs vk'.cs
  csDegree : 1 ≤ vk'.csDegree ∧ vk'.csDegree ≤ 2 ^ 29
  quotientPolyDegree : vk'.domain.quotientPolyDegree ≤ 2 ^ 29
  n : 1 ≤ vk'.domain.n
  blinding : ∀ bf, vk'.cs.blindingFactors = .ok bf → bf + 1 < 2 ^ 31

/-! ## S3 -/

/-- NEW. The domain of Rust against the Reference's: the fields that the verifier reads. -/
structure RelDomain {F : Type} {p : ℕ} (RF : F → Midfall.Fr p → Prop)
    (d : Extracted.poly.domain.EvaluationDomain F) (d' : EvaluationDomain (Midfall.Fr p)) : Prop where
  n : d.n.val = d'.n
  quotientPolyDegree : d.quotient_poly_degree.val = d'.quotientPolyDegree
  omega : RF d.omega d'.omega
  omegaInv : RF d.omega_inv d'.omegaInv
  barycentricWeight : RF d.barycentric_weight d'.barycentricWeight

theorem rotate_omega_same {F Repr : Type} {p : ℕ} [Fact (Nat.Prime p)]
    (w : Extracted.ff.WithSmallOrderMulGroup F Repr 3#u8) (RF : F → Midfall.Fr p → Prop)
    {delta : Midfall.Fr p} (hF : FieldAs w.PrimeFieldInst RF delta)
    (d : Extracted.poly.domain.EvaluationDomain F) (d' : EvaluationDomain (Midfall.Fr p))
    (hd : RelDomain RF d d') (v : F) (v' : Midfall.Fr p) (hv : RF v v')
    (r : Extracted.poly.Rotation) (r' : Rotation) (hr : RelRot r r') :
    ∃ c, d.rotate_omega w v r = .ok c ∧ RF c (d'.rotateOmega v' r') := by
  sorry

theorem l_i_range_between_same {F Repr : Type} {p : ℕ} [Fact (Nat.Prime p)]
    (w : Extracted.ff.WithSmallOrderMulGroup F Repr 3#u8) (RF : F → Midfall.Fr p → Prop)
    {delta : Midfall.Fr p} {numBits : Nat} (hF : FieldAs w.PrimeFieldInst RF delta)
    (hF' : FieldMore w.PrimeFieldInst RF numBits)
    (d : Extracted.poly.domain.EvaluationDomain F) (d' : EvaluationDomain (Midfall.Fr p))
    (hd : RelDomain RF d d') (x xn : F) (x' xn' : Midfall.Fr p) (hx : RF x x') (hxn : RF xn xn')
    (start stop : Std.I32) (hwin : stop.val - start.val ≤ 2 ^ 31) :
    ∃ v, d.l_i_range_between w x xn start stop = .ok v ∧
      List.Forall₂ RF v.val
        (d'.lIRange x' xn' ((List.range (stop.val - start.val).toNat).map fun i => start.val + i)).toList := by
  sorry

/-! ## S4 -/

theorem degree_same {F : Type} {p : ℕ} [Fact (Nat.Prime p)] (ff : Extracted.ff.Field F)
    (RF : F → Midfall.Fr p → Prop) (e : Extracted.plonk.circuit.Expression F)
    (e' : Expression (Midfall.Fr p)) (h : RelExpr RF e e') (hb : e'.degree ≤ 2 ^ 29) :
    ∃ d, Extracted.plonk.circuit.Expression.degree ff e = .ok d ∧ d.val = e'.degree := by
  sorry

theorem cs_degree_same {F : Type} {p : ℕ} [Fact (Nat.Prime p)] (ff : Extracted.ff.Field F)
    (RF : F → Midfall.Fr p → Prop) (cs : Extracted.plonk.circuit.ConstraintSystem F)
    (cs' : ConstraintSystem (Midfall.Fr p)) (hcs : RelCs RF cs cs') (hs : SmallCs cs') :
    SameV (fun (a : Usize) (b : Nat) => a.val = b) (cs.degree ff) cs'.degree := by
  sorry

theorem blinding_factors_same {F : Type} {p : ℕ} [Fact (Nat.Prime p)] (ff : Extracted.ff.Field F)
    (RF : F → Midfall.Fr p → Prop) (cs : Extracted.plonk.circuit.ConstraintSystem F)
    (cs' : ConstraintSystem (Midfall.Fr p)) (hcs : RelCs RF cs cs') (hs : SmallCs cs') :
    SameV (fun (a : Usize) (b : Nat) => a.val = b) (cs.blinding_factors ff) cs'.blindingFactors := by
  sorry

/-- NEW. A chunked lookup of Rust against the Reference's. -/
structure RelChunked {F : Type} {p : ℕ} (RF : F → Midfall.Fr p → Prop)
    (a : Extracted.plonk.logup.ChunkedArgument F) (a' : LogupChunkedArgument (Midfall.Fr p)) : Prop where
  selector : RelExpr RF a.selector a'.selector
  chunks : List.Forall₂
    (fun (c : alloc.vec.Vec (alloc.vec.Vec (Extracted.plonk.circuit.Expression F)))
        (c' : Array (Array (Expression (Midfall.Fr p)))) =>
      List.Forall₂ (fun (x : alloc.vec.Vec (Extracted.plonk.circuit.Expression F))
          (x' : Array (Expression (Midfall.Fr p))) => List.Forall₂ (RelExpr RF) x.val x'.toList)
        c.val c'.toList)
    a.input_expression_chunks.val a'.inputExpressionChunks.toList
  table : List.Forall₂ (RelExpr RF) a.table_expressions.val a'.tableExpressions.toList

theorem chunk_by_degree_same {F : Type} {p : ℕ} [Fact (Nat.Prime p)] (ff : Extracted.ff.Field F)
    (RF : F → Midfall.Fr p → Prop) (hclone : ∀ a, ff.corecloneCloneInst.clone a = .ok a)
    (a : Extracted.plonk.logup.BatchedArgument F) (a' : LogupBatchedArgument (Midfall.Fr p))
    (ha : RelLookup RF a a') (d : Usize) (hd : 1 ≤ d.val ∧ d.val ≤ 2 ^ 29)
    (hsel : a'.selector.degree ≤ 2 ^ 29) (htab : ∀ e ∈ a'.tableExpressions.toList, e.degree ≤ 2 ^ 29)
    (hin : ∀ row ∈ a'.inputExpressions.toList, ∀ e ∈ row.toList, e.degree ≤ 2 ^ 29)
    (hcount : a'.inputExpressions.size ≤ 2 ^ 29) :
    SameV (RelChunked RF) (a.chunk_by_degree ff d) (a'.chunkByDegree d.val) := by
  sorry


/-! ## S6 (first: S5 and S7 use its relations) -/

/-- NEW. A slot of Rust against the Reference's: the same constructor and the same numbers. -/
def RelSlot : Extracted.poly.query.CommitSlot → CommitSlot → Prop
  | .Advice a b, .advice a' b' => a.val = a' ∧ b.val = b'
  | .Instance a b, .instance_ a' b' => a.val = a' ∧ b.val = b'
  | .PermProduct a b, .permProduct a' b' => a.val = a' ∧ b.val = b'
  | .LookupM a b, .lookupM a' b' => a.val = a' ∧ b.val = b'
  | .LookupHelper a b c, .lookupHelper a' b' c' => a.val = a' ∧ b.val = b' ∧ c.val = c'
  | .LookupAcc a b, .lookupAcc a' b' => a.val = a' ∧ b.val = b'
  | .Trash a b, .trash a' b' => a.val = a' ∧ b.val = b'
  | .Fixed a, .fixed a' => a.val = a'
  | .Sigma a, .sigma a' => a.val = a'
  | .Anon a, .anon a' => a.val = a'
  | _, _ => False

/-- NEW. A label of Rust against the Reference's. -/
def RelLabel : Extracted.poly.query.CommitmentLabel → CommitmentLabel → Prop
  | .Advice i, .advice i' => i.val = i'
  | .Instance i, .instance_ i' => i.val = i'
  | .Fixed i, .fixed i' => i.val = i'
  | .Permutation i, .permutation i' => i.val = i'
  | .Custom s, .custom s' => s = s'
  | .NoLabel, .noLabel => True
  | _, _ => False

/-- NEW. A commitment reference of Rust against the Reference's. -/
def RelRef {F C G₁ : Type} {p : ℕ} (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop) :
    Extracted.poly.query.CommitmentReference F C → CommitmentReference (Midfall.Fr p) G₁ → Prop
  | .OnePiece s c, .onePiece s' c' => RelSlot s s' ∧ RC c c'
  | .Linear ps ss ls, .linear ps' ss' ls' =>
    List.Forall₂ RC ps.val ps'.toList ∧ List.Forall₂ RF ss.val ss'.toList ∧
      List.Forall₂ RelLabel ls.val ls'.toList
  | _, _ => False

/-- NEW. **A query of Rust against the Reference's.** -/
structure RelQuery {F C G₁ : Type} {p : ℕ} (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop)
    (q : Extracted.poly.query.VerifierQuery F C) (q' : VerifierQuery (Midfall.Fr p) G₁) : Prop where
  point : RF q.point q'.point
  label : RelLabel q.commitment_label q'.commitmentLabel
  commitment : RelRef RF RC q.commitment q'.commitment
  eval : RF q.eval q'.eval

theorem permutation_queries_same {F CS Repr Par VPar C VG CRepr CRepr2 G₁ : Type} {p : ℕ}
    [Fact (Nat.Prime p)] (w : Extracted.ff.WithSmallOrderMulGroup F Repr 3#u8)
    (pcs : Extracted.poly.commitment.PolynomialCommitmentScheme CS F Par VPar C VG CRepr CRepr2)
    (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop) {delta : Midfall.Fr p}
    (hF : FieldAs w.PrimeFieldInst RF delta)
    (hclone : ∀ c, pcs.CommitmentBoundsInst.corecloneCloneInst.clone c = .ok c)
    (REv : Extracted.plonk.permutation.verifier.Evaluated F CS Repr Par VPar C VG CRepr CRepr2 →
      Permutation.Evaluated (Midfall.Fr p) G₁ → Prop)
    (ev : Extracted.plonk.permutation.verifier.Evaluated F CS Repr Par VPar C VG CRepr CRepr2)
    (ev' : Permutation.Evaluated (Midfall.Fr p) G₁) (hev : REv ev ev')
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (vk' : VerifyingKey (Midfall.Fr p) G₁) (hvk : RelKey RF RC vk vk') (hs : Small vk')
    (x : F) (x' : Midfall.Fr p) (hx : RF x x') (proof : Usize) (bf : Nat)
    (hbf : vk'.cs.blindingFactors = .ok bf) :
    SameV (fun v (out : Array (VerifierQuery (Midfall.Fr p) G₁)) =>
        List.Forall₂ (RelQuery RF RC) v.val out.toList)
      (ev.queries w pcs vk x proof) (ev'.queries vk'.domain bf x' proof.val) := by
  sorry

/-! ## S5 -/

/-- NEW. The evaluations of a lookup, Rust's against the Reference's. -/
structure RelLogupEvals {F Repr : Type} {p : ℕ} (RF : F → Midfall.Fr p → Prop)
    (ev : Extracted.plonk.logup.Evaluated F Repr) (ev' : Logup.Evals (Midfall.Fr p)) : Prop where
  multiplicities : RF ev.multiplicities_eval ev'.multiplicitiesEval
  helpers : List.Forall₂ RF ev.helper_evals.val ev'.helperEvals.toList
  accumulator : RF ev.accumulator_eval ev'.accumulatorEval
  accumulatorNext : RF ev.accumulator_next_eval ev'.accumulatorNextEval

theorem logup_expressions_same {F Repr : Type} {p : ℕ} [Fact (Nat.Prime p)]
    (pf : Extracted.ff.PrimeField F Repr) (RF : F → Midfall.Fr p → Prop) {delta : Midfall.Fr p}
    {numBits : Nat} (hF : FieldAs pf RF delta) (hF' : FieldMore pf RF numBits)
    (ev : Extracted.plonk.logup.Evaluated F Repr) (ev' : Logup.Evals (Midfall.Fr p))
    (hev : RelLogupEvals RF ev ev')
    (arg : Extracted.plonk.logup.ChunkedArgument F) (arg' : LogupChunkedArgument (Midfall.Fr p))
    (harg : RelChunked RF arg arg')
    {l0 lLast lBlind theta beta : F} {l0' lLast' lBlind' theta' beta' : Midfall.Fr p}
    (h0 : RF l0 l0') (hLast : RF lLast lLast') (hBlind : RF lBlind lBlind') (htheta : RF theta theta')
    (hbeta : RF beta beta')
    {adv fix inst ch : Slice F} {adv' fix' inst' ch' : Array (Midfall.Fr p)}
    (hadv : List.Forall₂ RF adv.val adv'.toList) (hfix : List.Forall₂ RF fix.val fix'.toList)
    (hinst : List.Forall₂ RF inst.val inst'.toList) (hch : List.Forall₂ RF ch.val ch'.toList)
    (hroom : ev'.helperEvals.size + 2 ≤ 2 ^ 29) :
    SameV (fun v (out : Array (Midfall.Fr p)) => List.Forall₂ RF v.val out.toList)
      (Extracted.plonk.logup.Evaluated.expressions pf ev l0 lLast lBlind arg theta beta adv fix inst ch)
      (Logup.expressions ev' l0' lLast' lBlind' theta' beta' arg' adv' fix' inst' ch') := by
  sorry

/-! ## S7 -/

theorem compute_linearization_commitment_same {F CS Repr Repr1 Repr2 Par VPar C VG CRepr CRepr2 G₁ : Type}
    {p : ℕ} [Fact (Nat.Prime p)] (pf : Extracted.ff.PrimeField F Repr)
    (w : Extracted.ff.WithSmallOrderMulGroup F Repr1 3#u8)
    (fub : Extracted.ff.FromUniformBytes F Repr2 64#usize) (ord : core.cmp.Ord F)
    (pcs : Extracted.poly.commitment.PolynomialCommitmentScheme CS F Par VPar C VG CRepr CRepr2)
    (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop) {delta : Midfall.Fr p} {numBits : Nat}
    (hF : FieldAs pf RF delta) (hF' : FieldMore pf RF numBits)
    (hclone : ∀ c, pcs.CommitmentBoundsInst.corecloneCloneInst.clone c = .ok c)
    (exprs : alloc.vec.Vec (Option Usize × F)) (exprs' : Array (Option Nat × Midfall.Fr p))
    (he : List.Forall₂ (RelTerm RF) exprs.val exprs'.toList)
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (vk' : VerifyingKey (Midfall.Fr p) G₁) (hvk : RelKey RF RC vk vk')
    {x y xn sf : F} {x' y' xn' sf' : Midfall.Fr p} (hx : RF x x') (hy : RF y y') (hxn : RF xn xn')
    (hsf : RF sf sf') (limbs : Slice C) (limbs' : Array G₁) (hl : List.Forall₂ RC limbs.val limbs'.toList)
    (hroom : limbs'.size + exprs'.size + vk'.cs.selectorFlags.size + 1 ≤ 2 ^ 29) :
    SameV (RelQuery RF RC)
      (Extracted.plonk.linearization.verifier.compute_linearization_commitment pf w fub ord pcs exprs vk
        x y xn sf limbs)
      (computeLinearizationCommitment exprs' vk' x' y' xn' sf' limbs') := by
  sorry


/-! ## S8 -/

theorem partially_evaluate_identities_same {F CS Repr Repr1 Par VPar C VG CRepr CRepr2 G₁ : Type} {p : ℕ}
    [Fact (Nat.Prime p)] (w : Extracted.ff.WithSmallOrderMulGroup F Repr 3#u8)
    (fub : Extracted.ff.FromUniformBytes F Repr1 64#usize)
    (pcs : Extracted.poly.commitment.PolynomialCommitmentScheme CS F Par VPar C VG CRepr CRepr2)
    (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop) {delta : Midfall.Fr p} {numBits : Nat}
    (hF : FieldAs w.PrimeFieldInst RF delta) (hF' : FieldMore w.PrimeFieldInst RF numBits)
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (vk' : VerifyingKey (Midfall.Fr p) G₁) (hvk : RelKey RF RC vk vk') (hs : Small vk')
    (hchunk : ∀ l ∈ vk'.cs.lookups.toList, ∃ c, l.chunkByDegree vk'.csDegree = .ok c)
    {fix ch : Slice F} {fix' ch' : Array (Midfall.Fr p)}
    (hfix : List.Forall₂ RF fix.val fix'.toList) (hch : List.Forall₂ RF ch.val ch'.toList)
    {inst adv : Slice (alloc.vec.Vec F)} {inst' adv' : Array (Array (Midfall.Fr p))}
    (hinst : List.Forall₂ (fun (r : alloc.vec.Vec F) (r' : Array (Midfall.Fr p)) =>
      List.Forall₂ RF r.val r'.toList) inst.val inst'.toList)
    (hadv : List.Forall₂ (fun (r : alloc.vec.Vec F) (r' : Array (Midfall.Fr p)) =>
      List.Forall₂ RF r.val r'.toList) adv.val adv'.toList)
    {perm : Slice (Extracted.plonk.permutation.verifier.Evaluated F CS Repr Par VPar C VG CRepr CRepr2)}
    {perm' : Array (Array (Permutation.SetEvaluated (Midfall.Fr p)))}
    (hperm : List.Forall₂ (fun e (e' : Array (Permutation.SetEvaluated (Midfall.Fr p))) =>
      List.Forall₂ (RelSet RF) e.sets.val e'.toList) perm.val perm'.toList)
    {lk : Slice (alloc.vec.Vec
      (Extracted.plonk.logup.verifier.Evaluated F CS Repr Par VPar C VG CRepr CRepr2))}
    {lk' : Array (Array (Logup.Evals (Midfall.Fr p)))}
    (hlk : List.Forall₂ (fun (r : alloc.vec.Vec _) (r' : Array (Logup.Evals (Midfall.Fr p))) =>
      List.Forall₂ (fun e e' => RelLogupEvals RF e.evaluated e') r.val r'.toList) lk.val lk'.toList)
    {tr : Slice (alloc.vec.Vec
      (Extracted.plonk.trash.verifier.Evaluated F CS Repr Par VPar C VG CRepr CRepr2))}
    {tr' : Array (Array (Trash.Eval (Midfall.Fr p)))}
    (htr : List.Forall₂ (fun (r : alloc.vec.Vec _) (r' : Array (Trash.Eval (Midfall.Fr p))) =>
      List.Forall₂ (fun e e' => RF e.evaluated.trash_eval e'.trashEval) r.val r'.toList)
      tr.val tr'.toList)
    {common : Extracted.plonk.permutation.verifier.CommonEvaluated F Repr}
    {common' : Permutation.CommonEvaluated (Midfall.Fr p)}
    (hcommon : List.Forall₂ RF common.permutation_evals.val common'.permutationEvals.toList)
    {x xn beta gamma theta tc : F} {x' xn' beta' gamma' theta' tc' : Midfall.Fr p}
    (hx : RF x x') (hxn : RF xn xn') (hbeta : RF beta beta') (hgamma : RF gamma gamma')
    (htheta : RF theta theta') (htc : RF tc tc')
    (B : Nat) (hroom : inst'.size * B ≤ 2 ^ 29) :
    SameV (fun v (out : Array (Option Nat × Midfall.Fr p)) => List.Forall₂ (RelTerm RF) v.val out.toList)
      (Extracted.plonk.partially_evaluate_identities_verifier w fub pcs vk fix inst adv perm lk tr common
        x xn beta gamma theta tc ch)
      (partiallyEvaluateIdentities delta vk' fix' inst' adv' perm' lk' tr' common' x' xn' beta' gamma'
        theta' tc' ch') := by
  sorry

/-! ## S9 -/

/-- NEW. The commitments of one lookup, Rust's against the Reference's. -/
structure RelLogupCommitted {F CS Repr Par VPar C VG CRepr CRepr2 G₁ : Type} (RC : C → G₁ → Prop)
    (c : Extracted.plonk.logup.verifier.Committed F CS Repr Par VPar C VG CRepr CRepr2)
    (c' : Logup.Committed G₁) : Prop where
  multiplicities : RC c.multiplicities c'.multiplicities
  helpers : List.Forall₂ RC c.helper_polys.val c'.helperPolys.toList
  accumulator : RC c.accumulator c'.accumulator

/-- NEW. **The trace of Rust against the Reference's.** -/
structure RelTrace {F CS Repr Par VPar C VG CRepr CRepr2 G₁ : Type} {p : ℕ}
    (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop)
    (tr : Extracted.plonk.traces.VerifierTrace F CS Repr Par VPar C VG CRepr CRepr2)
    (tr' : VerifierTrace (Midfall.Fr p) G₁) : Prop where
  advice : List.Forall₂ (fun (r : alloc.vec.Vec C) (r' : Array G₁) => List.Forall₂ RC r.val r'.toList)
    tr.advice_commitments.val tr'.adviceCommitments.toList
  lookups : List.Forall₂ (fun (r : alloc.vec.Vec _) (r' : Array (Logup.Committed G₁)) =>
    List.Forall₂ (RelLogupCommitted RC) r.val r'.toList) tr.lookups.val tr'.lookups.toList
  trashcans : List.Forall₂ (fun (r : alloc.vec.Vec _) (r' : Array (Trash.Committed G₁)) =>
    List.Forall₂ (fun e e' => RC e.trash_commitment e'.trashCommitment) r.val r'.toList)
    tr.trashcans.val tr'.trashcans.toList
  permutations : List.Forall₂ (fun e (e' : Permutation.Committed G₁) =>
    List.Forall₂ RC e.permutation_product_commitments.val e'.permutationProductCommitments.toList)
    tr.permutations.val tr'.permutations.toList
  challenges : List.Forall₂ RF tr.challenges.val tr'.challenges.toList
  beta : RF tr.beta tr'.beta
  gamma : RF tr.gamma tr'.gamma
  theta : RF tr.theta tr'.theta
  trashChallenge : RF tr.trash_challenge tr'.trashChallenge
  y : RF tr.y tr'.y

/-- NEW. The errors of `plonk::Error` that the verifier can return, against the Reference's. It extends
    `RelErr` (`Equivalence/Permutation.lean:41`) by two cases. -/
def RelErr' (RelIo : _root_.core.io.error.Error → IoErrorKind → Prop) :
    Extracted.plonk.error.Error → Midfall.Halo2.Error → Prop
  | .Transcript e, .transcript k => RelIo e k
  | .InvalidInstances, .invalidInstances => True
  | .Opening, .opening => True
  | _, _ => False

theorem parse_trace_same {F CS T Repr Repr1 Par VPar C VG CRepr CRepr2 H I O G₁ : Type} {p : ℕ}
    [Fact (Nat.Prime p)] [One G₁] (w : Extracted.ff.WithSmallOrderMulGroup F Repr 3#u8)
    (hdF : Extracted.transcript.Hashable F H) (sd : Extracted.transcript.Sampleable F H)
    (fub : Extracted.ff.FromUniformBytes F Repr1 64#usize) (ord : core.cmp.Ord F)
    (pcs : Extracted.poly.commitment.PolynomialCommitmentScheme CS F Par VPar C VG CRepr CRepr2)
    (ti : Extracted.transcript.Transcript T H I O) (hdC : Extracted.transcript.Hashable C H)
    (tib : Extracted.transcript.TranscriptInputBytes I)
    (RelT : T → Transcript → Prop) (RelIo : _root_.core.io.error.Error → IoErrorKind → Prop)
    (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop) (g1 : G1Codec G₁)
    {delta : Midfall.Fr p} {numBits : Nat}
    (hF : FieldAs w.PrimeFieldInst RF delta) (hF' : FieldMore w.PrimeFieldInst RF numBits)
    (hF'' : FieldMore fub.PrimeFieldInst RF numBits)
    (hreadC : ReadAs RelT RelIo RC (ti.read hdC) (hashableG1 g1))
    (hcommonC : CommonAs ti RelT RelIo RC hdC (hashableG1 g1))
    (hcommonF : CommonAs ti RelT RelIo RF hdF hashableFr)
    (hsq : SqueezeAs ti RelT RF sd)
    (hcloneC : ∀ c, pcs.CommitmentBoundsInst.corecloneCloneInst.clone c = .ok c)
    (hdefault : ∃ d, pcs.CommitmentBoundsInst.coredefaultDefaultInst.default = .ok d ∧ RC d 1)
    (feat : Features) (hfeat : feat.committedInstances = true)
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (vk' : VerifyingKey (Midfall.Fr p) G₁) (hvk : RelKey RF RC vk vk') (hs : Small vk')
    {ci : Slice (alloc.vec.Vec C)} {ci' : Array (Array G₁)}
    (hci : List.Forall₂ (fun (r : alloc.vec.Vec C) (r' : Array G₁) => List.Forall₂ RC r.val r'.toList)
      ci.val ci'.toList)
    {inst : Slice (alloc.vec.Vec (alloc.vec.Vec F))} {inst' : Array (Array (Array (Midfall.Fr p)))}
    (hinst : List.Forall₂ (fun (r : alloc.vec.Vec (alloc.vec.Vec F)) (r' : Array (Array (Midfall.Fr p))) =>
      List.Forall₂ (fun (c : alloc.vec.Vec F) (c' : Array (Midfall.Fr p)) =>
        List.Forall₂ RF c.val c'.toList) r.val r'.toList) inst.val inst'.toList)
    (hsum : ∀ pr ∈ List.zip ci'.toList inst'.toList, pr.1.size + pr.2.size ≤ 2 ^ 29) :
    SameM RelT (RelTrace RF RC) (RelErr' RelIo)
      (Extracted.plonk.verifier.parse_trace w hdF sd fub ord pcs ti hdC tib vk ci inst)
      (parseTrace g1 feat vk' ci' inst') := by
  sorry


/-! ## S10 -/

section S10

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)] [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- NEW. **The hypothesis on the scheme**: `mp`, the dictionary's `multi_prepare` applied to its seven
    dictionaries, is the Reference's `pcs.multiPrepare`, on related queries. The errors need no relation:
    both callers replace any error by `Opening`. -/
def MultiPrepareAs {τ F C VG : Type} (RelT : τ → Transcript → Prop)
    (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop)
    (RelGuard : VG → DualMSM (Midfall.Fr p) G₁ G₂ Gₜ → Prop)
    (mp : Slice (Extracted.poly.query.VerifierQuery F C) → τ →
      Result (core.result.Result VG Extracted.poly.Error × τ))
    (pcs : Pcs p G₁ G₂ Gₜ) : Prop :=
  ∀ (qs : Slice (Extracted.poly.query.VerifierQuery F C)) (qs' : Array (VerifierQuery (Midfall.Fr p) G₁)),
    List.Forall₂ (RelQuery RF RC) qs.val qs'.toList →
      SameM RelT RelGuard (fun _ _ => True) (mp qs) (pcs.multiPrepare qs')

/-- NEW. What `Small` must say of the call data: no instance column is longer than `2 ^ 29`. -/
def SmallInstances {α : Type} (inst' : Array (Array (Array α))) : Prop :=
  ∀ row ∈ inst'.toList, ∀ col ∈ row.toList, col.size ≤ 2 ^ 29

theorem prepare_same {F CS T Repr Repr5 Par VPar C VG CRepr CRepr2 H I O : Type} [One G₁]
    (w : Extracted.ff.WithSmallOrderMulGroup F Repr 3#u8)
    (pcsd : Extracted.poly.commitment.PolynomialCommitmentScheme CS F Par VPar C VG CRepr CRepr2)
    (ti : Extracted.transcript.Transcript T H I O) (hdF : Extracted.transcript.Hashable F H)
    (sd : Extracted.transcript.Sampleable F H) (fub : Extracted.ff.FromUniformBytes F Repr5 64#usize)
    (hh : core.hash.Hash F) (ord : core.cmp.Ord F) (hdC : Extracted.transcript.Hashable C H)
    (tib : Extracted.transcript.TranscriptInputBytes I)
    (RelT : T → Transcript → Prop) (RelIo : _root_.core.io.error.Error → IoErrorKind → Prop)
    (RF : F → Midfall.Fr p → Prop) (RC : C → G₁ → Prop)
    (RelGuard : VG → DualMSM (Midfall.Fr p) G₁ G₂ Gₜ → Prop) (g1 : G1Codec G₁)
    {delta : Midfall.Fr p} {numBits : Nat}
    (hF : FieldAs w.PrimeFieldInst RF delta) (hF' : FieldMore w.PrimeFieldInst RF numBits)
    (hF'' : FieldMore fub.PrimeFieldInst RF numBits)
    (hreadC : ReadAs RelT RelIo RC (ti.read hdC) (hashableG1 g1))
    (hreadF : ReadAs RelT RelIo RF (ti.read hdF) hashableFr)
    (hcommonC : CommonAs ti RelT RelIo RC hdC (hashableG1 g1))
    (hcommonF : CommonAs ti RelT RelIo RF hdF hashableFr)
    (hsq : SqueezeAs ti RelT RF sd)
    (hcloneC : ∀ c, pcsd.CommitmentBoundsInst.corecloneCloneInst.clone c = .ok c)
    (hdefault : ∃ d, pcsd.CommitmentBoundsInst.coredefaultDefaultInst.default = .ok d ∧ RC d 1)
    (pcs : Pcs p G₁ G₂ Gₜ)
    (hmp : MultiPrepareAs RelT RF RC RelGuard (pcsd.multi_prepare ti sd hh ord hdF hdC tib) pcs)
    (feat : Features) (hfeat : feat = Features.solidity)
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (vk' : VerifyingKey (Midfall.Fr p) G₁) (hvk : RelKey RF RC vk vk') (hwf : vk'.WellFormed feat)
    (hs : Small vk')
    {ci : Slice (alloc.vec.Vec C)} {ci' : Array (Array G₁)}
    (hci : List.Forall₂ (fun (r : alloc.vec.Vec C) (r' : Array G₁) => List.Forall₂ RC r.val r'.toList)
      ci.val ci'.toList)
    {inst : Slice (alloc.vec.Vec (alloc.vec.Vec F))} {inst' : Array (Array (Array (Midfall.Fr p)))}
    (hinst : List.Forall₂ (fun (r : alloc.vec.Vec (alloc.vec.Vec F)) (r' : Array (Array (Midfall.Fr p))) =>
      List.Forall₂ (fun (c : alloc.vec.Vec F) (c' : Array (Midfall.Fr p)) =>
        List.Forall₂ RF c.val c'.toList) r.val r'.toList) inst.val inst'.toList)
    (hsi : SmallInstances inst') (hone : inst'.size = 1) :
    SameM RelT RelGuard (RelErr' RelIo)
      (Extracted.plonk.verifier.prepare_owned w pcsd ti hdF sd fub hh ord hdC tib vk ci inst)
      (Verifier.prepare g1 delta feat pcs vk' ci' inst') := by
  sorry

end S10


/-! ## S11 and S12 -/

/-- NEW. **A pure function of Rust that can return `Err`, against an `Except Fault`**: a value against a
    related value, an `Err` against a `Fault.error`, a panic against a panic. Nothing is said of which
    error: the caller replaces any by `Opening`. -/
def SameE {α β ε : Type} (R : α → β → Prop) (x : Result (core.result.Result α ε)) (y : Except Fault β) :
    Prop :=
  match y with
  | .ok b => ∃ a, x = .ok (.Ok a) ∧ R a b
  | .error (.error _) => ∃ e, x = .ok (.Err e)
  | .error (.panic _) => ∃ e, x = .fail e

/-- NEW. The test of `collapse`'s `debug_assert!`, on the Reference's labels. The Reference has none. -/
def labelsCollapsible (ls : List CommitmentLabel) : Bool :=
  ls.all fun l => match l with
    | .advice _ | .noLabel => true
    | _ => false

theorem labels_collapsible_same (ls : Slice Extracted.poly.query.CommitmentLabel)
    (ls' : List CommitmentLabel) (h : List.Forall₂ RelLabel ls.val ls') :
    Extracted.poly.kzg.msm.labels_collapsible ls = .ok (labelsCollapsible ls') := by
  sorry

section S11

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)] [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- NEW. An MSM of Rust against the Reference's: three related vectors. -/
structure RelMsm {E Fr G1 G2 G2P R1 R2 : Type} (RF : Fr → Midfall.Fr p → Prop) (RC : G1 → G₁ → Prop)
    (m : Extracted.poly.kzg.msm.MSMKZG E Fr G1 G2 G2P R1 R2) (m' : MSMKZG (Midfall.Fr p) G₁) : Prop where
  scalars : List.Forall₂ RF m.scalars.val m'.scalars.toList
  bases : List.Forall₂ RC m.bases.val m'.bases.toList
  labels : List.Forall₂ RelLabel m.labels.val m'.labels.toList

/-- NEW. **The guard of Rust against the Reference's.** -/
structure RelDual {E Fr G1 G2 G2P R1 R2 : Type} (RF : Fr → Midfall.Fr p → Prop) (RC : G1 → G₁ → Prop)
    (d : Extracted.poly.kzg.msm.DualMSM E Fr G1 G2 G2P R1 R2)
    (d' : DualMSM (Midfall.Fr p) G₁ G₂ Gₜ) : Prop where
  left : RelMsm RF RC d.left d'.left
  right : RelMsm RF RC d.right d'.right

/-- NEW. **The hypothesis on the pairing**: the engine's `pairing_check` computes the Reference's test
    (`Exec/Kzg/Msm.lean:273-276`), on related points. `RP` relates a prepared point of `G2` to a point. -/
def PairingAs {E Fr G1 G2 G2P R1 R2 : Type} (ke : Extracted.poly.kzg.KzgEngine E Fr G1 G2 G2P R1 R2)
    (RC : G1 → G₁ → Prop) (RP : G2P → G₂ → Prop) : Prop :=
  ∀ l r s n l' r' s' n', RC l l' → RC r r' → RP s s' → RP n n' →
    ke.pairing_check l r s n = .ok (decideBool (P.decEqGₜ
      (Additive.toMul (P.e (Additive.ofMul l') (Additive.ofMul s') +
        P.e (Additive.ofMul r') (Additive.ofMul n'))) 1))

theorem check_same {E Fr G1 G2 G2P R1 R2 : Type} (ke : Extracted.poly.kzg.KzgEngine E Fr G1 G2 G2P R1 R2)
    (RF : Fr → Midfall.Fr p → Prop) (RC : G1 → G₁ → Prop) (RP : G2P → G₂ → Prop)
    {delta : Midfall.Fr p} {numBits : Nat}
    (hF : FieldAs ke.ffPrimeFieldInst RF delta) (hF' : FieldMore ke.ffPrimeFieldInst RF numBits)
    (hpair : PairingAs (Gₜ := Gₜ) ke RC RP)
    (d : Extracted.poly.kzg.msm.DualMSM E Fr G1 G2 G2P R1 R2) (d' : DualMSM (Midfall.Fr p) G₁ G₂ Gₜ)
    (hd : RelDual RF RC d d')
    (hleft : d'.left.bases.size = 1 ∧ d'.left.scalars.size = 1) (hright : 2 ≤ d'.right.scalars.size)
    (hrw : d'.right.scalars.size = d'.right.bases.size)
    (params : Extracted.poly.kzg.params.ParamsVerifierKZG E Fr G1 G2 G2P R1 R2)
    (params' : ParamsVerifierKZG G₁ G₂)
    (hs : RP params.s_g2_prepared params'.sG2Prepared) (hn : RP params.n_g2_prepared params'.nG2Prepared) :
    Extracted.poly.kzg.msm.DualMSM.check ke d params = .ok (DualMSM.check d' params') := by
  sorry

end S11

end Midfall.Extraction
```
