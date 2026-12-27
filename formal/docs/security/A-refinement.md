# A. Abstract verifier and refinement (T1) — crude skeleton

Status: crude skeleton (2026-12-24), written under a 20-minute limit set by the user; proof wave
of 2026-12-27 (phase 1 and W2.A1 done, `blocks_injective` proved, own formulas for M2 to M6
drafted and tested, §8). Files:
`formal/security/MidfallSecurity/Abstract/{Local,Chain,Accepts,Refinement}.lean`. All four build
with `lake build MidfallSecurity.Abstract.Refinement`. The draft
`Abstract/Formulas.lean` is imported by nothing (build it with
`lake build MidfallSecurity.Abstract.Formulas`). Proofs are `sorry` except where marked
**[proved]**. Source: R/01 (a), (c), (e); SECURITY-SPEC §3, §5, §7.1.

## 1. What the verifier computes

`Reference.verify` (`Midfall/Reference/Verdict.lean:88`) runs `prepare` on one proof, then
checks that no byte is left (`assertEmpty`) and checks the pairing (`DualMSM.check`,
`Exec/Kzg/Msm.lean:265`). The schedule of reads and squeezes is R/01 a.2. The per-row
functions are listed in R/01 e.1 (M0 to M9e).

## 2. The predicate at stake

`Abs.Accepts E F vk τ ch inst pr V`: the parsed proof `pr`, the chain's challenges `ch` and the
run's values `V` satisfy one field per row M2 to M9e. That covers the Lagrange values, the
identities, the linearisation, the claims, the grouping, `f(x3)`, the final batch and the
pairing equation `τ·pi = Cfin + x3·pi − v·g₁`. The verifier's own failure points on proof data
are fields: the grouping, `x3` not an opening point, and, inside `identities`, the LogUp
denominator.

## 3. Statements (copied from the compiled files)

All are **[compiled]**.

| Lean name | File | Mark |
|---|---|---|
| `Challenges`, `EnvOk`, `SrsOf` | Core (`Core/Challenges.lean`, `Core/Key.lean`) | Core's since phase 1 (2026-12-27) |
| `KeyShape` (stand-in, kept: Core's is stronger), `KeyShape.ofCore` | `Local.lean` | compiled; `ofCore` **[proved]**; `SrsOf` example proved |
| `rounds`, `blocks`, `chainDigests`, `chainQueries`, `queriesOf`, `Abs.challenges` | `Chain.lean` | definitions |
| `squeezes_congr`, `chainDigests_congr` | `Chain.lean` | **[proved]** |
| `challenge_eq` (M1) | `Chain.lean` | compiled |
| `verify_congr_of_queries` | `Chain.lean` | compiled |
| `blocks_injective` (with `blocks_go_cons`, `blocks_go_inj`, `rounds_sum`, `rounds_ne_nil`, `foldl_frToInputBE`, `bytes_cancel_left`) | `Chain.lean` | **[proved]** |
| `Abs.Proof`, `Abs.parse`, `Abs.Values`, `Abs.Accepts`, `Abs.AcceptsZS` | `Accepts.lean` | definitions |
| `verify_iff_scheduled` (M0) | `Refinement.lean` | **[proved]** |
| `pairing_iff` (M9e, with `finrank_G₁_eq_one`, `ofMul_g₁_ne_zero`, `pairing_left_eq_zero`) | `Refinement.lean` | **[proved]** |
| `verify_refines_abs` (T1, the → direction) | `Refinement.lean` | compiled |
| `lagrangeOf`, `instanceEvalsOf`, `splitEvals`, `fixedEvalsOf`, `evalE`, `gateValues`, `permValues`, `lookupValues`, `lookupDenominators`, `trashValues`, `identitiesOf` (own M2 to M6, draft) | `Formulas.lean` | definitions, tested (§8), not wired in |

```lean
theorem verify_iff_scheduled (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (hE : EnvOk E F) (hF : PointSetsFixed vk F) (inst : Array (Fr p)) (π : Bytes) :
    verify (Gₜ := Gₜ) E H F params vk inst π = .ok () ↔
      ∃ ms : List (Msg (Fr p) G₁), π = msgsWire E ms ∧ ms.map Msg.slot = schedule vk F ∧
        verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok ()

theorem pairing_iff (τ : Fr p) (params : ParamsVerifierKZG G₁ G₂) (hs : SrsOf (G₁ := G₁) τ params)
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) :
    DualMSM.check g params = true ↔ gsmul τ g.left.eval = g.right.eval

theorem verify_refines_abs (E) (H) (F) (params) (vk) (τ : Fr p)
    (hE : EnvOk E F) (hk : KeyShape vk F) (hs : SrsOf (G₁ := G₁) τ params)
    (inst : Array (Fr p)) (π : Bytes) (hni : inst.size < 2 ^ 31) :
    verify (Gₜ := Gₜ) E H F params vk inst π = .ok () →
      ∃ ms, π = msgsWire E ms ∧ ms.map Msg.slot = schedule vk F ∧
        ∃ V : Abs.Values (Fr p) G₁,
          Abs.Accepts E F vk τ (Abs.challenges H E F vk inst ms) inst (Abs.parse vk F ms) V
```

The other statements are in `Chain.lean`: congruence of the chain, `challenge_eq`,
`verify_congr_of_queries` and `blocks_injective`.

### Changes from the SPEC sketch, and why

1. **T1 is stated as an implication, not an equivalence.** The `identities` field (M3 to M6) is
   still a stand-in. It uses the Reference's pure `partiallyEvaluateIdentities` on evaluation
   records that are existentially quantified and not yet tied to `pr.evals`. With that field the
   converse would be false, so it is not stated. Open item 1.
2. **Rows M2 and M3 to M6 reuse pure Reference helpers** (`lagrangeTriple`,
   `partiallyEvaluateIdentities`). This goes against SPEC V4, and it is marked [stand-in] in the
   file. They should be replaced by formulas of our own (R/01 e.1 gives them), together with the
   work of layers B to D.
3. **Value rows are fields of a run record `V`**, which T1 quantifies existentially. A `Prop`
   structure cannot hold data, so the record is separate.
4. `KeyShape` is a local stand-in. It is the generic part of `TraceKey`, plus `PointSetsFixed`,
   `CountsAgree` and computable blinding factors. Phase 1 kept it: Core's `KeyShape` is all of
   `TraceKey` (it adds `rotations`, `instances`, `rows`, `selectors`, `evals`, `plan`) and
   bounds the blinding factors (`b + 1 < n`), so it is a stronger predicate, not a renaming.
   `KeyShape.ofCore` turns Core's into this one, so `KeyOf.shape` feeds T1. **Risk:** the
   stand-in lacks `TraceKey.rows` (`n = 2^k`, so `n ≥ 1`). The run computes `xn = x^(n−1)·x`,
   which is `x^n` only for `n ≥ 1`, while `Abs.Accepts` writes `ch.x ^ vk.n`. For a key with
   `n = 0` the two differ; whether such a key can make the verifier accept was not checked. If
   it can, T1 needs `rows`, and switching T1 to Core's `KeyShape` (a statement change) is the
   simplest repair.
5. Phase 1 changed `Challenges.user` from a `List` to Core's `Array`. So `Abs.challenges` no
   longer converts the scattered array to a list, `Abs.Accepts.identities` passes `ch.user` for
   `ch.user.toArray`, and `challenge_eq` compares `tr.challenges.toList = ch.user.toList`. The
   freeze check does not see the last change: it cuts a theorem at its first `:=`, which in
   `challenge_eq` is inside `let ch := …`, so the conclusion of `challenge_eq` is not frozen.

## 4. Proof in prose (sketches; no error terms: T1 is exact and holds for every hash)

* **M0 [proved].** (→) `verify_iff_msgs` gives `ms` with `readMsgs = some ms`. Then
  `msgsWire_eq_of_readMsgs` gives `π = msgsWire E ms`, and `schedRead_schedule` gives the kinds.
  (←) `prepareMsgs_of_verifyMsgs_ok` gives the run, and `schedWire_schedule` gives
  `readMsgs (msgsWire E ms) = some ms`.
* **M1 `challenge_eq`.** Walk `parseTrace`/`readAlgebra` with `Follows`/`SameSponge`
  (`parseTrace_follows'`, `readAlgebra_follows'`), and the opening with `openT` and
  `truncate_eq_cutX3`. By induction on `rounds`, the sponge state equals the chain state.
* **`verify_congr_of_queries`.** The only read of the hash is `Transcript.squeeze`
  (`Exec/Transcript.lean:158`). Instrument it, and walk `prepare` in the style of `pres_prepare`.
  **Not done (2026-12-27), and why.** The walk shows only that the run reads `H` at its own
  squeeze inputs. Equating those inputs with the closed-form `queriesOf H … ms` is the content
  of M1 (`challenge_eq`) extended to the opening phases (`x1` to `x4`). So the proof needs that
  walk first. A route: a hash-local predicate `Loc S m` (the run of `m` from `t` is unchanged
  when the hash changes off `S t`), with the same combinators as `Pres` (`bind`, `mapM`,
  `foldlM`, `forIn`, `squeeze`, `read`), then `S prepare (init H (msgsWire E ms)) ⊆ queriesOf`
  from the M1 walk.
* **`blocks_injective` [proved].** Each block is a contract encoding: `blocks_go_cons` rewrites a
  round's bytes as `encodeContractProof` of its messages. The public inputs in the head are the
  encoding of the scalar messages `.fr v` (`foldl_frToInputBE`). With `inst.size` fixed, the
  first three parts of the head cancel (`bytes_cancel_left`), and `encodeContractProof_inj`
  (`Spec/Exclusions.lean`: fixed widths per slot, `natToBytesBE_32_inj`, `ofEip_toEip`) inverts
  the rest. `blocks_go_inj` does the other rounds by induction. `rounds_sum` shows that the
  rounds absorb exactly `(schedule vk F).length` messages, so none is left out.
* **`chainDigests_congr` [proved].** Induction on the rounds, with `squeezes_congr` (induction
  on the squeezes) for one round.
* **M2 to M8.** `prepareMsgs_ok_iff` splits the run. Then `linearize_ok`, `linCom_ok`,
  `collect_ok` and `linearizeVia_queries` (Stages/QuotientV, Schedule/Queries).
* **M9a to M9d.** `groups_ok`, `buildQ_ok`, `fEval_sem`/`interp_eval`, `vCalc_ok`,
  `finalCom_ok`, `dual_eval` (Stages/OpeningRef*, OpeningMsm). These are at `Fr r` today
  (route A), and need a `p`-generic restatement (route B).
* **M9e `pairing_iff` [proved].** `dualMSM_check_iff` and `rustPairingCheck_iff_spec` (with
  `n_g2 = g₂⁻¹` from `ofParams`) give `e(L, τ·g₂) = e(R, g₂)`. Bilinearity moves `τ` to the left.
  `pairing_left_eq_zero` makes `X ↦ e(X, g₂)` injective. It writes `X = c·g₁`, since a group of
  order `p` has dimension 1 over `ZMod p` (`finrank_G₁_eq_one`). Then `c = 0` because
  `e(g₁, g₂) ≠ 0` (`hNonDeg`).

Route A (reuse the V-group typed models at `Fr r`, with generator hypotheses) against route B
(`p`-generic, plan-free): R/01 e.2 recommends B for M1 to M8 and A as a guide for M9. The
statements of `OpeningRef*` and `QuotientV/` were not re-read for this crude pass.

## 5. Lean sketch

The proof of M0 is in the file (17 lines). The other proofs follow the bullet list of §4. Every
lemma named there exists in the main package at `41295e8a`; R/01 (c) and (e.1) give their
places. For this crude pass they were not re-checked with `#check`, except the four that the M0
proof uses.

## 6. What the statements need

| Hypothesis | Why (one-line counterexample when dropped) |
|---|---|
| `EnvOk.codec` | Without a canonical encoding, `readMsgs` need not re-serialise to `π` (`fold_lemma_refutesNonRoundtrip`). |
| `EnvOk.small` | With `p > 2^256` two scalars can share a 32-byte encoding (`schedWire_schedule`). |
| `EnvOk.dummy` | Dummy queries add reads, so the schedule changes. |
| `EnvOk.committed` | Without it there is no committed column and `numInstanceColumns = 1`, so a different protocol. |
| `KeyShape.pointSets` | At `x = 0` the number of point sets can drop, and the kinds of `ms` then depend on `H`. |
| `KeyShape` (other fields) | Each excludes a key-only panic or hole (D8, D10, D15). |
| `SrsOf` | With arbitrary `params`, `sG2Prepared = nG2Prepared = 1` accepts everything (D5). |
| `inst.size < 2^31` | The `i32` window is empty and the run panics (D9). |

The key digest `vk.transcriptRepr` is unconstrained: it is a constant prefix of the head.

## 7. Vacuity

* M0 is an equivalence, proved, with only codec and schedule hypotheses. On the toy run of P2
  (`security-prototypes/toy-accept/Gate.lean`) every hypothesis holds and `verifyMsgs` returns
  `ok`. So the right side is inhabited.
* T1: its hypotheses hold on the same toy run (P2 §2). Not yet checked in Lean.
* Bounds: none (exact statements).

## Work breakdown

| Item | Lean lines | Difficulty | Depends on | Risk |
|---|---|---|---|---|
| Replace `Local.lean` by Core | 30 | easy | Core `Key`, `Challenges` | **done 2026-12-27** (`KeyShape` kept, see §3 change 4) |
| `chainDigests_congr` | 30 | easy | — | **done 2026-12-27** |
| `challenge_eq` (M1) | 400 | medium | `parseTrace_follows'`, `readAlgebra_follows'`, `openT` | medium: `Abs.challenges` was not tested against the run; test on the P2 toy with `#guard` first |
| `verify_congr_of_queries` | 300 + the M1 walk | medium | instrumented squeeze, `Pres` style walk, `challenge_eq` extended to `x1`–`x4` | medium: open, see §4 |
| `blocks_injective` | 250 | medium | `frWord_inj`, `ofEip_toEip`, `schedule` widths | **done 2026-12-27** (110 lines, via `encodeContractProof_inj`) |
| Own formulas for M2 to M6, tied to `pr.evals` (open item 1) | 600 | medium | R/01 e.1; layers B to D | **drafted 2026-12-27** (`Formulas.lean`, §8): equal to the Reference on 8 toy runs; swap into `Abs.Accepts` and prove the rows still open |
| M7, M8 lemmas | 300 | medium | `linCom_ok`, `collect_ok`, `linearizeVia_queries` | medium |
| M9a to M9d lemmas, `p`-generic | 700 | hard | `OpeningRef*` (at `Fr r`) | medium: route choice |
| `pairing_iff` (M9e) | 60 | easy | `dualMSM_check_iff` | **done 2026-12-27** |
| T1 converse (the equivalence) | 300 | medium | all of the above | medium |
| Zero-safe variant `Abs.AcceptsZS` with zero-safe partials | 150 | medium | `ZeroSafe.lean` | low |

## 8. Own formulas for M2 to M6: draft and test (2026-12-27)

`Abstract/Formulas.lean` writes rows M2 to M6 as functions of the parsed proof's evaluations
(`(Abs.parse vk F ms).evals`), the challenges (`Abs.challenges`), the public inputs and the key.
It calls no verifier function on proof data. It reuses only key-shape helpers: blinding factors,
`chunkByDegree`, `hasSimpleSelectorCol`, `getAnyQueryIndex`, and the counts of `Spec/Schedule`.

* **M2.** `lag d x r = ω^r·(x^n − 1)·w/(x − ω^r)`, with `ω^r` from the record's `omega` or
  `omegaInv`, `w` its barycentric weight, and 0 at `x = ω^r` (D13). `lagrangeOf` gives
  `l_last = L_{−(bf+1)}`, `l_blind = Σ_{j=1}^{bf} L_{−j}` and `l_0 = L_0`. `instanceEvalsOf`
  gives a public-input query at rotation `ρ` the value `Σ_j inst[j]·L_{j−ρ}(x)`; a
  committed-column query takes the next evaluation read.
* **M3.** `evalE` is an expression evaluator of our own, with `none` where the verifier
  panics. `fixedEvalsOf` gives a simple-selector query the value 1, read by query (it equals the
  verifier's back-fill under `CountsAgree`). A gate's tag is its first simple selector.
* **M4.** The permutation formulas of R/01 e.1, with the verifier's truncations: the chunk count
  is `min(k, ⌈cols/L⌉, ⌈σ/L⌉)`, and the left product zips columns with σ.
* **M5.** The LogUp formulas, with the helper identity written as
  `h·Π_j f_j − Σ_j Π_{k≠j} f_k`, with no inverse. It equals the verifier's `product·f_j⁻¹` when
  every `f_j ≠ 0`. `lookupDenominators` lists the `f_j` for the non-zero field that
  `Abs.Accepts` will need (the verifier panics at `logup.rs:460`).
* **M6.** `Σ_i c^{m−1−i}·e_i − (1 − q)·T(x)`.
* `identitiesOf` puts them in the verifier's order, gates tagged and the rest untagged.

**Test.** A scratch file, since deleted, ran `#eval` on each run. It compared `Abs.challenges`
with the run's `tr.challenges`, `θ`, `β`, `γ`, `trash`, `y` and `alg.x` (from `runUpToAlgebra`
on `msgsWire E ms`). It compared `alg.xn` with `x^n`, `lagrangeOf` with `lagrangeTriple`, the
instance, advice and fixed arrays with `alg`'s, and `identitiesOf` with
`partiallyEvaluateIdentities` on `alg`'s arrays, as `linearize` calls it. All were equal, value
by value, on eight runs:

| Run | Identities |
|---|---|
| `Witness/GateLit`: `vkLit`, `msgsLit` (the gate-only toy, `p = 7681`) | 1, equal |
| same key, `msgsBadEval` (a wrong `a(x)`) | 1, equal |
| `Witness/Full`: gate, copy constraint, lookup and trash (`msgsOf true true true`) | 10, equal |
| copy constraint only; lookup only; trash only | 6, 4, 2, equal |
| all four, with a wrong witness on row 2 (`third := 7`) | 10, equal |
| the gate-only key with column 0 marked a simple selector, the gate tagged by it, `q(x)` dropped from the messages | 1, equal, tag `some 0` |

What the test does not cover: user challenges (no toy has one), committed-instance queries, a
LogUp denominator equal to zero (the formula then has a value where the verifier panics, by
design), and keys outside the toys' shape. The challenges `x1` to `x4` were not compared. The
equality is evidence, not a proof. **Not swapped in:** `Abs.Accepts` is unchanged. Swapping
would replace `lagrange` by `V.tri = lagrangeOf vk.domain bf ch.x` and `identities` by
`identitiesOf E.delta vk F inst ch pr.evals = some V.ids.toList`, plus a field saying that every
entry of `lookupDenominators` is non-zero. That is a statement change for the main session.
