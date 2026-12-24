# A. Abstract verifier and refinement (T1) — crude skeleton

Status: crude skeleton (2026-12-24), written under a 20-minute limit set by the user. Files:
`formal/security/MidfallSecurity/Abstract/{Local,Chain,Accepts,Refinement}.lean`. All four build
with `lake build MidfallSecurity.Abstract.Refinement`. Proofs are `sorry` except where marked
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
| `Challenges`, `EnvOk`, `SrsOf`, `KeyShape` (stand-ins for Core) | `Local.lean` | compiled; `SrsOf` example proved |
| `rounds`, `blocks`, `chainDigests`, `chainQueries`, `queriesOf`, `Abs.challenges` | `Chain.lean` | definitions |
| `chainDigests_congr` | `Chain.lean` | compiled |
| `challenge_eq` (M1) | `Chain.lean` | compiled |
| `verify_congr_of_queries` | `Chain.lean` | compiled |
| `blocks_injective` | `Chain.lean` | compiled |
| `Abs.Proof`, `Abs.parse`, `Abs.Values`, `Abs.Accepts`, `Abs.AcceptsZS` | `Accepts.lean` | definitions |
| `verify_iff_scheduled` (M0) | `Refinement.lean` | **[proved]** |
| `pairing_iff` (M9e) | `Refinement.lean` | compiled |
| `verify_refines_abs` (T1, the → direction) | `Refinement.lean` | compiled |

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
   `CountsAgree` and computable blinding factors.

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
* **`blocks_injective`.** The widths are fixed per round by `schedule`. Use
  `natToBytesBE_32_inj` / `frWord_inj` (which needs `p ≤ 2^256`), `ofEip_toEip`, and the head
  once `inst.size` is known.
* **M2 to M8.** `prepareMsgs_ok_iff` splits the run. Then `linearize_ok`, `linCom_ok`,
  `collect_ok` and `linearizeVia_queries` (Stages/QuotientV, Schedule/Queries).
* **M9a to M9d.** `groups_ok`, `buildQ_ok`, `fEval_sem`/`interp_eval`, `vCalc_ok`,
  `finalCom_ok`, `dual_eval` (Stages/OpeningRef*, OpeningMsm). These are at `Fr r` today
  (route A), and need a `p`-generic restatement (route B).
* **M9e `pairing_iff`.** Unfold `check` and `ofParams`. Then `e(L, τg₂)·e(R, g₂⁻¹) = 1` iff
  `e(τL − R, g₂) = 0` iff `τL = R`, by `hNonDeg` and prime order (`dualMSM_check_iff`,
  `rustEq_iff`).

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
| Replace `Local.lean` by Core | 30 | easy | Core `Key`, `Challenges` | low |
| `chainDigests_congr` | 30 | easy | — | low |
| `challenge_eq` (M1) | 400 | medium | `parseTrace_follows'`, `readAlgebra_follows'`, `openT` | medium: `Abs.challenges` was not tested against the run; test on the P2 toy with `#guard` first |
| `verify_congr_of_queries` | 300 | medium | instrumented squeeze, `Pres` style walk | low |
| `blocks_injective` | 250 | medium | `frWord_inj`, `ofEip_toEip`, `schedule` widths | low |
| Own formulas for M2 to M6, tied to `pr.evals` (open item 1) | 600 | medium | R/01 e.1; layers B to D | **high: a wrong formula makes T1 false**; test against `partiallyEvaluateIdentities` on toys |
| M7, M8 lemmas | 300 | medium | `linCom_ok`, `collect_ok`, `linearizeVia_queries` | medium |
| M9a to M9d lemmas, `p`-generic | 700 | hard | `OpeningRef*` (at `Fr r`) | medium: route choice |
| `pairing_iff` (M9e) | 60 | easy | `dualMSM_check_iff` | low |
| T1 converse (the equivalence) | 300 | medium | all of the above | medium |
| Zero-safe variant `Abs.AcceptsZS` with zero-safe partials | 150 | medium | `ZeroSafe.lean` | low |
