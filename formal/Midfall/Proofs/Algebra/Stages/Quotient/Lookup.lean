import Midfall.Proofs.Algebra.Stages.Quotient.LookupChunk
import Midfall.Proofs.Algebra.Stages.Quotient.LookupEnds

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.Lookup: one lookup

## Purpose
The block of one lookup argument adds the identities of this lookup, in the Reference's order. With
`lkRels` and `lk_sizes` it gives the whole lookup body (`lookups_adds`, `Block.lean`). Layer:
algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `lkChunks_adds`: the blocks of the chunks add the chunks' identities.
* `lookup_adds`: **the block of one lookup adds its identities.**

## Proof strategy
The chunks by induction, together with their plans, their helpers' words and their helpers'
evaluations; then the three parts in a row (`AddsBetween.append`). Every part keeps the variables of
the body, so the braces around them forget nothing.

## Assumptions
None.

## Not covered
The parts themselves: `LookupChunk.lean`, `LookupEnds.lean`.

## References
`Midfall/Ir/Blocks/Quotient/Lookup.lean` (`lookupPC`); Rust `src/lowering/quotient.rs:1577-1751` of
`proofs/solidity-verifier`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan QuotientBlock)
open Midfall.Gen.Quotient hiding gateIds
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

section Lookup
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan}
  {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock} {D : QSteps} {rd : Reads (Fr r) G}
  {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- The plan of the generated bodies. -/
local notation "natP" => Midfall.Gen.Quotient.QuotientMap.toNativePlan (Plan.quotientMap p)

/-- **The chunks of a lookup add their identities**, in order.

    In words: `cas` are chunks of the key and `cs` their plans; `ws` are the words of the helpers
    and `hs` their evaluations. Then the blocks of the pairs `(cs, ws)` add the identities of the
    pairs `(cas, hs)`. Both sides pair with `zip`; the lists of helpers have the same length, so
    both stop at the same place. -/
theorem lkChunks_adds (S : QSetting C p vk Q D) {V0 : Vars}
    (hr : look V0 "r" = some rW) (hy : look V0 "y" = some (wd rd.y)) {M : Nat}
    (hM : 3 * M ≤ Q.cfg.nstack) {cas : List (Array (Array (Expression (Fr r))))}
    {cs : List (List (List NExpr))} (hc : List.Forall₂ (fun ca c =>
      ca.toList.mapM (lowerAll vk.cs p.qWords) = .ok c) cas cs) :
    ∀ (ws : List EvalWord) (hs : List (Fr r)), ws.length = hs.length →
    (∀ σ, inputs σ → ws.map (wordOf p σ) = hs.map wd) →
    (∀ c ∈ cs, c ≠ []) → (∀ c ∈ cs, c.length ≤ M) →
    HelpersIn C ((cs.zip ws).map fun c => lkChunkPC natP M c.1 c.2) →
    AddsBetween Q.cfg (fun k => stackPW (3 * M) k ∨ numerW k) inputs (fun _ => True) rd.y
      (onMain ((cas.zip hs).map fun c => c.2 * (densT vals c.1).prod - othersSum (densT vals c.1)))
      (· = lkHead natP M vals ++ V0) (· = lkHead natP M vals ++ V0)
      (semL C env ω (toACodeL ((cs.zip ws).map fun c => lkChunkPC natP M c.1 c.2))) := by
  have nil : AddsBetween Q.cfg (fun k => stackPW (3 * M) k ∨ numerW k) inputs (fun _ => True) rd.y
      (onMain []) (· = lkHead natP M vals ++ V0) (· = lkHead natP M vals ++ V0)
      (semL C env ω (toACodeL [])) :=
    fun a V σ hV _ ha => ⟨V, σ, rfl, hV, trivial, ha, fun _ _ => rfl⟩
  induction hc with
  | nil => intro ws hs _ _ _ _ _; simpa using nil
  | @cons ca c cas cs h1 h2 ih =>
    rintro (_ | ⟨w, ws⟩) (_ | ⟨h, hs⟩) hl hw hne hM' hh
    · simpa using nil
    · simp at hl
    · simp at hl
    · obtain ⟨n1, n2⟩ := List.forall_mem_cons.1 hne
      obtain ⟨m1, m2⟩ := List.forall_mem_cons.1 hM'
      have a1 := lkChunk_adds (env := env) (ω := ω) S hr hy hM h1 n1 m1
        (fun σ hi => (List.cons.inj (hw σ hi)).1) (hh.single (List.mem_cons_self ..))
      have a2 := ih ws hs (by simpa using hl) (fun σ hi => (List.cons.inj (hw σ hi)).2) n2 m2
        (HelpersIn.right (a := [_]) hh)
      have a3 := (a1.append a2 (quotIn_scratch _) fun _ hi _ => hi).mono
        (fun _ hk => hk.elim id id) (fun _ hV => hV) (fun _ hV => hV) fun _ hσ => hσ
      rw [← semL_seqM] at a3
      exact a3

/-- **The block of one lookup adds its identities**, in the Reference's order.

    In words: for a planned lookup `l` that is the lookup `la` of the key with the evaluations `ev`,
    the block adds the identities `lookupVals`: the boundary, one for each chunk, the step of the
    running sum. It ends with the variables it started with, and changes only the three tables and
    the main accumulator.

    Hypotheses: `hr`, `hy`: `r` is the modulus and `y` the challenge; `hM`, `hs`: the tables have
    room for every chunk; `hl`: the relation of `lkRels`; `hh`: the helpers that the lines call are
    declared. `lk_sizes` gives `hs` and `hh`.

    What it does not say: that these values are the Reference's. They are when no factor is 0
    (`lookup_ok`, `Stages/QuotientV/Lookup.lean`).

    Used by `lookups_adds` (`Block.lean`). -/
theorem lookup_adds (S : QSetting C p vk Q D) {V0 : Vars}
    (hr : look V0 "r" = some rW) (hy : look V0 "y" = some (wd rd.y)) {M : Nat}
    (hM : 3 * M ≤ Q.cfg.nstack) {l : LookupPlan} {la : LogupChunkedArgument (Fr r)}
    {ev : Logup.Evals (Fr r)} (hl : ∀ σ, inputs σ → LkRel p vk.cs l la ev σ)
    (hs : ∀ c ∈ l.chunks, c.length ≤ M)
    (hh : ∀ f ∈ Midfall.Gen.Quotient.helpersOf [lookupPC natP M l],
      C.F.lookup f.name = some (PFn.sig f).2) :
    AddsBetween Q.cfg (fun k => stackPW (3 * M) k ∨ numerW k) inputs (fun _ => True) rd.y
      (onMain (lookupVals vals ev la))
      (· = lkHead natP M vals ++ V0) (· = lkHead natP M vals ++ V0)
      (semL C env ω (toACodeL [lookupPC natP M l])) := by
  -- Strategy: the three parts in a row, then the braces. The plan's relation holds in every store
  -- with the inputs; its part about the plan alone is taken from the store at hand.
  intro a V σ hV hi ha
  have L := hl σ hi
  have hh := HelpersIn.block hh
  obtain ⟨b1, b3⟩ := lkEnds_adds (env := env) (ω := ω) S hr hy (M := M) hl
    (hh.single (by simp))
  have b2 := lkChunks_adds (env := env) (ω := ω) S hr hy hM (mapM_ok L.chunks) l.hs
    ev.helperEvals.toList (by simpa using congrArg List.length L.hs) (fun τ h => (hl τ h).hs)
    L.nonempty hs (HelpersIn.right (a := [_]) (HelpersIn.left (b := [_]) hh))
  have hst := quotIn_scratch (p := p) (rd := rd) (lg := lg) (3 * M)
  have w1 : ∀ k, numerW k → stackPW (3 * M) k ∨ numerW k := fun _ => .inr
  have b := ((b1.mono w1 (fun _ h => h) (fun _ h => h) fun _ h => h).append
    (b2.append (b3.mono w1 (fun _ h => h) (fun _ h => h) fun _ h => h) hst fun _ h _ => h) hst
      fun _ h _ => h) a V σ hV hi ha
  obtain ⟨V', σ', e, h1, -, h2, h3⟩ := b
  refine ⟨V', σ', ?_, h1, trivial, ?_, fun k hk => h3 k fun h => hk ?_⟩
  · have e1 : toACodeL [lookupPC natP M l] = [.block (toACodeL [lkBoundaryPC natP l] ++
        (toACodeL ((l.chunks.zip l.hs).map fun c => lkChunkPC natP M c.1 c.2) ++
          toACodeL [lkAccPC natP l]))] := by
      rw [← toACodeL_append, ← toACodeL_append]; rfl
    rw [e1, semL_single, ACode.sem, semL_seqM, semL_seqM, e, h1, hV]
    simp [blockRes, restoreV]
  · have e2 : ∀ x y z : List (Fr r), onMain (x ++ y ++ z) = onMain x ++ (onMain y ++ onMain z) :=
      fun x y z => by simp [onMain]
    rw [lookupVals, e2]
    exact h2
  · tauto

end Lookup

end Midfall.Proofs.Algebra.Stages
