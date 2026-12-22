import Midfall.Ir.World
import Midfall.Proofs.Yul.Run

/-!
# Midfall.Proofs.Yul.World: the two worlds the soundness theorem is stated in

## Purpose
The external side of the lowering proofs: how what a precompile call may answer in the Yul
semantics (the call relations of `Midfall.Ir.World`) is tied to the oracle the meaning receives
(one answer function per call site), and the two worlds the soundness theorem is instantiated in.

## Main definitions
* `MF`: the dialect of the may-fail world.
* `World`: a call relation, a gas oracle, the oracles admissible in it, and the two facts that link
  them (every permitted response is explained by changing an admissible oracle at one site; an
  admissible oracle's answer is permitted).
* `Keep lo hi ω ω'`: `ω'` agrees with `ω` outside the sites `[lo, hi)`.
* `World.ordinaryG P G hG`: the ordinary world at any live gas oracle; `World.ordinary P gf`
  (gas a function of the state) and `World.ordinaryAny P` (gas any word) are its instances.
* `World.mayFail P`: the may-fail world.

## Main statements
* `Keep.refl`, `Keep.trans`, `Keep.widen`: the site-interval algebra.

## Proof strategy
Unfolding; the two instances pick the oracle that answers the given response.

## Assumptions
What the vendored semantics does at a call (checked against the EVM in round 2): failure gives flag
0, empty return data, memory and world unchanged; success gives flag 1, return data `out`, and the
first `min outSize |out|` bytes of the output area are `out`'s. The 63/64 gas rule is not modelled
(a caller running out of gas reverts, which never returns).

## References
SPEC §2.2 (`mayFail`), §3.3 (sites, `failure_monotone`), §5.6 (the two worlds). Transcribed from
prototype round 4a, `Proto/Code/World.lean`. The call relations themselves are in
`Midfall.Ir.World`, so that the statements can name them without importing this file.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Yul
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir

/-- The Yul dialect of the may-fail world: calls by `mayFail P`, `gas()` any word. -/
abbrev MF (P : Precompiles) : Dialect := Bridge.Dialect (mayFail P) ExternalGas.any

/-- `ω'` agrees with `ω` at every site outside `[lo, hi)`. -/
def Keep (lo hi : Nat) (ω ω' : Oracle) : Prop := ∀ s, (s < lo ∨ hi ≤ s) → ω' s = ω s

/-- `Keep` is reflexive. -/
theorem Keep.refl (lo hi : Nat) (ω : Oracle) : Keep lo hi ω ω := fun _ _ => rfl

/-- Two consecutive site intervals compose. -/
theorem Keep.trans {lo mid hi : Nat} {ω ω1 ω2 : Oracle} (h1 : Keep lo mid ω ω1)
    (h2 : Keep mid hi ω1 ω2) (hl : lo ≤ mid) (hh : mid ≤ hi) : Keep lo hi ω ω2 := by
  intro s hs
  rw [h2 s (by omega), h1 s (by omega)]

/-- A smaller interval may be widened. -/
theorem Keep.widen {lo hi lo' hi' : Nat} {ω ω' : Oracle} (h : Keep lo hi ω ω') (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi') : Keep lo' hi' ω ω' := fun s hs => h s (by omega)

/-- **A world**: the call relation and gas oracle of a dialect, the oracles that are admissible in
    it, and the two links between them. -/
structure World where
  /-- The call relation. -/
  calls : ExternalCalls
  /-- The gas oracle. -/
  gas : ExternalGas
  /-- The admissible oracles. -/
  Adm : Oracle → Prop
  /-- Every permitted response at site `s` is the answer of an admissible oracle that differs from a
      given admissible one at `s` only. -/
  resp : ∀ ω, Adm ω → ∀ s req st r, calls.Call req st r →
    ∃ ω', Adm ω' ∧ (∀ t, t ≠ s → ω' t = ω t) ∧ r = responseOf (ω' s req.target req.input) st
  /-- An admissible oracle's answer is permitted. -/
  live : ∀ ω, Adm ω → ∀ s req st, calls.Call req st (responseOf (ω s req.target req.input) st)
  /-- `gas()` has an answer in every state. -/
  gasLive : ∀ st, ∃ w, gas.Gas st w

/-- **The ordinary world at a gas oracle `G`**: calls are exactly `P`; `gas()` reports what `G`
    allows, which must be some word in every state (`hG`); the only admissible oracle is
    `Oracle.ordinary P`.

    Why the gas oracle does not matter: the checked code reads `gas()` only as the first argument
    of `staticcall` (`CallIO.scYul`), which the vendored semantics passes to the call relation as
    the request's `gas` field, and `ordinaryCalls` does not read that field. So no fact of the
    soundness proofs depends on `G` beyond `hG`. -/
def World.ordinaryG (P : Precompiles) (G : ExternalGas) (hG : ∀ st, ∃ w, G.Gas st w) : World where
  calls := ordinaryCalls P
  gas := G
  Adm ω := ω = Oracle.ordinary P
  resp ω hω s req st r h := ⟨ω, hω, fun _ _ => rfl, by subst hω; exact (Option.some.inj h).symm⟩
  live ω hω s req st := by subst hω; rfl
  gasLive := hG

/-- **The ordinary world**: calls are exactly `P`, gas is the function `gf`; the only admissible
    oracle is `Oracle.ordinary P`. -/
def World.ordinary (P : Precompiles) (gf : EvmState → U256) : World :=
  World.ordinaryG P (ExternalGas.ofFun gf) fun st => ⟨gf st, rfl⟩

/-- **The ordinary world with any gas report**: calls are exactly `P`, `gas()` may report any word
    (`ExternalGas.any`), as in `Midfall.Spec.Contract.Accepts`. -/
def World.ordinaryAny (P : Precompiles) : World :=
  World.ordinaryG P ExternalGas.any fun _ => ⟨0, trivial⟩

/-- The chosen oracle with site `s` set to fail (`b = true`) or to answer as `P`. -/
theorem chosen_update (P : Precompiles) (c : Nat → Bool) (s : Nat) (b : Bool) :
    (∀ t, t ≠ s → Oracle.chosen P (fun t => if t = s then b else c t) t = Oracle.chosen P c t) ∧
    Oracle.chosen P (fun t => if t = s then b else c t) s = if b then (fun _ _ => none) else P := by
  refine ⟨fun t ht => ?_, ?_⟩
  · simp [Oracle.chosen, ht]
  · simp [Oracle.chosen]

/-- **The may-fail world**: calls by `mayFail P`, `gas()` any word; the admissible oracles are
    `Oracle.chosen P c` for every choice `c` of failing sites. -/
def World.mayFail (P : Precompiles) : World where
  calls := Midfall.Ir.mayFail P
  gas := ExternalGas.any
  Adm ω := ∃ c, ω = Oracle.chosen P c
  resp ω hω s req st r h := by
    obtain ⟨c, rfl⟩ := hω
    rcases h with rfl | rfl
    · refine ⟨_, ⟨_, rfl⟩, (chosen_update P c s true).1, ?_⟩
      rw [(chosen_update P c s true).2]; rfl
    · refine ⟨_, ⟨_, rfl⟩, (chosen_update P c s false).1, ?_⟩
      rw [(chosen_update P c s false).2]; rfl
  live ω hω s req st := by
    obtain ⟨c, rfl⟩ := hω
    simp only [Oracle.chosen]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  gasLive _ := ⟨0, trivial⟩

/-- The may-fail world's dialect is round 2's `MF P`. -/
theorem World.mayFail_dialect (P : Precompiles) :
    Bridge.Dialect (World.mayFail P).calls (World.mayFail P).gas = MF P := rfl

end Midfall.Proofs.Yul
