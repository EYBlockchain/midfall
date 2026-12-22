import Proto.Engine.Bridge
import Proto.Engine.Triple
import Proto.Code.Bytes

/-!
# Proto.Code.World: precompiles, oracles by site, and worlds

## Purpose
The external side of the merged code type: what a precompile call may answer, how the meaning
receives the answers (an oracle indexed by call site), and the two worlds the soundness theorem
is instantiated in. Round 2's definitions (`Proto.Call.World`) are reused verbatim where they
exist (`Precompiles`, `failedResponse`, `responseOf`, `mayFail`, `MF`, `Oracle.ordinary`,
`Oracle.chosen`); the site is now a plain number (round 2's `Site = Nat × Nat` carried a loop
index, which the per-iteration annotation of the code type makes unnecessary). Round 2's
demonic WP transformer `Bmf` is not needed: the code type reasons on the big-step judgement.

## Main definitions
* `Precompiles`, `Oracle`, `Oracle.ordinary`, `Oracle.chosen`.
* `failedResponse`, `responseOf`, `mayFail`, `MF`.
* `World`: a call relation, a gas oracle, the oracles admissible in it, and the two facts that
  link them (every permitted response is explained by changing an admissible oracle at one
  site; an admissible oracle's answer is permitted).
* `Keep lo hi ω ω'`: `ω'` agrees with `ω` outside the sites `[lo, hi)`.
* `World.ordinary P gf`, `World.mayFail P`: the two instances.

## Main statements
* `Keep.refl`, `Keep.trans`, `Keep.widen`: the site-interval algebra.

## Proof strategy
Unfolding; the two instances pick the oracle that answers the given response.

## Assumptions
What the vendored semantics does at a call (round 2's `Proto.Call.World` header, checked against
the EVM): failure gives flag 0, empty return data, memory and world unchanged; success gives flag
1, return data `out`, the first `min outSize |out|` bytes of the output area are `out`'s.
The 63/64 gas rule is not modelled (a caller running out of gas reverts, which never returns).

## References
SPEC §2.2 (`mayFail`), §3.3 (sites, `failure_monotone`); round 2 `Proto.Call.World`.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-- A precompile model: address and input bytes to output bytes, or `none` when the call fails
    (round 2, verbatim). -/
abbrev Precompiles := U256 → List UInt8 → Option (List UInt8)

/-- Precompile answers given by call site. The site of a call is a number the check assigns
    (`ACode.sites`); two calls with the same input at different sites may get different answers. -/
abbrev Oracle := Nat → Precompiles

/-- The ordinary world's oracle: every site answers as `P`. -/
def Oracle.ordinary (P : Precompiles) : Oracle := fun _ => P

/-- The oracle in which the sites marked by `c` fail and every other site answers as `P`. -/
def Oracle.chosen (P : Precompiles) (c : Nat → Bool) : Oracle :=
  fun s => if c s then fun _ _ => none else P

/-- The response of a failed call, as the EVM makes it: flag 0, no return data, world unchanged. -/
def failedResponse (st : EvmState) : CallResponse := ⟨false, [], CallWorld.ofState st⟩

/-- The response of a precompile: a failure, or success with the output as return data. -/
def responseOf (o : Option (List UInt8)) (st : EvmState) : CallResponse :=
  match o with
  | none => failedResponse st
  | some out => ⟨true, out, CallWorld.ofState st⟩

/-- **SPEC §2.2 `mayFail`, verbatim**: a call either fails as the EVM makes it fail, or answers
    as `P`. -/
def mayFail (P : Precompiles) : ExternalCalls where
  Call req st resp := resp = failedResponse st ∨ resp = responseOf (P req.target req.input) st

/-- The Yul dialect of the may-fail world: calls by `mayFail P`, `gas()` any word. -/
abbrev MF (P : Precompiles) : Dialect := Bridge.Dialect (mayFail P) ExternalGas.any

/-- The ordinary world as round 1's functional oracles: every call answers as `P`, `gas()` is
    `gf`. -/
def Precompiles.oracles (P : Precompiles) (gf : EvmState → U256) : Oracles :=
  ⟨fun req st => some (responseOf (P req.target req.input) st), gf⟩

/-- The call relation of the ordinary world: exactly `P`'s answer. It is, by definition, the
    call relation of round 1's functional oracles `P.oracles gf` (for every `gf`), so round 1's
    theorems (stated at `YD O`) apply in the ordinary world. -/
def ordinaryCalls (P : Precompiles) : ExternalCalls where
  Call req st resp := some (responseOf (P req.target req.input) st) = some resp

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

/-- **A world**: the call relation and gas oracle of a dialect, the oracles that are admissible
    in it, and the two links between them. -/
structure World where
  /-- The call relation. -/
  calls : ExternalCalls
  /-- The gas oracle. -/
  gas : ExternalGas
  /-- The admissible oracles. -/
  Adm : Oracle → Prop
  /-- Every permitted response at site `s` is the answer of an admissible oracle that differs from
      a given admissible one at `s` only. -/
  resp : ∀ ω, Adm ω → ∀ s req st r, calls.Call req st r →
    ∃ ω', Adm ω' ∧ (∀ t, t ≠ s → ω' t = ω t) ∧ r = responseOf (ω' s req.target req.input) st
  /-- An admissible oracle's answer is permitted. -/
  live : ∀ ω, Adm ω → ∀ s req st, calls.Call req st (responseOf (ω s req.target req.input) st)
  /-- `gas()` has an answer in every state. -/
  gasLive : ∀ st, ∃ w, gas.Gas st w

/-- **The ordinary world**: calls are exactly `P`, gas is the function `gf`; the only admissible
    oracle is `Oracle.ordinary P`. -/
def World.ordinary (P : Precompiles) (gf : EvmState → U256) : World where
  calls := ordinaryCalls P
  gas := ExternalGas.ofFun gf
  Adm ω := ω = Oracle.ordinary P
  resp ω hω s req st r h := ⟨ω, hω, fun _ _ => rfl, by subst hω; exact (Option.some.inj h).symm⟩
  live ω hω s req st := by subst hω; rfl
  gasLive st := ⟨gf st, rfl⟩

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
  calls := Proto.AC.mayFail P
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

end Proto.AC
