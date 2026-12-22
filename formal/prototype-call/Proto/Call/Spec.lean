import Proto.Call.World

/-!
# Proto.Call.Spec: block contracts whose meaning takes precompile answers by site

## Purpose
SPEC §5.3 with the change §3.3 asks for: a block's meaning takes the precompile answers by call
site (`Oracle`), so that one meaning serves both worlds. Two judgements on the same meaning:
`CSpec.Holds` (ordinary world, both directions, SPEC §4 `Triple`) and `CSpec.HoldsMF` (may-fail
world, all runs only, SPEC §3.3 step 2). Layer: Slots/Words (SPEC §3).

## Main definitions
* `HoldsAt O L code B`: the prototype's `Holds` at one fixed pair of oracles `O` instead of all.
  A block that calls a precompile cannot meet `Holds` (whose meaning would have to be right for
  every oracle); it meets `HoldsAt` at the ordinary oracles of each `P`.
* `CSpec`: a signature, a meaning `Oracle → ExecEnv → Store → Result`, the block's call sites,
  and the fact that the meaning reads the oracle only at those sites (`onlySites`).
* `CSpec.at q`: the plain `BlockSpec` at the oracle `q`.
* `CSpec.Holds L code B`: for every precompile model `P` and every gas function, the code meets
  `B.at (Oracle.ordinary P)` in the ordinary world (`HoldsAt`).
* `CSpec.HoldsMF L code B`: for every `P`, every run of the code in the may-fail world ends as
  `B.at (Oracle.chosen P c)` says, for some choice `c` of failing sites.

## Main statements
* `Holds.at`: an ordinary `Holds` lemma gives `HoldsAt` at every oracle pair.

## Proof strategy
Definitions only, and one instantiation.

## Assumptions
None.

## References
SPEC §3.3 (route of `failure_monotone`), §5.3 (`Holds`), §5.4 (deferred failure). `BlockPost`,
`Rep`, `Sig`, `BlockSpec` are `Proto.Mem.Basic`'s, unchanged.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM

/-- `Holds` (SPEC §5.3) at one pair of oracles: if the layout meets the block's needs, from every
    state representing `σ` on `D` (with the slots read in `D`), every run of `code` ends as `B`'s
    meaning says, and such a run exists. -/
def HoldsAt (O : Oracles) (L : Layout) (code : Block Op) (B : BlockSpec) : Prop :=
  B.sig.needs L = true →
  ∀ (funs : FunEnv (YD O)) (D : List Slot) (σ : Store) (V : VEnv (YD O)) (st : EvmState),
    (∀ x ∈ B.sig.reads, x ∈ D) → (∀ p ∈ B.sig.pre, σ p.1 = p.2) → Rep L D σ V st →
    Triple O funs V st code (BlockPost L B σ st)

/-- An ordinary block lemma (for all oracles) holds at each oracle pair. *Used in:* the toy
    program, to reuse `arith_holds` unchanged. -/
theorem Holds.at {L : Layout} {code : Block Op} {B : BlockSpec} (h : Holds L code B) (O : Oracles) :
    HoldsAt O L code B :=
  fun hn funs D σ V st hr hp hR => h hn O funs D σ V st hr hp hR

/-- A block specification whose meaning takes precompile answers by call site. -/
structure CSpec where
  /-- What the block reads, writes and needs; the same for every oracle. -/
  sig : Sig
  /-- The block promises no static values (the cursors of `Sig.post` are not used here). -/
  post_nil : sig.post = []
  /-- The meaning, given the answers by site, the call environment and the store. -/
  sem : Oracle → ExecEnv → Store → Result
  /-- The meaning changes written slots only, whatever the answers. -/
  frame : ∀ q env σ σ', sem q env σ = .next σ' → ∀ x, x ∉ sig.writes → σ' x = σ x
  /-- The call sites of the block. -/
  sites : List Site
  /-- **Locality**: the meaning reads the oracle at the block's own sites only. This is what
      lets the choices of failing sites of consecutive blocks be merged (SPEC §3.3 step 2). -/
  onlySites : ∀ q q', (∀ s ∈ sites, q s = q' s) → sem q = sem q'

/-- The plain block specification at the oracle `q`. -/
def CSpec.at (B : CSpec) (q : Oracle) : BlockSpec where
  sig := B.sig
  sem := B.sem q
  frame := B.frame q
  post_ok := by intro _ _ _ _ _ p hp; rw [B.post_nil] at hp; cases hp

/-- **Ordinary-world contract.** For every precompile model `P` and gas function `gf`, the code
    meets the block's meaning at `Oracle.ordinary P`, both directions (`Triple`). This is the
    judgement the `lowering` theorem is assembled from. -/
def CSpec.Holds (L : Layout) (code : Block Op) (B : CSpec) : Prop :=
  ∀ (P : Precompiles) (gf : EvmState → U256), HoldsAt (ordinary P gf) L code (B.at (Oracle.ordinary P))

/-- **May-fail contract (SPEC §3.3 step 2).** For every precompile model `P`: from every state
    representing `σ` on `D`, every run of the code in the may-fail world (`MF P`: each call fails
    or answers as `P`, `gas()` any word) ends as the meaning says for SOME choice `c` of failing
    sites. All runs only: it does not say a run exists. -/
def CSpec.HoldsMF (L : Layout) (code : Block Op) (B : CSpec) : Prop :=
  ∀ (P : Precompiles), B.sig.needs L = true →
  ∀ (funs : FunEnv (MF P)) (D : List Slot) (σ : Store) (V : VEnv (MF P)) (st : EvmState),
    (∀ x ∈ B.sig.reads, x ∈ D) → (∀ p ∈ B.sig.pre, σ p.1 = p.2) → Rep L D σ V st →
    ∀ V' st' o, ExecStmts (MF P) funs V st code V' st' o →
      ∃ c : Site → Bool, BlockPost L (B.at (Oracle.chosen P c)) σ st V' st' o

/-- A block with no call: its meaning ignores the oracle. -/
def CSpec.ofSpec (B : BlockSpec) (h : B.sig.post = []) : CSpec where
  sig := B.sig
  post_nil := h
  sem := fun _ => B.sem
  frame := fun _ => B.frame
  sites := []
  onlySites := fun _ _ _ => rfl

end Proto
