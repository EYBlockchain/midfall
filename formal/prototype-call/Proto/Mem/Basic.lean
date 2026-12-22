import Proto.Engine.Triple
import Proto.Engine.Word

/-!
# Proto.Mem.Basic: the memory layer

## Purpose
The memory layer of SPEC §5.1–§5.3: how the abstract state of the verifier (a *store* mapping
slots to words) is laid out in EVM memory and Yul variables, and the one shape every block
contract has. Every block file and the sequencing file build on this one.

## Main definitions
* `Region`, `Layout`: named regions of 32-byte words at fixed byte addresses. Regions may
  overlap; nothing here asks the layout to be injective (SPEC §5.2).
* `Slot`: a word of a region (`mem r i`) or a Yul variable that outlives blocks (`var x`).
* `Store`: the abstract state, one word per slot.
* `Γ`, `envOf`: the fixed list of long-lived variables and the Yul environment a store gives.
* `Unchanged`: **the one definition** of "memory unchanged outside these byte intervals".
* `Rep L D σ V st`: memory and variables hold the store `σ`, on the slots listed in `D` only.
* `Sig`, `BlockSpec`: what a block reads, writes, uses as scratch, needs from the layout,
  requires and guarantees of the store, and what it means (`sem`).
* `BlockPost`, `Holds`: the post-condition a block's meaning dictates, and the contract shape.

## Main statements
* `rep_after` (the generic frame lemma): if a block's run ends as its meaning dictates and the
  meaning moves to a new store, then the representation holds again, on the slots of `D` the
  block's footprint does not touch plus the slots it wrote.
* `Layout.addr_lt`: every valid word lies below `2^32`.

## Proof strategy
`rep_after`: a slot written by the block is read back by the post-condition directly; a slot
not written keeps its store value (field `frame`) and its 32 bytes lie outside the footprint, so
the memory word is unchanged (`Unchanged` plus `Word.loadWord_congr`).

## Assumptions
None.

## References
SPEC §5.1 (layout and store), §5.2 (non-injective layout), §5.3 (block family). Sets are lists so
that `Prog.wf` (in `Proto.Ir.Prog`) is computable; `∈` on a list is the Prop-level reading.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM

/-- The name of a memory region (`"evals"`, `"tmp"`, ...). Strings keep examples readable; the real
    generator would use an enumeration. -/
abbrev RegionName := String

/-- A memory region: `words` consecutive 32-byte words starting at byte address `base`. -/
structure Region where
  /-- Byte address of word 0. -/
  base  : Nat
  /-- Number of 32-byte words. -/
  words : Nat
  deriving DecidableEq, Repr

/-- A place the abstract state lives in. -/
inductive Slot
  /-- Word `i` of region `r`, at byte address `L.addr r i`. -/
  | mem (r : RegionName) (i : Nat)
  /-- The Yul variable `x`, one of the long-lived variables `Γ`. -/
  | var (x : String)
  deriving DecidableEq, Repr

/-- A memory layout: where each region lives. Regions may overlap (SPEC §5.2); overlap is
    harmless as long as no block reads a slot whose bytes a later block overwrote, which
    `Prog.wf` checks. -/
structure Layout where
  /-- The region of each name. Unused names map to anything (examples use `⟨0, 0⟩`). -/
  region  : RegionName → Region
  /-- Every region ends below `2^32`, so addresses survive `BitVec.ofNat 256` and `mload`'s
      range check. The real generator's memory is far below this bound. -/
  bounded : ∀ r, (region r).base + 32 * (region r).words < 2 ^ 32

/-- Byte address of word `i` of region `r`. Defined for every `i`; validity is `Slot.valid`. -/
def Layout.addr (L : Layout) (r : RegionName) (i : Nat) : Nat := (L.region r).base + 32 * i

/-- The abstract state: one 256-bit word per slot. Only the slots listed in the current `D`
    are meaningful (see `Rep`). -/
abbrev Store := Slot → U256

/-- The store `σ` with slot `x` set to `v`. -/
def Store.set (σ : Store) (x : Slot) (v : U256) : Store := fun y => if y = x then v else σ y

/-- The variables that outlive blocks. A CONSTANT spine (deviation from SPEC §5.2, see report):
    `wp_run` can only look a variable up in an environment whose spine is concrete.
    `success` (the deferred-failure flag of the precompile call sites, SPEC §5.4) was added in
    `prototype-call`. -/
def Γ : List String := ["r", "proof_cptr", "success"]

/-- The variable environment a store determines. -/
def envOf (σ : Store) : List (String × U256) := Γ.map fun x => (x, σ (.var x))

/-- A slot is valid in a layout: a memory word inside its region, or a declared variable. -/
def Slot.valid (L : Layout) : Slot → Bool
  | .mem r i => decide (i < (L.region r).words)
  | .var x => decide (x ∈ Γ)

/-! ### Byte intervals and the one definition of "unchanged outside" -/

/-- A list of byte intervals, each `(start, length)`. -/
abbrev Ivs := List (Nat × Nat)

/-- Byte `a` lies in one of the intervals of `fp`. -/
def InIvs (a : Nat) (fp : Ivs) : Prop := ∃ iv ∈ fp, iv.1 ≤ a ∧ a < iv.1 + iv.2

/-- **The one definition of "memory unchanged outside these bytes".** -/
def Unchanged (fp : Ivs) (m m' : Nat → UInt8) : Prop := ∀ a, ¬ InIvs a fp → m' a = m a

/-- The byte intervals `a` and `b` do not overlap (one ends before the other starts). -/
def ivDisjoint (a b : Nat × Nat) : Bool := decide (a.1 + a.2 ≤ b.1) || decide (b.1 + b.2 ≤ a.1)

/-- The 32 bytes a slot occupies in memory, or `none` for a variable. -/
def Slot.bytes (L : Layout) : Slot → Option (Nat × Nat)
  | .mem r i => some (L.addr r i, 32)
  | .var _ => none

/-- The bytes of `x` (if any) are disjoint from every interval of `fp`. Variables are disjoint from
    every memory footprint: they are protected by the variable discipline instead (only the
    long-lived variables `Γ` survive a block, and a block lists the ones it assigns in `writes`). -/
def Slot.disjointB (L : Layout) (x : Slot) (fp : Ivs) : Bool :=
  match x.bytes L with
  | none => true
  | some iv => fp.all (ivDisjoint iv)

/-! ### Rep, Sig, BlockSpec, Holds -/

/-- **Representation.** The Yul environment `V` and EVM state `st` hold the store `σ`, on the slots
    in `D`. Memory slots outside `D` are unconstrained: that is what lets regions overlap.
    Deviation from SPEC §5.2: the variables are not constrained one by one
    (`VEnv.get V x = some (σ x)`) but as a whole (`V = envOf σ`), because `wp_run` can only look
    a variable up in an environment whose list structure is concrete. -/
structure Rep (L : Layout) (D : List Slot) (σ : Store) (V : List (String × U256)) (st : EvmState) :
    Prop where
  /-- Every meaningful memory slot is the word at its address. -/
  mem  : ∀ r i, Slot.mem r i ∈ D → loadWord st.memory (L.addr r i) = σ (.mem r i)
  /-- The environment is exactly the long-lived variables, with the store's values. -/
  vars : V = envOf σ
  /-- The machine has not halted. -/
  live : st.halted = none

/-- **Signature** of a block: the static facts `Prog.wf` checks without running anything. -/
structure Sig where
  /-- Slots whose value the block's meaning may depend on. They must be meaningful before. -/
  reads   : List Slot
  /-- Slots the block sets. They are meaningful after, with the meaning's values. -/
  writes  : List Slot
  /-- Byte intervals the block may clobber without giving them a meaning. -/
  scratch : Layout → Ivs
  /-- What the block needs from the layout (its slots valid, addresses in range). -/
  needs   : Layout → Bool
  /-- Values the block requires on the store (static cursors, SPEC §5.5). Not in SPEC §5.3. -/
  pre     : List (Slot × U256) := []
  /-- Values the block guarantees on the store afterwards. Not in SPEC §5.3. -/
  post    : List (Slot × U256) := []

/-- Every byte the block may change: its written slots' bytes and its scratch. -/
def Sig.footprint (s : Sig) (L : Layout) : Ivs := s.writes.filterMap (Slot.bytes L) ++ s.scratch L

/-- The slots meaningful after a block: those of `D` disjoint from its footprint, plus its writes. -/
def Sig.after (s : Sig) (L : Layout) (D : List Slot) : List Slot :=
  D.filter (fun x => x.disjointB L (s.footprint L)) ++ s.writes

/-- What a block's meaning does with a store. -/
inductive Result
  /-- The block finishes normally and the new store is `σ`. -/
  | next (σ : Store)
  /-- The block rejects the proof: the code must revert with empty data. -/
  | reject

/-- **Block specification**: a signature and a meaning, with the two facts about the meaning that
    the sequencing proof needs. -/
structure BlockSpec where
  /-- The static facts. -/
  sig   : Sig
  /-- The meaning: a function of the call environment (calldata) and the store. -/
  sem   : ExecEnv → Store → Result
  /-- The meaning changes written slots only (needed by the frame lemma; not in SPEC §5.3). -/
  frame : ∀ env σ σ', sem env σ = .next σ' → ∀ x, x ∉ sig.writes → σ' x = σ x
  /-- The meaning establishes the promised values. -/
  post_ok : ∀ env σ σ', (∀ p ∈ sig.pre, σ p.1 = p.2) → sem env σ = .next σ' →
      ∀ p ∈ sig.post, σ' p.1 = p.2 := by
    intro _ _ _ _ _ p hp; cases hp

/-- **Exact rejection** (SPEC §5.3): halted with `revert` and empty return data. Not just
    "did not return true". -/
def Rejected (st : EvmState) : Prop := st.halted = some (.revert, [])

/-- The post-condition of a block, decided by its meaning `B.sem st.env σ`:
    * `next σ'`: the run ends normally, not halted, call environment unchanged, variables
      `envOf σ'`, every written memory slot reads back as `σ'` says, and memory outside the
      footprint unchanged;
    * `reject`: the run halts with revert and empty data (`Rejected`). -/
def BlockPost (L : Layout) (B : BlockSpec) (σ : Store) (st : EvmState)
    (V' : List (String × U256)) (st' : EvmState) (o : Outcome) : Prop :=
  match B.sem st.env σ with
  | .next σ' =>
      o = .normal ∧ st'.halted = none ∧ st'.env = st.env ∧ V' = envOf σ'
      ∧ (∀ r i, Slot.mem r i ∈ B.sig.writes → loadWord st'.memory (L.addr r i) = σ' (.mem r i))
      ∧ Unchanged (B.sig.footprint L) st.memory st'.memory
  | .reject => o = .halt ∧ Rejected st'

/-- **The one shape every block lemma has (SPEC §5.3).** `Holds L code B`: if the layout meets
    the block's needs, then for every oracle pair, function environment, list `D` of meaningful
    slots, store `σ` and machine state, if the slots read are meaningful, the required values
    hold, and the machine represents `σ` on `D`, then every run of `code` ends as `B`'s meaning
    dictates, and such a run exists (`Triple`).
    Differences from SPEC §5.3: no `Helpers funs` hypothesis (no helper functions in the
    prototype), and the extra `pre` hypothesis (static cursors). -/
def Holds (L : Layout) (code : Block Op) (B : BlockSpec) : Prop :=
  B.sig.needs L = true →
  ∀ (O : Oracles) (funs : FunEnv (YD O)) (D : List Slot) (σ : Store) (V : VEnv (YD O))
    (st : EvmState),
    (∀ x ∈ B.sig.reads, x ∈ D) → (∀ p ∈ B.sig.pre, σ p.1 = p.2) → Rep L D σ V st →
    Triple O funs V st code (BlockPost L B σ st)

/-! ### The generic frame lemma -/

/-- A byte of a slot that is disjoint from `fp` is not in `fp`.
    *Used in:* `rep_after`. -/
theorem not_inIvs_of_disjoint {L : Layout} {x : Slot} {fp : Ivs} {iv : Nat × Nat}
    (hb : x.bytes L = some iv) (hd : x.disjointB L fp = true) :
    ∀ a, iv.1 ≤ a → a < iv.1 + iv.2 → ¬ InIvs a fp := by
  intro a h1 h2 ⟨jv, hj, h3, h4⟩
  simp only [Slot.disjointB, hb, List.all_eq_true] at hd
  have := hd jv hj
  simp only [ivDisjoint, Bool.or_eq_true, decide_eq_true_eq] at this
  omega

/-- **Generic frame lemma (SPEC §5.3).** Reading guide:
    * Statement: if before a block the machine represents `σ` on `D`, the block's meaning moves
      `σ` to `σ'`, and the run ended as `BlockPost` says, then the run ended normally, the call
      environment is unchanged, and the machine represents `σ'` on `B.sig.after L D` (the slots
      of `D` whose bytes the footprint misses, plus the written slots).
    * Hypotheses: `hR` the representation before; `hsem` the meaning does not reject (if it
      rejects there is no "after"); `hpost` the block's post-condition, from its `Holds` lemma.
    * Does not say: anything about slots of `D` that overlap the footprint and are not written:
      they are dropped from `D`, and a later read of them is refused by `Prog.wf`.
    * Used in: `Prog.holds`, once per block. It is proved once for all blocks. -/
theorem rep_after {L : Layout} {B : BlockSpec} {D : List Slot} {σ σ' : Store}
    {V V' : List (String × U256)} {st st' : EvmState} {o : Outcome}
    (hR : Rep L D σ V st) (hsem : B.sem st.env σ = .next σ')
    (hpost : BlockPost L B σ st V' st' o) :
    o = .normal ∧ st'.env = st.env ∧ Rep L (B.sig.after L D) σ' V' st' := by
  -- Strategy: (1) unpack the post-condition; (2) a written memory slot is read back directly;
  -- (3) an unwritten one keeps its store value by `B.frame` and its memory word by `Unchanged`,
  -- since its 32 bytes miss the footprint (`not_inIvs_of_disjoint`).
  -- Step 1.
  simp only [BlockPost, hsem] at hpost
  obtain ⟨ho, hh, he, hV, hw, hu⟩ := hpost
  refine ⟨ho, he, ⟨?_, hV, hh⟩⟩
  intro r i hi
  by_cases hwr : Slot.mem r i ∈ B.sig.writes
  · -- Step 2.
    exact hw r i hwr
  · -- Step 3: the slot came from the filtered part of `after`.
    have hiD : Slot.mem r i ∈ D.filter (fun x => x.disjointB L (B.sig.footprint L)) := by
      rcases List.mem_append.mp hi with h | h
      · exact h
      · exact absurd h hwr
    rw [List.mem_filter] at hiD
    obtain ⟨hD, hdis⟩ := hiD
    rw [B.frame _ _ _ hsem _ hwr, ← hR.mem r i hD]
    refine Word.loadWord_congr _ _ _ (fun k hk => hu _ ?_)
    exact not_inIvs_of_disjoint (iv := (L.addr r i, 32)) rfl hdis _ (by simp) (by simp; omega)

/-- A valid word of a region ends at or below `2^32`. *Used in:* every block proof, to show
    that `BitVec.ofNat 256 (L.addr r i)` converts back to `L.addr r i`. -/
theorem Layout.addr_lt (L : Layout) {r : RegionName} {i : Nat} (h : i < (L.region r).words) :
    L.addr r i + 32 ≤ 2 ^ 32 := by
  have := L.bounded r
  simp only [Layout.addr]
  omega

end Proto
