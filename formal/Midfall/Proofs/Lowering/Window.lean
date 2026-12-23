import Midfall.Ir.Entry
import Midfall.Proofs.Lowering.Block
import Midfall.Proofs.Lowering.MayFail
import Midfall.Proofs.Yul.WorldLe
import Midfall.Statements

/-!
# Midfall.Proofs.Lowering.Window: checked code leaves a memory window alone

## Purpose
The generic fact behind the proposed statement `memory_safe` (SPEC §12.1, PLAN §3 decision 34):
checked code neither writes memory outside its layout's footprint nor lets such memory decide how
a run ends. For a window `[lo, hi)` of bytes disjoint from the footprint (for the `raised` layout,
the bytes from `0x80` to the base, where solc may keep spilled stack variables), every run leaves
the window's bytes as they were, and changing the window's bytes in the start state changes
neither the outcome nor the way the run halts. Layer: the lowering proofs (SPEC §3, §5.6), in the
world of the statements (`Midfall.Spec.Contract.Accepts`: calls answer as `P`, `gas()` any word).

## Main definitions
* `RomEntry`, `RomLinked`: what the read-only region asks of the entry state and of the chain.
* `MainChecked I A`: the five facts about the generator's output that `memory_safe` needs.
* `EndsRet p`: the code `p` ends with a `return`; needed where calls may fail.

The slots meaningful when a block starts are `Layout.entryD` (`Midfall.Ir.Entry`).

## Main statements
* `post_halted`: two runs that end as the same `Post` says end with the same outcome and the same
  `halted` field.
* `window_of_check`: for checked code whose footprint and meaningful start slots miss the window,
  (i) every run keeps the window's bytes, (ii) a start state that differs only in the window has a
  run with the same outcome and the same `halted` field.
* `inv_entry`: the invariant holds when the shell hands over to the main block.
* `windowUntouched_of_check`: the statement `Midfall.WindowUntouched World lo hi b` for every
  main block
  `b` (the helper table's definitions and the erasure of code checked from the shell's entry
  scope `vk`, `shell_selector`).
* `windowUntouched_empty`: an empty window (`hi ≤ lo`) is left alone by every block.
* `windowUntouched_of_check_kill`: the statement for code checked from the entry state
  `Layout.entryD lo hi`, which kills the window and the read-only region.
* `failingWindow_of_check`, `failingWindowUntouched_of_check_kill`,
  `failingWindowUntouched_empty`: the same three facts in the world where any precompile call may
  fail, for code that ends with a `return`.
* `memorySafeDespiteFailures_of`: so the statement `Midfall.Statements.MemorySafeDespiteFailures`.
* `memorySafe_of`: a generator whose every output satisfies `MainChecked` satisfies the proposed
  statement `Midfall.Statements.MemorySafe`.
* `footprint_ofRegions`: the footprint fact of `MainChecked`, by a test on the table of regions.
* `linked_callState`: a call to a linked verifier starts in a chain state the statement covers.

## Proof strategy
(i) is the frame of the soundness theorem (`MemKeep`, carried by `Sound1`), read on the window.
(ii) is soundness applied twice with the same store and variables: the invariant holds at both
start states, since the meaningful slots' bytes are outside the window (`Word.loadWord_congr`);
so every run from the first and some run from the second both end as the one meaning says, and
`Post` fixes the outcome and the `halted` field (`post_halted`). The statement form unwraps the
Yul block (`Step.block`), moves the run of the block's statements to a run of the erasure with the
table's scope innermost (`step_block`, where the helpers resolve by `FunsOk.of_scope`), and starts
the check from the store read off memory (`Store.ofMem`), which satisfies the invariant for any
start memory (`inv_entry`). With a read-only region the invariant has two more clauses: "the words
counted as loaded hold the payload" is vacuous, because the entry state counts none; "the variable
`vk` holds the address of the payload" comes from the chain state (`RomLinked`, from `Linked`). The
entry state `Layout.entryD` meets the slot hypotheses by `DSet.has_kill`, except for an empty
window,
which `windowUntouched_empty` covers: two states that agree outside no byte are equal.
`memorySafe_of` is `windowUntouched_of_check_kill` at `[0x80, I.layoutBase)`, in the linked worlds.

Where calls may fail, (i) is again the frame. For (ii) soundness is not enough: it gives a run from
the second state, but for a choice of failing calls that we do not control. Two choices suffice. A
run that returns met no failure that mattered, so the run without failures returns the same word
(`mono_semL`). For a run that reverts, the run in which every call fails reverts too. Both are runs
of a world with exact answers, where soundness has one meaning, and such runs are runs of the larger
world (`step_mono`).

## Assumptions
For the statement form: the block has the shape `IsBlockOf` (decision 40), and the chain state holds
the read-only region's payload, if the layout has such a region.

## References
SPEC §5.6 (the invariant gains "memory outside the layout's slots is unchanged"), §12.1 (the
memory-safe promise, `memory_safe`, `WindowUntouched`); PLAN §3 decisions 33, 34, 38, 40, 56.
`Midfall.Statements` (`AgreeOutside`, `WindowUntouched`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul

/-- **`Post` fixes the outcome and the `halted` field**: two ends that satisfy `Post` of the same
    meaning result have the same outcome and the same `halted` field (not halted after a normal
    end or a `leave`; reverted with no data after a rejection; returned the word's bytes after a
    return). Used by `window_of_check`. -/
theorem post_halted {L : Layout} {env : ExecEnv} {fs : Option (List String)} {n0 : Nat} {r : Res}
    {R : CRes} {V1 V2 : Vars} {st1 st2 : EvmState} {o1 o2 : Outcome}
    (h1 : Post L env fs n0 r R V1 st1 o1) (h2 : Post L env fs n0 r R V2 st2 o2) :
    o1 = o2 ∧ st1.halted = st2.halted := by
  cases r with
  | next V σ =>
      obtain ⟨rfl, _, _, _, _, hI1⟩ := h1
      obtain ⟨rfl, _, _, _, _, hI2⟩ := h2
      exact ⟨rfl, hI1.2.2.2.2.1.trans hI2.2.2.2.2.1.symm⟩
  | «leave» V σ =>
      obtain ⟨rfl, _, _, _, _, _, hI1⟩ := h1
      obtain ⟨rfl, _, _, _, _, _, hI2⟩ := h2
      exact ⟨rfl, hI1.2.2.2.2.1.trans hI2.2.2.2.2.1.symm⟩
  | reject =>
      obtain ⟨rfl, hr1⟩ := h1
      obtain ⟨rfl, hr2⟩ := h2
      exact ⟨rfl, hr1.trans hr2.symm⟩
  | returned w σ =>
      obtain ⟨rfl, hr1, -⟩ := h1
      obtain ⟨rfl, hr2, -⟩ := h2
      exact ⟨rfl, hr1.trans hr2.symm⟩

/-- **The invariant does not look into the window**: if it holds at `st`, and no meaningful slot
    meets the window (`hD`), it holds at every state that differs from `st` only there, for the
    same store and variables. Used by `window_of_check` and `failingWindow_of_check`. -/
theorem inv_agreeOutside {L : Layout} {env : ExecEnv} {S : SState} {σ : Store} {V : Vars}
    {st st₂ : EvmState} {lo hi : Nat}
    (hD : ∀ r i, S.D.has L r i = true → ivDisjoint (L.addr r i, 32) (lo, hi - lo) = true)
    (hI : Inv L env S σ V st) (hag : AgreeOutside lo hi st st₂) : Inv L env S σ V st₂ := by
  obtain ⟨heq, hout⟩ := hag
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  have hh : st₂.halted = st.halted := by rw [heq]
  have he : st₂.env = st.env := by rw [heq]
  -- A byte of a meaningful slot is outside the window, hence the same at both states.
  have hsame : ∀ r i, S.D.has L r i = true → ∀ k < 32,
      st₂.memory (L.addr r i + k) = st.memory (L.addr r i + k) := fun r i hri k hk => by
    have hd := hD r i hri
    simp only [ivDisjoint, Bool.or_eq_true, decide_eq_true_eq] at hd
    exact hout _ (by omega)
  refine ⟨h1, h2, h3, ⟨fun r i hri => ?_, fun ro hr i hi hri k hk => ?_, h4.2.2⟩, hh.trans h5,
    he.trans h6, h7, h8⟩
  · rw [← h4.1 r i hri]
    exact Word.loadWord_congr _ _ _ fun k hk => hsame r i hri k hk
  · rw [hsame _ _ hri k hk]; exact h4.2.1 ro hr i hi hri k hk

/-- **Checked code leaves a window of memory alone.** Reading guide:
    * Statement: let the check accept `p` from `S` outside any function, with call sites
      `0 … n-1`, and let the window `[lo, hi)` miss the layout's footprint (`hfp`) and the bytes of
      every slot meaningful at `S` (`hD`). From a state the invariant describes, in the world of
      `Midfall.Spec.Contract.Accepts` (calls answer as `P`, `gas()` any word, no creation):
      (i) every run ends with each byte of the window as it was; (ii) if `st₂` differs from `st`
      only inside the window (`Midfall.AgreeOutside`), then for every run from `st` there is a run
      from `st₂` with the same outcome and the same `halted` field (the same kind of halt and the
      same returned bytes).
    * Hypotheses: `hfp` is what (i) needs: the code writes only footprint bytes. `hD` is what (ii)
      needs: the invariant at `st` speaks of the meaningful slots' bytes, which must agree at
      `st₂`; without it a slot overlapping the window could hold another word at `st₂` and the
      meaning, read at the same store, would not describe the run from `st₂`. A region of an unused
      name (`⟨0, 0⟩`) has slots at every multiple of 32 that `DSet.all` calls meaningful, so `hD`
      is not implied by `hfp`. `hF`, `hI` as in `holds_ordinaryAny`.
    * It does not say: anything about the end state's memory or storage beyond the window and the
      `halted` field; anything about runs that do not terminate.
    * Used by `windowUntouched_of_check`. -/
theorem window_of_check (P : Precompiles) (C : Ctx)
    (p : List ACode) (S : SState) (R : CRes)
    (h : checkL C none S 0 p = .ok R) (n : Nat) (hs : sitesL p 0 = some n) (lo hi : Nat)
    (hfp : ∀ a, lo ≤ a → a < hi → ¬ C.L.InFootprint a)
    (hD : ∀ r i, S.D.has C.L r i = true → ivDisjoint (C.L.addr r i, 32) (lo, hi - lo) = true)
    (env : ExecEnv)
    (funs : FunEnv (evmWithExternal (ordinaryCalls P) ExternalCreates.none ExternalGas.any))
    (hF : FunsOk C.F funs) (V : Vars) (σ : Store) (st : EvmState) (hI : Inv C.L env S σ V st) :
    (∀ V' st' o, Step (evmWithExternal (ordinaryCalls P) ExternalCreates.none ExternalGas.any)
        funs V st (.stmts (emitL p)) (.sres V' st' o) →
        ∀ a, lo ≤ a → a < hi → st'.memory a = st.memory a) ∧
    (∀ st₂, AgreeOutside lo hi st st₂ → ∀ V' st' o,
      Step (evmWithExternal (ordinaryCalls P) ExternalCreates.none ExternalGas.any)
        funs V st (.stmts (emitL p)) (.sres V' st' o) →
      ∃ V'' st₂', Step (evmWithExternal (ordinaryCalls P) ExternalCreates.none ExternalGas.any)
          funs V st₂ (.stmts (emitL p)) (.sres V'' st₂' o) ∧ st₂'.halted = st'.halted) := by
  -- Strategy: (1) soundness at `st` gives the frame, hence (i); (2) the invariant at `st₂` with
  -- the same store and variables; (3) soundness at `st₂` gives a run; `post_halted` compares it
  -- with the given one.
  have T := holds_ordinaryAny P C p S R h n hs env funs hF V σ st hI
  refine ⟨fun V' st' o hr a h1 h2 => (T.1 V' st' o hr).2 a (hfp a h1 h2), ?_⟩
  -- (2)
  intro st₂ hag V' st' o hr
  have hI₂ : Inv C.L env S σ V st₂ := inv_agreeOutside hD hI hag
  -- (3)
  obtain ⟨V'', st₂', o'', hr₂, hq₂, -⟩ :=
    (holds_ordinaryAny P C p S R h n hs env funs hF V σ st₂ hI₂).2
  obtain ⟨ho, hh⟩ := post_halted (T.1 V' st' o hr).1 hq₂
  subst ho
  exact ⟨V'', st₂', hr₂, hh.symm⟩

/-- The scope of the shell's entry variables (`Midfall.Spec.Shell.entryVars`): `vk`, then
    `shell_selector`. -/
theorem entryVars_names (e : ExecEnv) :
    (Midfall.Spec.Shell.entryVars e).map Prod.fst = ["vk", "shell_selector"] := rfl

/-- **What the entry of a block asks about the read-only region** (SPEC §7.1), for a check that
    starts from the meaningful slots `D`: the address variable is `vk`, the one the shell binds,
    no word of the region counts as loaded, and no word of a fixed table counts as stored. Vacuous
    for a layout without the region and without tables. -/
def RomEntry (L : Layout) (D : DSet) : Prop :=
  (∀ ro, L.rom = some ro → ro.var = "vk" ∧
    ∀ i < (L.region ro.name).words, D.has L ro.name i = false) ∧
  ∀ t ∈ L.tabs, ∀ i < t.2.length, D.has L t.1 i = false

/-- **The chain state holds the payload**: the code at the address in the immutable is one byte
    followed by the payload of the read-only region. `Linked` gives it (`memorySafe_of`). Vacuous
    for a layout without the region. -/
def RomLinked (L : Layout) (W : ExecEnv) : Prop :=
  ∀ ro, L.rom = some ro →
    (W.extCodeOf (W.immutable Midfall.Spec.vkImmutableWord)).drop 1 = ro.bytes

/-- **The invariant holds when the shell hands over to the main block**, for the store read off
    memory, whatever memory holds. The read-only clause is vacuous because no word of the region
    counts as loaded (`RomEntry`); the address clause is `RomLinked`. Used by
    `windowUntouched_of_check`. -/
theorem inv_entry (L : Layout) (D : DSet) (hE : RomEntry L D) (st : EvmState)
    (hh : st.halted = none) (hL : RomLinked L st.env) :
    Inv L st.env { ns := ["vk", "shell_selector"], K := [], D := D, clean := true, flags := [] }
      (Store.ofMem L st.memory)
      (Midfall.Spec.Shell.entryVars st.env) st := by
  refine ⟨entryVars_names _, (by decide : ["vk", "shell_selector"].Nodup),
    fun _ _ h => by simp [look] at h, ⟨fun _ _ _ => rfl, fun ro hr i hi hD => ?_,
      fun t ht i v hv hD => ?_⟩, hh, rfl,
    ⟨fun _ => rfl, fun _ _ hx => by cases hx⟩, fun ro hr _ => ?_⟩
  · exact absurd (((hE.1 ro hr).2 i hi).symm.trans hD) (by decide)
  · exact absurd ((hE.2 t ht i (List.getElem?_eq_some_iff.mp hv).1).symm.trans hD) (by decide)
  · exact ⟨st.env.immutable Midfall.Spec.vkImmutableWord, by rw [(hE.1 ro hr).1]; rfl, hL ro hr⟩

/-- **The memory-window statement for a main block.** Reading guide:
    * Statement: `Midfall.WindowUntouched World lo hi b` for every main block `b` of the code `p`
      (`IsBlockOf C.F p b`: the helper table's definitions and the erasure of `p`,
      interleaved in any way): the Yul block `b`, run with no function in scope from the shell's
      entry variables in a chain state satisfying `World`, never changes a byte of `[lo, hi)`,
      and how it ends does not depend on those bytes (in the world of
      `Midfall.Spec.Contract.Accepts`, for every precompile function). This is the shape of the
      generated main block, `Artifacts.main`.
    * Hypotheses: `hb`, that `b` is a main block for the table and the code; the check accepts `p`
      from the entry scope `vk`, `shell_selector`, with no known values, clean, no flags, and any
      set `D` of meaningful slots whose bytes miss the window (`hD`) and in which no word of the
      read-only region counts as loaded (`hE`; `Layout.entryD` meets both, see
      `windowUntouched_of_check_kill`); every chain state in `World` holds the region's payload
      (`hW`); the sites are `0 … n-1`; the footprint misses the window (`hfp`). For a layout without
      a read-only region `hE` and `hW` are vacuous, and `World` may be `fun _ => True`. The helpers
      need no hypothesis: the block defines them, and in the scope it hoists each one resolves to
      its printed declaration (`FunsOk.of_scope`).
    * It does not say: anything about the first assembly block, or about a block that is not of
      the shape `IsBlockOf`.
    * Used by `windowUntouched_of_check_kill`. -/
theorem windowUntouched_of_check (C : Ctx) (World : ExecEnv → Prop)
    (hW : ∀ W, World W → RomLinked C.L W)
    (p : List ACode) (b : List (Stmt EVM.Op)) (hb : IsBlockOf C.F p b) (D : DSet)
    (hE : RomEntry C.L D)
    (R : CRes)
    (h : checkL C none
        { ns := ["vk", "shell_selector"], K := [], D := D, clean := true, flags := [] } 0 p = .ok R)
    (n : Nat) (hs : sitesL p 0 = some n) (lo hi : Nat)
    (hfp : ∀ a, lo ≤ a → a < hi → ¬ C.L.InFootprint a)
    (hD : ∀ r i, D.has C.L r i = true → ivDisjoint (C.L.addr r i, 32) (lo, hi - lo) = true) :
    WindowUntouched World lo hi b := by
  -- Strategy: (1) the invariant at the start state (`inv_entry`); (2) unwrap the block, move its
  -- run to the erasure in the table's scope (`step_block`) and apply `window_of_check` there, the
  -- helpers being in scope by `FunsOk.of_scope`; (3) move the run from the second state back to
  -- the block and wrap it.
  refine ⟨fun P st V' st' o hh hw hr => ?_, fun P st₁ st₂ hh hw hag V' st₁' o hr => ?_⟩
  -- (1), (2)
  · cases hr with
    | block hr =>
        exact (window_of_check P C p _ R h n hs lo hi hfp hD st.env [scopeOf C.F]
          (FunsOk.of_scope C.F []) _ _ st (inv_entry C.L D hE st hh (hW _ hw))).1 _ _ _
          ((step_block hb [] _ _ _ _ _).mp hr)
  · cases hr with
    | block hr =>
        obtain ⟨V'', st₂', hr₂, hh₂⟩ := (window_of_check P C p _ R h n hs lo hi hfp hD
          st₁.env [scopeOf C.F] (FunsOk.of_scope C.F []) _ _ st₁
          (inv_entry C.L D hE st₁ hh (hW _ hw))).2 st₂ hag _ _ _
          ((step_block hb [] _ _ _ _ _).mp hr)
        -- (3)
        exact ⟨_, st₂', Step.block ((step_block hb [] _ _ _ _ _).mpr hr₂), hh₂⟩

/-- **An empty window is left alone by every block.** Reading guide:
    * Statement: if `hi ≤ lo`, then `Midfall.WindowUntouched World lo hi b` holds for every Yul
      block `b` and every `World`.
    * Why: the window has no byte, so (a) says nothing, and two start states that agree outside it
      agree everywhere, hence are equal, and the given run is a run from the second state.
    * It does not say: anything about `b`.
    * Used by `windowUntouched_of_check_kill` (the `pin` layout's window, `[0x80, 0x80)`, is
      empty). -/
theorem windowUntouched_empty (World : ExecEnv → Prop) (lo hi : Nat) (hlh : hi ≤ lo)
    (b : Block EVM.Op) : WindowUntouched World lo hi b := by
  refine ⟨fun _ _ _ _ _ _ _ _ a h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (by omega), ?_⟩
  rintro P st₁ st₂ _ _ ⟨heq, hout⟩ V' st₁' o hr
  have hm : st₂.memory = st₁.memory := funext fun a => hout a (by omega)
  rw [hm] at heq
  subst heq
  exact ⟨V', st₁', hr, rfl⟩

/-- A slot meaningful after the tables' words were removed was meaningful before, and is a word of
    no table. Used by the three facts about `Layout.entryD`. -/
theorem has_killTabs (L : Layout) (ts : List (RegionName × List Nat)) (D : DSet)
    (r : RegionName) (i : Nat)
    (h : (ts.foldl (fun D t => D.kill (L.addr t.1 0) (L.addr t.1 t.2.length)) D).has L r i = true) :
    D.has L r i = true ∧ ∀ t ∈ ts, r = t.1 → ¬ i < t.2.length := by
  -- Strategy: induction on the tables; one step is `DSet.has_kill_iff`.
  induction ts generalizing D with
  | nil => exact ⟨h, fun t ht => by cases ht⟩
  | cons t ts ih =>
      obtain ⟨h1, h2⟩ := ih _ h
      rw [DSet.has_kill_iff] at h1
      refine ⟨h1.1, fun u hu hr hi => ?_⟩
      rcases List.mem_cons.mp hu with e | hu
      · subst e; subst hr
        have := h1.2
        simp only [Layout.addr] at this
        omega
      · exact h2 u hu hr hi

/-- A slot meaningful at entry is outside the window, when the window is not empty. -/
theorem entryD_window (L : Layout) (lo hi : Nat) (hlh : ¬ hi ≤ lo) (r : RegionName) (i : Nat)
    (h : (L.entryD lo hi).has L r i = true) :
    ivDisjoint (L.addr r i, 32) (lo, hi - lo) = true := by
  have h' : (DSet.all.kill lo hi).has L r i = true := by
    have h := (has_killTabs L _ _ r i h).1
    split at h
    · exact h
    · rw [DSet.has_kill, Bool.and_eq_true] at h; exact h.1
  rwa [DSet.has_kill, DSet.has_all, Bool.true_and, decide_eq_false hlh, Bool.false_or] at h'

/-- No word of the read-only region is meaningful at entry. -/
theorem entryD_rom (L : Layout) (lo hi : Nat) (ro : Rom) (hr : L.rom = some ro) (i : Nat)
    (hi' : i < (L.region ro.name).words) : (L.entryD lo hi).has L ro.name i = false := by
  rw [Bool.eq_false_iff]
  intro h
  have h := (has_killTabs L _ _ ro.name i h).1
  simp only [hr, DSet.has_kill_iff, Layout.addr] at h
  omega

/-- No word of a fixed table is meaningful at entry. -/
theorem entryD_tab (L : Layout) (lo hi : Nat) (t : RegionName × List Nat) (ht : t ∈ L.tabs)
    (i : Nat) (hi' : i < t.2.length) : (L.entryD lo hi).has L t.1 i = false := by
  rw [Bool.eq_false_iff]
  exact fun h => (has_killTabs L _ _ t.1 i h).2 t ht rfl hi'

/-- **The memory-window statement from the entry state `Layout.entryD`.** Reading guide:
    * Statement: `Midfall.WindowUntouched World lo hi b` for every main block `b` of the code `p`
      (`IsBlockOf C.F p b`) when the check accepts `p` from the entry scope `vk`,
      `shell_selector`, with no known values, clean, no flags, and the meaningful slots
      `C.L.entryD lo hi`.
    * Hypotheses: as `windowUntouched_of_check`, whose two hypotheses on the slots this entry state
      meets (`entryD_window` when the window is not empty, `entryD_rom`); `hv`, that the read-only
      region's address variable is `vk`. An empty window is covered by `windowUntouched_empty`.
    * It does not say: anything beyond `windowUntouched_of_check`.
    * Used by `memorySafe_of`, with `lo = 0x80` and `hi` the layout's base. -/
theorem windowUntouched_of_check_kill (C : Ctx) (World : ExecEnv → Prop)
    (hW : ∀ W, World W → RomLinked C.L W) (hv : ∀ ro, C.L.rom = some ro → ro.var = "vk")
    (p : List ACode) (b : List (Stmt EVM.Op)) (hb : IsBlockOf C.F p b) (lo hi : Nat) (R : CRes)
    (h : checkL C none
        { ns := ["vk", "shell_selector"], K := [], D := C.L.entryD lo hi, clean := true,
          flags := [] } 0 p = .ok R)
    (n : Nat) (hs : sitesL p 0 = some n) (hfp : ∀ a, lo ≤ a → a < hi → ¬ C.L.InFootprint a) :
    WindowUntouched World lo hi b := by
  by_cases hlh : hi ≤ lo
  · exact windowUntouched_empty World lo hi hlh _
  · exact windowUntouched_of_check C World hW p b hb _
      ⟨fun ro hr => ⟨hv ro hr, entryD_rom C.L lo hi ro hr⟩, entryD_tab C.L lo hi⟩ R h n hs lo hi hfp
      (entryD_window C.L lo hi hlh)

/-! ### The world where any precompile call may fail -/

/-- **The code ends with a `return`**: its last statement is `return(a, 0x20)`. So its meaning never
    ends normally (`endsRet_next`). The main block of every generated contract is such code
    (`Midfall.Ir.finalPC`). -/
def EndsRet (p : List ACode) : Prop := ∃ q a r i, p = q ++ [.ret a r i]

/-- Code before does not change how it ends. Used by `endsRet_of_assemble`. -/
theorem EndsRet.append {p : List ACode} (h : EndsRet p) (l : List ACode) : EndsRet (l ++ p) := by
  obtain ⟨q, a, r, i, rfl⟩ := h
  exact ⟨l ++ q, a, r, i, (List.append_assoc ..).symm⟩

/-- Code that ends with a `return` does not end normally, whatever the precompiles answer. Used by
    `failingWindow_of_check`. -/
theorem endsRet_next {p : List ACode} (h : EndsRet p) (C : Ctx) (env : ExecEnv) (ω : Oracle)
    (V : Vars) (σ : Store) (V' : Vars) (σ' : Store) : semL C env ω p V σ ≠ .next V' σ' := by
  -- Induction on the statements before the `return`: one that ends normally hands over to the rest.
  obtain ⟨q, a, r, i, rfl⟩ := h
  induction q generalizing V σ with
  | nil => simp [semL, ACode.sem]
  | cons c q ih =>
      simp only [List.cons_append, semL]
      cases hc : c.sem C env ω V σ with
      | next V₁ σ₁ => exact ih V₁ σ₁
      | _ => simp

/-- **Checked code leaves a window of memory alone, whichever precompile calls fail.** Reading
    guide:
    * Statement: as `window_of_check`, in the world of
      `Midfall.Spec.Contract.AcceptsDespiteFailures`, where every precompile call may fail or answer
      as `P`: (i) every run ends with each byte of the window as it was; (ii) for every run from
      `st` there is a run from `st₂` with the same outcome and the same `halted` field.
    * Hypotheses: those of `window_of_check`, and `hret`: the code ends with a `return`.
    * What `hret` is for: soundness says how a run ends for *some* choice of failing calls, and
      that some run exists, but not that a run exists for a choice given in advance. So for (ii)
      the run from `st₂` is not the one in which the same calls fail. If the given run returns a
      word, the run without failures returns it too (`mono_semL`), and exists from `st₂`. If it
      reverts, then so does the run in which every call fails: the check allows
      a `return` only where no call has failed, so were it to return, it would have made no call,
      and the given run would return as well. A
      normal end would be a third case; `hret` excludes it.
    * It does not say: which calls fail in the run from `st₂`.
    * Used by `failingWindowUntouched_of_check_kill`. -/
theorem failingWindow_of_check (P : Precompiles) (C : Ctx)
    (p : List ACode) (S : SState) (R : CRes) (hret : EndsRet p)
    (h : checkL C none S 0 p = .ok R) (n : Nat) (hs : sitesL p 0 = some n) (lo hi : Nat)
    (hfp : ∀ a, lo ≤ a → a < hi → ¬ C.L.InFootprint a)
    (hD : ∀ r i, S.D.has C.L r i = true → ivDisjoint (C.L.addr r i, 32) (lo, hi - lo) = true)
    (env : ExecEnv) (V : Vars) (σ : Store) (st : EvmState) (hI : Inv C.L env S σ V st) :
    (∀ V' st' o, Step (DG (Midfall.Ir.mayFail P) ExternalGas.any)
        [scopeOf C.F] V st (.stmts (emitL p)) (.sres V' st' o) →
        ∀ a, lo ≤ a → a < hi → st'.memory a = st.memory a) ∧
    (∀ st₂, AgreeOutside lo hi st st₂ → ∀ V' st' o,
      Step (DG (Midfall.Ir.mayFail P) ExternalGas.any)
        [scopeOf C.F] V st (.stmts (emitL p)) (.sres V' st' o) →
      ∃ V'' st₂', Step (DG (Midfall.Ir.mayFail P) ExternalGas.any)
          [scopeOf C.F] V st₂ (.stmts (emitL p)) (.sres V'' st₂' o) ∧
        st₂'.halted = st'.halted) := by
  -- Strategy: (1) soundness at `st` gives the frame, hence (i), and the choice `c` of failing calls
  -- that the given run follows; (2) from `st₂`, a precompile function `Q` whose answers the world
  -- permits at every call has a run that ends as the meaning at `Q` says; (3) the two cases, with
  -- `Q = P` when the given run returns and `Q` = "always fail" when it reverts.
  have T := holds_of_check (World.mayFail P) C p S R h n hs env [scopeOf C.F]
    (FunsOk.of_scope C.F []) V σ st (Oracle.chosen P fun _ => false) ⟨_, rfl⟩ hI
  refine ⟨fun V' st' o hr a h1 h2 => (T.1 V' st' o hr).2 a (hfp a h1 h2), ?_⟩
  intro st₂ hag V' st' o hr
  obtain ⟨⟨_, ⟨c, rfl⟩, _, hq⟩, _⟩ := T.1 V' st' o hr
  simp only at hq
  have hI₂ : Inv C.L env S σ V st₂ := inv_agreeOutside hD hI hag
  -- (2)
  have run (Q : Precompiles)
      (hQ : ∀ req s r, (ordinaryCalls Q).Call req s r → (Midfall.Ir.mayFail P).Call req s r) :
      ∃ V'' st₂' o'', Step (DG (Midfall.Ir.mayFail P) ExternalGas.any) [scopeOf C.F] V st₂
          (.stmts (emitL p)) (.sres V'' st₂' o'') ∧
        Post C.L env none S.ns.length (semL C env (Oracle.ordinary Q) p V σ) R V'' st₂' o'' := by
    obtain ⟨V'', st₂', o'', hr₂, hq₂, -⟩ := (holds_ordinaryAny Q C p S R h n hs env [scopeOf C.F]
      (FunsOk.of_scope C.F []) V σ st₂ hI₂).2
    have hr₂ := step_mono hQ hr₂
    have hf : castFuns (c₁ := ordinaryCalls Q) (c₂ := Midfall.Ir.mayFail P) (g := ExternalGas.any)
        [scopeOf C.F] = [scopeOf C.F] := by
      simp [castFuns, scopeOf, castDecl, FnSig.decl]
    rw [hf] at hr₂
    exact ⟨V'', st₂', o'', hr₂, hq₂⟩
  -- (3)
  cases hsem : semL C env (Oracle.chosen P c) p V σ with
  | next V₁ σ₁ => exact absurd hsem (endsRet_next hret C env _ V σ V₁ σ₁)
  | «leave» V₁ σ₁ => rw [hsem] at hq; obtain ⟨_, _, _, _, hf, _⟩ := hq; cases hf
  | returned w σ₁ =>
      rw [hsem] at hq
      -- The given run returned on a path without failure: without failures the word is the same.
      have hord : semL C env (Oracle.ordinary P) p V σ = .returned w σ₁ := by
        rw [mono_semL C env (chosen_le P c) p V σ (by rw [hsem]; exact hq.2.2), hsem]
      obtain ⟨V'', st₂', o'', hr₂, hq₂⟩ := run P fun _ _ _ hc => .inr (Option.some.inj hc).symm
      rw [hord] at hq₂
      obtain ⟨rfl, hh, -⟩ := hq
      obtain ⟨rfl, hh₂, -⟩ := hq₂
      exact ⟨V'', st₂', hr₂, hh₂.trans hh.symm⟩
  | reject =>
      rw [hsem] at hq
      obtain ⟨V'', st₂', o'', hr₂, hq₂⟩ :=
        run (fun _ _ => none) fun _ _ _ hc => .inl (Option.some.inj hc).symm
      cases hall : semL C env (Oracle.ordinary fun _ _ => none) p V σ with
      | next V₁ σ₁ => exact absurd hall (endsRet_next hret C env _ V σ V₁ σ₁)
      | «leave» V₁ σ₁ => rw [hall] at hq₂; obtain ⟨_, _, _, _, hf, _⟩ := hq₂; cases hf
      | returned w σ₁ =>
          -- It returned although every call fails, so the given run would return as well.
          rw [hall] at hq₂
          have := mono_semL C env (ω1 := Oracle.ordinary fun _ _ => none)
            (ω2 := Oracle.chosen P c) (fun _ _ _ => .inl rfl) p V σ
            (by rw [hall]; exact hq₂.2.2)
          rw [hsem, hall] at this
          cases this
      | reject =>
          rw [hall] at hq₂
          obtain ⟨rfl, hh⟩ := hq
          obtain ⟨rfl, hh₂⟩ := hq₂
          exact ⟨V'', st₂', hr₂, Eq.trans hh₂ (Eq.symm hh)⟩

/-- **An empty window is left alone by every block, whichever calls fail**: as
    `windowUntouched_empty`. Used by `failingWindowUntouched_of_check_kill`. -/
theorem failingWindowUntouched_empty (World : ExecEnv → Prop) (lo hi : Nat) (hlh : hi ≤ lo)
    (b : Block EVM.Op) : WindowUntouchedDespiteFailures World lo hi b := by
  refine ⟨fun _ _ _ _ _ _ _ _ a h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (by omega), ?_⟩
  rintro P st₁ st₂ _ _ ⟨heq, hout⟩ V' st₁' o hr
  have hm : st₂.memory = st₁.memory := funext fun a => hout a (by omega)
  rw [hm] at heq
  subst heq
  exact ⟨V', st₁', hr, rfl⟩

/-- **The memory-window statement in the world where calls may fail**, for code checked from the
    entry state `Layout.entryD`. Reading guide:
    * Statement: `Midfall.WindowUntouchedDespiteFailures World lo hi b` for every main block `b` of
      the code `p`.
    * Hypotheses: those of `windowUntouched_of_check_kill`, and `hret`: the code ends with a
      `return` (`failingWindow_of_check` says what for).
    * It does not say: anything about the first assembly block.
    * Used by `memorySafeDespiteFailures_of`, with `lo = 0x80` and `hi` the layout's base. -/
theorem failingWindowUntouched_of_check_kill (C : Ctx) (World : ExecEnv → Prop)
    (hW : ∀ W, World W → RomLinked C.L W) (hv : ∀ ro, C.L.rom = some ro → ro.var = "vk")
    (p : List ACode) (b : List (Stmt EVM.Op)) (hb : IsBlockOf C.F p b) (hret : EndsRet p)
    (lo hi : Nat) (R : CRes)
    (h : checkL C none
        { ns := ["vk", "shell_selector"], K := [], D := C.L.entryD lo hi, clean := true,
          flags := [] } 0 p = .ok R)
    (n : Nat) (hs : sitesL p 0 = some n) (hfp : ∀ a, lo ≤ a → a < hi → ¬ C.L.InFootprint a) :
    WindowUntouchedDespiteFailures World lo hi b := by
  by_cases hlh : hi ≤ lo
  · exact failingWindowUntouched_empty World lo hi hlh _
  -- As in `windowUntouched_of_check`: unwrap the block, move its run to the erasure, apply the
  -- theorem on checked code, and move the second run back.
  have hE : RomEntry C.L (C.L.entryD lo hi) :=
    ⟨fun ro hr => ⟨hv ro hr, entryD_rom C.L lo hi ro hr⟩, entryD_tab C.L lo hi⟩
  have key (P : Precompiles) (st : EvmState) (hh : st.halted = none) (hw : World st.env) :=
    failingWindow_of_check P C p _ R hret h n hs lo hi hfp (entryD_window C.L lo hi hlh) st.env
      _ _ st (inv_entry C.L _ hE st hh (hW _ hw))
  refine ⟨fun P st V' st' o hh hw hr => ?_, fun P st₁ st₂ hh hw hag V' st₁' o hr => ?_⟩
  · cases hr with
    | block hr => exact (key P st hh hw).1 _ _ _ ((step_block hb [] _ _ _ _ _).mp hr)
  · cases hr with
    | block hr =>
        obtain ⟨V'', st₂', hr₂, hh₂⟩ :=
          (key P st₁ hh hw).2 st₂ hag _ _ _ ((step_block hb [] _ _ _ _ _).mp hr)
        exact ⟨_, st₂', Step.block ((step_block hb [] _ _ _ _ _).mpr hr₂), hh₂⟩

/-! ### What the generator must establish -/

/-- **The footprint of a layout made from a table misses a window that every entry misses**: the
    test runs over the table, so the generator can compute it. Gives the field
    `MainChecked.footprint`. -/
theorem footprint_ofRegions (rs : List (RegionName × Region)) (rom : Option Rom)
    (h : rs.all (fun p => decide (p.2.base + 32 * p.2.words < 2 ^ 32)) = true) (lo hi : Nat)
    (hm : rs.all (fun p => decide (hi ≤ p.2.base ∨ p.2.base + 32 * p.2.words ≤ lo)) = true)
    (a : Nat) (h1 : lo ≤ a) (h2 : a < hi) : ¬ (Layout.ofRegions rs rom h).InFootprint a := by
  -- Strategy: a name either is in the table, where `hm` speaks of its entry, or has no word.
  rintro ⟨r, hb, he⟩
  simp only [Layout.ofRegions] at hb he
  cases hl : rs.lookup r with
  | none => simp [hl] at hb he
  | some g =>
      have hg : (r, g) ∈ rs := by
        clear h hm hb he
        induction rs with
        | nil => simp at hl
        | cons p rs ih =>
            by_cases hp : r == p.1
            · simp only [List.lookup, hp, Option.some.injEq] at hl
              rw [beq_iff_eq] at hp; subst hl; subst hp; exact List.mem_cons_self
            · simp only [List.lookup, hp] at hl; exact List.mem_cons_of_mem _ (ih hl)
      have := of_decide_eq_true (List.all_eq_true.mp hm _ hg)
      simp only [hl, Option.getD_some] at hb he this
      omega

/-- **What the generator must establish about its output for `memory_safe`** (SPEC §12.1; five
    facts). Each is established by a check the generator runs on its own output, or by how
    it builds the block. -/
structure MainChecked (I : Midfall.Spec.GenInput) (A : Midfall.Spec.Artifacts) : Prop where
  /-- The main block is the helper table's definitions and the erasure of the code
      (PLAN §3 decision 40). -/
  block     : IsBlockOf A.ctx.F A.code A.main
  /-- The check accepts the code from the shell's entry scope and the entry state in which neither
      the window `[0x80, I.layoutBase)` nor the read-only region is meaningful (`Layout.entryD`;
      PLAN §3 decision 38). -/
  checked   : ∃ R, checkL A.ctx none
    { ns := ["vk", "shell_selector"], K := [], D := A.ctx.L.entryD 0x80 I.layoutBase, clean := true,
      flags := [] } 0 A.code = .ok R
  /-- The precompile call sites of the code are numbered `0, 1, …` in program order. -/
  sites     : ∃ n, sitesL A.code 0 = some n
  /-- No region of the layout meets the window. -/
  footprint : ∀ a, 0x80 ≤ a → a < I.layoutBase → ¬ A.ctx.L.InFootprint a
  /-- The read-only region, if there is one, is the key: its address variable is `vk` and its
      payload is the one printed in the key contract. With `Linked` this gives the content of the
      region after the load. -/
  rom       : ∀ ro, A.ctx.L.rom = some ro → ro.var = "vk" ∧ ro.bytes = A.payload

/-- **`memory_safe` from what the generator establishes.** Reading guide:
    * Statement: if every output of `gen` satisfies `MainChecked`, then `gen` satisfies the
      proposed statement `Midfall.Statements.MemorySafe`: on every input it accepts, in every
      chain state where the verifier is linked to its key contract, the main assembly block
      neither changes nor depends on the bytes of `[0x80, I.layoutBase)`.
    * Hypotheses: `h`, the five facts of `MainChecked` for each output. `Linked` is part of the
      statement proved; only its clause on the code is used.
    * It does not say: that a given generator establishes them (that is the generator's proof);
      anything about the first assembly block or about solc.
    * Proof: `windowUntouched_of_check_kill` at `lo = 0x80`, `hi = I.layoutBase`.
    * Used by: the proof of `memory_safe` for the certified generator. -/
theorem memorySafe_of (gen : Midfall.Generator)
    (h : ∀ H I A, gen H I = .ok A → MainChecked I A) : Midfall.Statements.MemorySafe gen := by
  intro H I A hA
  obtain ⟨hb, ⟨R, hc⟩, ⟨n, hs⟩, hfp, hrom⟩ := h H I A hA
  refine windowUntouched_of_check_kill A.ctx (Midfall.Spec.Linked A) (fun W hL ro hr => ?_)
    (fun ro hr => (hrom ro hr).1) A.code A.main hb 0x80 I.layoutBase R hc n hs hfp
  rw [hL.code, (hrom ro hr).2]; rfl

/-- **`MemorySafeDespiteFailures` from what the generator establishes.** Reading guide:
    * Statement: if every output of `gen` satisfies `MainChecked` and has a main code that ends with
      a `return`, then on every input that `gen` accepts, in every chain state where the verifier is
      linked to its key contract, the main assembly block neither changes nor depends on the bytes
      of `[0x80, I.layoutBase)`, whichever precompile calls fail.
    * Hypotheses: `h`, the facts for each output. The second is the one that `memorySafe_of` does
      not need.
    * It does not say: that a given generator establishes them.
    * Proof: `failingWindowUntouched_of_check_kill` at `lo = 0x80`, `hi = I.layoutBase`.
    * Used by: `Midfall.Proofs.gen_memorySafeDespiteFailures`. -/
theorem memorySafeDespiteFailures_of (gen : Midfall.Generator)
    (h : ∀ H I A, gen H I = .ok A → MainChecked I A ∧ EndsRet A.code) :
    Midfall.Statements.MemorySafeDespiteFailures gen := by
  intro H I A hA
  obtain ⟨⟨hb, ⟨R, hc⟩, ⟨n, hs⟩, hfp, hrom⟩, hret⟩ := h H I A hA
  refine failingWindowUntouched_of_check_kill A.ctx (Midfall.Spec.Linked A)
    (fun W hL ro hr => ?_) (fun ro hr => (hrom ro hr).1) A.code A.main hb hret 0x80 I.layoutBase R
    hc n hs hfp
  rw [hL.code, (hrom ro hr).2]; rfl

/-- **A call to a linked verifier starts in a linked chain state.** `Shell.callState` changes the
    calldata, the value sent and the hash of the chain state `W`, none of which `Linked` reads. So
    `MemorySafe` applies to every call `Lowering` speaks about. -/
theorem linked_callState {A : Midfall.Spec.Artifacts} {W : ExecEnv}
    (h : Midfall.Spec.Linked A W) (H : Midfall.Halo2.Hash) (call : Midfall.Spec.Call) :
    Midfall.Spec.Linked A (Midfall.Spec.Shell.callState W H call).env :=
  ⟨h.code, h.notOne⟩

end Midfall.Proofs.Lowering
