import Midfall.Proofs.Lowering.Block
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
* `MainChecked I A`: the five facts about the generator's output that `memory_safe` needs.

## Main statements
* `post_halted`: two runs that end as the same `Post` says end with the same outcome and the same
  `halted` field.
* `window_of_check`: for checked code whose footprint and meaningful start slots miss the window,
  (i) every run keeps the window's bytes, (ii) a start state that differs only in the window has a
  run with the same outcome and the same `halted` field.
* `windowUntouched_of_check`: the statement `Midfall.WindowUntouched lo hi b` for every main block
  `b` (the helper table's definitions and the erasure of code checked from the shell's entry
  scope `vk`, `shell_selector`).
* `windowUntouched_empty`: an empty window (`hi ≤ lo`) is left alone by every block.
* `windowUntouched_of_check_kill`: the statement for code checked from the entry state that kills
  the window, `DSet.all.kill lo hi`.
* `memorySafe_of`: a generator whose every output satisfies `MainChecked` satisfies the proposed
  statement `Midfall.Statements.MemorySafe`.

## Proof strategy
(i) is the frame of the soundness theorem (`MemKeep`, carried by `Sound1`), read on the window.
(ii) is soundness applied twice with the same store and variables: the invariant holds at both
start states, since the meaningful slots' bytes are outside the window (`Word.loadWord_congr`);
so every run from the first and some run from the second both end as the one meaning says, and
`Post` fixes the outcome and the `halted` field (`post_halted`). The statement form unwraps the
Yul block (`Step.block`), moves the run of the block's statements to a run of the erasure with the
table's scope innermost (`step_block`, where the helpers resolve by `FunsOk.of_scope`), and starts
the check from the store read off memory (`Store.ofMem`), which satisfies the invariant for any
start memory. The killing entry state meets the slot hypothesis by `DSet.has_kill`, except for an
empty window, which `windowUntouched_empty` covers: two states that agree outside no byte are
equal. `memorySafe_of` is `windowUntouched_of_check_kill` at `[0x80, I.layoutBase)`.

## Assumptions
For the statement form: the block has the shape `IsBlockOf` (decision 40), and the layout has no
read-only region (see `windowUntouched_of_check`).

## References
SPEC §5.6 (the invariant gains "memory outside the layout's slots is unchanged"), §12.1 (the
memory-safe promise, `memory_safe`, `WindowUntouched`); PLAN §3 decisions 33, 34, 38, 40.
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
  rintro st₂ ⟨heq, hout⟩ V' st' o hr
  have hI₂ : Inv C.L env S σ V st₂ := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
    have hh : st₂.halted = st.halted := by rw [heq]
    have he : st₂.env = st.env := by rw [heq]
    -- A byte of a meaningful slot is outside the window, hence the same at both states.
    have hsame : ∀ r i, S.D.has C.L r i = true → ∀ k < 32,
        st₂.memory (C.L.addr r i + k) = st.memory (C.L.addr r i + k) := fun r i hri k hk => by
      have hd := hD r i hri
      simp only [ivDisjoint, Bool.or_eq_true, decide_eq_true_eq] at hd
      exact hout _ (by omega)
    refine ⟨h1, h2, h3, ⟨fun r i hri => ?_, fun ro hr i hi hri k hk => ?_⟩, hh.trans h5,
      he.trans h6, h7, h8⟩
    · rw [← h4.1 r i hri]
      exact Word.loadWord_congr _ _ _ fun k hk => hsame r i hri k hk
    · rw [hsame _ _ hri k hk]; exact h4.2 ro hr i hi hri k hk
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

/-- **The memory-window statement for a main block.** Reading guide:
    * Statement: `Midfall.WindowUntouched lo hi b` for every main block `b` of the code `p`
      (`IsBlockOf C.F p b`: the helper table's definitions and the erasure of `p`,
      interleaved in any way): the Yul block `b`, run with no function in scope from the shell's
      entry variables, never changes a byte of `[lo, hi)`, and how it ends does not depend on
      those bytes (in the world of `Midfall.Spec.Contract.Accepts`, for every precompile
      function). This is the shape of the generated main block, `Artifacts.main`.
    * Hypotheses: `hb`, that `b` is a main block for the table and the code; the check accepts `p`
      from the entry scope `vk`, `shell_selector`, with no known values, clean, no flags, and any
      set `D` of meaningful slots whose bytes miss the window (`hD`; for example `DSet.all.kill lo
      hi`, which kills every slot touching the window, see `windowUntouched_of_check_kill`); the
      layout has no read-only region (`hRom`: with one, the invariant at the start needs the code at
      the key's address to be the generated payload, and `WindowUntouched` quantifies over every
      chain state; `window_of_check`, which takes the invariant as a hypothesis, has no such
      restriction); the sites are `0 … n-1`; the footprint misses the window (`hfp`). The helpers
      need no hypothesis: the block defines them, and in the scope it hoists each one resolves to
      its printed declaration (`FunsOk.of_scope`). The earlier form, for the bare erasure with an
      empty table, is the case `b = emitL p`, `C.F = []`.
    * It does not say: anything about the first assembly block, or about a block that is not of
      the shape `IsBlockOf`.
    * Used by `windowUntouched_of_check_kill`. -/
theorem windowUntouched_of_check (C : Ctx) (hRom : C.L.rom = none)
    (p : List ACode) (b : List (Stmt EVM.Op)) (hb : IsBlockOf C.F p b) (D : DSet)
    (R : CRes) (h : checkL C none ⟨["vk", "shell_selector"], [], D, true, []⟩ 0 p = .ok R)
    (n : Nat) (hs : sitesL p 0 = some n) (lo hi : Nat)
    (hfp : ∀ a, lo ≤ a → a < hi → ¬ C.L.InFootprint a)
    (hD : ∀ r i, D.has C.L r i = true → ivDisjoint (C.L.addr r i, 32) (lo, hi - lo) = true) :
    WindowUntouched lo hi b := by
  -- Strategy: (1) the invariant at any start state, with the store read off its memory; (2) unwrap
  -- the block, move its run to the erasure in the table's scope (`step_block`) and apply
  -- `window_of_check` there, the helpers being in scope by `FunsOk.of_scope`; (3) move the run
  -- from the second state back to the block and wrap it.
  -- (1)
  have hI : ∀ st : EvmState, st.halted = none →
      Inv C.L st.env ⟨["vk", "shell_selector"], [], D, true, []⟩
        (Store.ofMem C.L st.memory) (Midfall.Spec.Shell.entryVars st.env) st :=
    fun st hh => ⟨entryVars_names _, (by decide : ["vk", "shell_selector"].Nodup),
      fun _ _ h => by simp [look] at h, ⟨fun _ _ _ => rfl, RomMem.none hRom _ _⟩, hh, rfl,
      ⟨fun _ => rfl, fun _ _ hx => by cases hx⟩, fun _ hr => by rw [hRom] at hr; cases hr⟩
  refine ⟨fun P st V' st' o hh hr => ?_, fun P st₁ st₂ hh hag V' st₁' o hr => ?_⟩
  -- (2)
  · cases hr with
    | block hr =>
        exact (window_of_check P C p _ R h n hs lo hi hfp hD st.env [scopeOf C.F]
          (FunsOk.of_scope C.F []) _ _ st (hI st hh)).1 _ _ _
          ((step_block hb [] _ _ _ _ _).mp hr)
  · cases hr with
    | block hr =>
        obtain ⟨V'', st₂', hr₂, hh₂⟩ := (window_of_check P C p _ R h n hs lo hi hfp hD
          st₁.env [scopeOf C.F] (FunsOk.of_scope C.F []) _ _ st₁ (hI st₁ hh)).2 st₂ hag _ _ _
          ((step_block hb [] _ _ _ _ _).mp hr)
        -- (3)
        exact ⟨_, st₂', Step.block ((step_block hb [] _ _ _ _ _).mpr hr₂), hh₂⟩

/-- **An empty window is left alone by every block.** Reading guide:
    * Statement: if `hi ≤ lo`, then `Midfall.WindowUntouched lo hi b` holds for every Yul block `b`.
    * Why: the window has no byte, so (a) says nothing, and two start states that agree outside it
      agree everywhere, hence are equal, and the given run is a run from the second state.
    * It does not say: anything about `b`.
    * Used by `windowUntouched_of_check_kill` (the `pin` layout's window, `[0x80, 0x80)`, is
      empty). -/
theorem windowUntouched_empty (lo hi : Nat) (hlh : hi ≤ lo) (b : Block EVM.Op) :
    WindowUntouched lo hi b := by
  refine ⟨fun _ _ _ _ _ _ _ a h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (by omega), ?_⟩
  rintro P st₁ st₂ _ ⟨heq, hout⟩ V' st₁' o hr
  have hm : st₂.memory = st₁.memory := funext fun a => hout a (by omega)
  rw [hm] at heq
  subst heq
  exact ⟨V', st₁', hr, rfl⟩

/-- **The memory-window statement from the killing entry state.** Reading guide:
    * Statement: `Midfall.WindowUntouched lo hi b` for every main block `b` of the code `p`
      (`IsBlockOf C.F p b`) when the check accepts `p` from the entry scope `vk`,
      `shell_selector`, with no known values, clean, no flags, and the meaningful slots
      `DSet.all.kill lo hi` (every slot except those touching the window; PLAN §3 decision 38).
    * Hypotheses: as `windowUntouched_of_check` (`hRom`, `hb`, `hs`, `hfp`), whose slot hypothesis
      `hD` this entry state meets (`DSet.has_kill`) when the window is not empty. An empty window
      is covered by `windowUntouched_empty`.
    * It does not say: anything beyond `windowUntouched_of_check`.
    * Used by `memorySafe_of`, with `lo = 0x80` and `hi` the layout's base. -/
theorem windowUntouched_of_check_kill (C : Ctx)
    (hRom : C.L.rom = none) (p : List ACode)
    (b : List (Stmt EVM.Op)) (hb : IsBlockOf C.F p b) (lo hi : Nat) (R : CRes)
    (h : checkL C none ⟨["vk", "shell_selector"], [], DSet.all.kill lo hi, true, []⟩ 0 p = .ok R)
    (n : Nat) (hs : sitesL p 0 = some n) (hfp : ∀ a, lo ≤ a → a < hi → ¬ C.L.InFootprint a) :
    WindowUntouched lo hi b := by
  by_cases hlh : hi ≤ lo
  · exact windowUntouched_empty lo hi hlh _
  · refine windowUntouched_of_check C hRom p b hb _ R h n hs lo hi hfp fun r i hri => ?_
    rw [DSet.has_kill, DSet.has_all, Bool.true_and, decide_eq_false hlh, Bool.false_or] at hri
    exact hri

/-! ### What the generator must establish -/

/-- **What the generator must establish about its output for `memory_safe`** (SPEC §12.1; five
    facts). Each is established by a check the generator runs on its own output, or by how
    it builds the block. -/
structure MainChecked (I : Midfall.Spec.GenInput) (A : Midfall.Spec.Artifacts) : Prop where
  /-- The main block is the helper table's definitions and the erasure of the code
      (PLAN §3 decision 40). -/
  block     : IsBlockOf A.ctx.F A.code A.main
  /-- The check accepts the code from the shell's entry scope and the entry state that kills the
      window `[0x80, I.layoutBase)` (PLAN §3 decision 38). -/
  checked   : ∃ R, checkL A.ctx none
    ⟨["vk", "shell_selector"], [], DSet.all.kill 0x80 I.layoutBase, true, []⟩ 0 A.code = .ok R
  /-- The precompile call sites of the code are numbered `0, 1, …` in program order. -/
  sites     : ∃ n, sitesL A.code 0 = some n
  /-- No region of the layout meets the window. -/
  footprint : ∀ a, 0x80 ≤ a → a < I.layoutBase → ¬ A.ctx.L.InFootprint a
  /-- The layout has no read-only region. With one, the block's behaviour depends on the code at
      the key's address, on which `Midfall.WindowUntouched` assumes nothing (see
      `windowUntouched_of_check`). -/
  noRom     : A.ctx.L.rom = none

/-- **`memory_safe` from what the generator establishes.** Reading guide:
    * Statement: if every output of `gen` satisfies `MainChecked`, then `gen` satisfies the
      proposed statement `Midfall.Statements.MemorySafe`: on every input it accepts, the main
      assembly block neither changes nor depends on the bytes of `[0x80, I.layoutBase)`.
    * Hypotheses: `h`, the five facts of `MainChecked` for each output; none on the world.
    * It does not say: that a given generator establishes them (that is the generator's proof);
      anything about the first assembly block or about solc.
    * Proof: `windowUntouched_of_check_kill` at `lo = 0x80`, `hi = I.layoutBase`.
    * Used by: the proof of `memory_safe` for the certified generator. -/
theorem memorySafe_of (gen : Midfall.Generator)
    (h : ∀ H I A, gen H I = .ok A → MainChecked I A) : Midfall.Statements.MemorySafe gen := by
  intro H I A hA
  obtain ⟨hb, ⟨R, hc⟩, ⟨n, hs⟩, hfp, hRom⟩ := h H I A hA
  exact windowUntouched_of_check_kill A.ctx hRom A.code A.main hb 0x80 I.layoutBase R hc n hs hfp

end Midfall.Proofs.Lowering
