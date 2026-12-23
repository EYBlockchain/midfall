import Midfall.Proofs.Lowering.Shell.Facts
import Midfall.Proofs.Lowering.Shell.Walk

/-!
# Midfall.Proofs.Lowering.Shell.Blocks: the two generated blocks run as their meaning

## Purpose
The walk of the shell leaves one question: do the two generated blocks, run one after the other,
return `true`? This file answers it from the meaning of the annotated code, in the ordinary world
and in the world where precompile calls may fail. Layer: the lowering proofs (SPEC §3, §12).

## Main definitions
None.

## Main statements
* `meaningRun_of_shape`: when the first block is one guard, the meaning of the contract is a test
  of the guard's condition, then the meaning of the main code.
* `meaningAccepts_iff`: when such a contract's meaning accepts.
* `main_triple`: `holds_block` for the main block, from any state the first block may leave.
* `blocks_sound`: if the blocks return `true` in a world, the meaning returns 1 at one of its
  oracles, with the failure ghost at 0.
* `blocks_complete`: if the meaning returns 1 in the ordinary world, the blocks return `true`.

## Proof strategy
The first block is an `if` whose condition is a checked expression: it evaluates to its meaning
and changes neither memory nor the environment (`Inv.eok`). So the main block starts from the
memory the shell left, where the invariant holds for the store read off that memory (`inv_entry`),
and `holds_block` applies.

## Assumptions
None beyond the facts `HeadChecked` and `MainChecked`.

## Not covered
A first block that writes memory or makes a call: the field `HeadChecked.shape` excludes it.

## References
SPEC §5.6, §12. `Midfall.Proofs.Lowering.Block` (`holds_block`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul
open Midfall.Spec (Artifacts Call GenInput)

/-- **The meaning of a contract whose first block is one guard**: reject unless the condition is
    0, then the main code from the same store. Used by the three shell theorems. -/
theorem meaningRun_of_shape {A : Artifacts} {e : AExpr} (h : A.headCode = [.ifNZ e [.revert0]])
    (fmp : U256) (W : ExecEnv) (P : Precompiles) (H : Midfall.Halo2.Hash) (call : Call) :
    Midfall.Spec.Meaning.run A fmp W P H call =
      if e.eval (Midfall.Spec.Shell.callState W H call).env Midfall.Spec.Shell.headVars
          (Midfall.Spec.Shell.entryStore A.ctx.L fmp) = 0
      then semL A.ctx (Midfall.Spec.Shell.callState W H call).env (Oracle.ordinary P) A.code
        (Midfall.Spec.Shell.entryVars W) (Midfall.Spec.Shell.entryStore A.ctx.L fmp)
      else .reject := by
  simp only [Midfall.Spec.Meaning.run, h, semL, ACode.sem]
  generalize e.eval _ _ _ = v
  by_cases hv : v = 0 <;>
    simp only [ne_eq, hv, not_true_eq_false, not_false_eq_true, ite_true, ite_false, blockRes]

/-- **When the meaning accepts**, for a contract whose first block is one guard: the calldata
    selects `verifyProof`, the guard's condition is 0, and the main code returns the word 1. Used by
    the three shell theorems and by `decoder_of_shape`. -/
theorem meaningAccepts_iff {A : Artifacts} {e : AExpr} (h : A.headCode = [.ifNZ e [.revert0]])
    (fmp : U256) (W : ExecEnv) (P : Precompiles) (H : Midfall.Halo2.Hash) (call : Call) :
    Midfall.Spec.Meaning.Accepts A fmp W P H call ↔
      Midfall.Spec.Shell.Selects call.calldata ∧
      e.eval (Midfall.Spec.Shell.callState W H call).env Midfall.Spec.Shell.headVars
        (Midfall.Spec.Shell.entryStore A.ctx.L fmp) = 0 ∧
      ∃ σ, semL A.ctx (Midfall.Spec.Shell.callState W H call).env (Oracle.ordinary P) A.code
        (Midfall.Spec.Shell.entryVars W) (Midfall.Spec.Shell.entryStore A.ctx.L fmp) =
          .returned 1 σ := by
  have hw : ∀ w : U256, Bytes.wordBytes w = Midfall.Spec.abiTrue ↔ w = 1 :=
    fun w => ⟨fun h => Bytes.wordBytes_inj h, fun h => h ▸ rfl⟩
  rw [Midfall.Spec.Meaning.Accepts, meaningRun_of_shape h]
  simp only [hw]
  refine and_congr Iff.rfl ?_
  split
  · next h0 =>
      exact ⟨fun ⟨w, σ, h1, h2⟩ => ⟨h0, σ, h2 ▸ h1⟩, fun ⟨_, σ, h1⟩ => ⟨1, σ, h1, rfl⟩⟩
  · next h0 => exact ⟨fun ⟨_, _, h1, _⟩ => (by cases h1), fun ⟨h1, _⟩ => absurd h1 h0⟩

/-- A checked guard has a checked condition. -/
theorem guard_ok {C : Ctx} {fs : Option (List String)} {S : SState} {k : Nat} {e : AExpr}
    {b p : List ACode} {R : CRes} (h : checkL C fs S k (.ifNZ e b :: p) = .ok R) :
    e.ok C.L S = true := by
  simp only [checkL] at h
  obtain ⟨R1, h1, -⟩ := bindE_ok h
  have h1 := atE_ok h1
  rw [ACode.check] at h1
  by_contra hne
  rw [Bool.not_eq_true] at hne
  simp only [hne, Bool.not_false, ite_true] at h1
  exact fail_ne h1

/-- **The first block, then anything.** Reading guide:
    * Statement: let the block be one guard whose condition always evaluates to `v` (`he`). Then
      the block, followed by `K`, accepts (1) only if `v` is 0 and `K` holds, with the starting
      variables, at some state with the same memory, environment and halt status; and (2)
      if `v` is 0 and `K` holds at every such state.
    * Why "some" and "every": reading memory counts the words read, so the condition's evaluation
      may change that count, and nothing else. What follows does not depend on it.
    * Used by `blocks_sound` and `blocks_complete`. -/
theorem accK_head {c : ExternalCalls} {g : ExternalGas} {funs : FunEnv (DG c g)} {V : Vars}
    {st : EvmState} {e : Expr EVM.Op} {v : U256} (he : EOk ([] :: funs) V st e v)
    {K : VEnv (DG c g) → EvmState → Prop} :
    (AccK funs V st [.block [.cond e [revertYul]]] K → v = 0 ∧ ∃ st', Same st st' ∧ K V st') ∧
    (v = 0 → (∀ st', Same st st' → K V st') → AccK funs V st [.block [.cond e [revertYul]]] K) := by
  -- Strategy: unfold the block and the `if`; the taken branch reverts, the other one ends at a
  -- state `K` speaks about.
  have hr : restore (D := DG c g) V V = V := by simp [restore]
  rw [accK_block]
  show (AccK ([] :: funs) V st [.cond e [revertYul]] _ → _) ∧
    (_ → _ → AccK ([] :: funs) V st [.cond e [revertYul]] _)
  rw [accK_cons]
  simp only [accK_nil]
  constructor
  · rintro (⟨V', st', h, ht⟩ | ⟨V', st', h, hk⟩)
    · cases h with
      | ifTrue _ _ h3 => exact absurd ht (step_revertBlock h3).2
      | ifHalt h1 => obtain ⟨_, h1, _⟩ := (he st (Same.refl st)).1 _ h1; cases h1
    · cases h with
      | ifTrue _ _ h3 => cases (step_revertBlock h3).1
      | ifFalse h1 h2 =>
          obtain ⟨_, h1, hs⟩ := (he st (Same.refl st)).1 _ h1
          cases h1
          rw [hr] at hk
          exact ⟨h2, _, hs, hk⟩
  · intro hv hK
    obtain ⟨st', h1, hs⟩ := (he st (Same.refl st)).2
    exact Or.inr ⟨V, st', Step.ifFalse h1 hv, by rw [hr]; exact hK _ hs⟩

/-! ### The two blocks -/

section
variable {I : GenInput} {A : Artifacts} {fmp : U256} {W : ExecEnv} {H : Midfall.Halo2.Hash}
  {call : Call}

/-- **The invariant holds when the first block starts**, for the store read off memory. As
    `inv_entry`, for the scope without `vk`. The clause on the read-only region's address variable
    is vacuous: that variable is `vk` (`MainChecked.rom`), which is not bound yet. -/
theorem inv_headEntry (hm : MainChecked I A) :
    Inv A.ctx.L (shellState fmp W H call).env
      { ns := ["shell_selector"], K := [], D := A.ctx.L.entryD 0 0, clean := true, flags := [] }
      (Midfall.Spec.Shell.entryStore A.ctx.L fmp) Midfall.Spec.Shell.headVars
      (shellState fmp W H call) := by
  refine ⟨rfl, (by decide : ["shell_selector"].Nodup), fun _ _ h => by simp [look] at h,
    ⟨fun _ _ _ => rfl, fun ro hr i hi hD => ?_, fun t ht i v hv hD => ?_⟩, rfl, rfl,
    ⟨fun _ => rfl, fun _ _ hx => by cases hx⟩, fun ro hr hx => ?_⟩
  · exact absurd ((entryD_rom _ 0 0 ro hr i hi).symm.trans hD) (by decide)
  · exact absurd ((entryD_tab _ 0 0 t ht i (List.getElem?_eq_some_iff.mp hv).1).symm.trans hD)
      (by decide)
  · rw [(hm.rom ro hr).1] at hx; simp at hx

/-- **The main block from any state the first block may leave.** At a world `w` and one of its
    oracles `ω`: every run of the main block ends as the meaning of the main code says, from the
    store the shell handed over, at some oracle of the world; and one run exists. It is
    `holds_block` at the shell's entry state. -/
theorem main_triple (w : World) (hm : MainChecked I A) (hl : Midfall.Spec.Linked A W) {R : CRes}
    (hR : checkL A.ctx none
      { ns := ["vk", "shell_selector"], K := [], D := A.ctx.L.entryD 0x80 I.layoutBase,
        clean := true, flags := [] } 0 A.code = .ok R)
    {n : Nat} (hn : sitesL A.code 0 = some n) {ω : Oracle} (hω : w.Adm ω) {st' : EvmState}
    (hs : Same (shellState fmp W H call) st') (funs : FunEnv (DG w.calls w.gas)) :
    TT funs (Midfall.Spec.Shell.entryVars st'.env) st' (.stmt (.block A.main)) fun _ st1 o =>
      ∃ Vb ω', w.Adm ω' ∧ Post A.ctx.L (Midfall.Spec.Shell.callState W H call).env none 2
        (semL A.ctx (Midfall.Spec.Shell.callState W H call).env ω' A.code
          (Midfall.Spec.Shell.entryVars W) (Midfall.Spec.Shell.entryStore A.ctx.L fmp))
        R Vb st1 o := by
  -- Strategy: `inv_entry` at `st'`, whose memory and environment are those of `shellState`.
  have hE : RomEntry A.ctx.L (A.ctx.L.entryD 0x80 I.layoutBase) :=
    ⟨fun ro hr => ⟨(hm.rom ro hr).1, entryD_rom _ _ _ ro hr⟩, entryD_tab _ _ _⟩
  have henv : st'.env = (Midfall.Spec.Shell.callState W H call).env := hs.2.1
  have hrom : RomLinked A.ctx.L st'.env := fun ro hr => by
    rw [henv, (linked_callState hl H call).code, (hm.rom ro hr).2]; rfl
  have hI := inv_entry A.ctx.L _ hE st' hs.2.2 hrom
  rw [show Store.ofMem A.ctx.L st'.memory = Midfall.Spec.Shell.entryStore A.ctx.L fmp by
    rw [hs.1]; rfl] at hI
  have T := holds_block w A.ctx A.code A.main hm.block _ R hR n hn st'.env funs _ _ st' ω hω hI
  rw [henv] at T ⊢
  exact T.conseq fun _ _ _ ⟨Vb, _, ⟨ω', hω', _, hp⟩, _⟩ => ⟨Vb, ω', hω', hp⟩

/-- **If the two blocks return `true`, so does the meaning.** Reading guide:
    * Statement: in a world `w` (the ordinary one, or the one where calls may fail), let the two
      blocks return `true`. Then the first block's condition is 0, and at some oracle of `w` the
      meaning of the main code returns the word 1, with the failure ghost at 0.
    * Hypotheses: `hm`, `h`, the facts about the two blocks; `he` names the first block's
      condition; `hl`, the deployed key is the one the immutable points to; `hw`, `w` has an oracle.
    * It does not say: which oracle. In the ordinary world there is one, `Oracle.ordinary P`.
    * Used by `shell_lowering` (left to right) and `shell_failure_monotone`. -/
theorem blocks_sound (w : World) (hw : ∃ ω, w.Adm ω) (hm : MainChecked I A) (h : HeadChecked A)
    {e : AExpr} (he : A.headCode = [.ifNZ e [.revert0]]) (hl : Midfall.Spec.Linked A W)
    (hacc : BlocksAccept w.calls w.gas A (shellState fmp W H call)) :
    e.eval (Midfall.Spec.Shell.callState W H call).env Midfall.Spec.Shell.headVars
        (Midfall.Spec.Shell.entryStore A.ctx.L fmp) = 0 ∧
      ∃ ω σ', w.Adm ω ∧ σ' ghost = 0 ∧
        semL A.ctx (Midfall.Spec.Shell.callState W H call).env ω A.code
          (Midfall.Spec.Shell.entryVars W) (Midfall.Spec.Shell.entryStore A.ctx.L fmp) =
            .returned 1 σ' := by
  -- Strategy: `accK_head` for the first block; `main_triple` for the main block, whose `Post`
  -- leaves only a return of the word 1.
  obtain ⟨R, hR⟩ := h.checked
  obtain ⟨R', hR'⟩ := hm.checked
  obtain ⟨n, hn⟩ := hm.sites
  obtain ⟨ω, hω⟩ := hw
  rw [he] at hR
  rw [BlocksAccept, show A.headGuard = [.cond e.toYul [revertYul]] by rw [h.block, he]; rfl] at hacc
  obtain ⟨hv, st', hs, hK⟩ := (accK_head ((inv_headEntry hm).eok _ (guard_ok hR))).1 hacc
  refine ⟨hv, ?_⟩
  rw [accK_cons] at hK
  rcases hK with ⟨V1, st1, hr, ht⟩ | ⟨V1, st1, _, hk⟩
  swap
  · rw [accK_nil] at hk; exact hk.elim
  obtain ⟨Vb, ω', hω', hp⟩ := (main_triple w hm hl hR' hn hω hs _).1 _ _ _ hr
  revert hp
  generalize hm' : semL A.ctx _ ω' A.code _ _ = m
  cases m with
  | next => rintro ⟨h, _⟩; cases h
  | «leave» => rintro ⟨h, _⟩; cases h
  | reject => rintro ⟨_, h⟩; rw [Rejected, ht] at h; cases h
  | returned v σ' =>
      rintro ⟨_, h, hg⟩
      rw [ht] at h
      have hv : (1 : U256) = v := Bytes.wordBytes_inj (Prod.mk.inj (Option.some.inj h)).2
      exact ⟨ω', σ', hω', hg, by rw [hm', hv]⟩

/-- **If the meaning returns the word 1, the two blocks return `true`** in the ordinary world.
    Hypotheses: as `blocks_sound`, with the first block's condition 0 (`hv`) and the meaning's
    result (`hr`). It holds in the ordinary world only: where calls may fail, the meaning has many
    results. Used by `shell_lowering` (right to left). -/
theorem blocks_complete (P : Precompiles) (hm : MainChecked I A) (h : HeadChecked A)
    {e : AExpr} (he : A.headCode = [.ifNZ e [.revert0]]) (hl : Midfall.Spec.Linked A W)
    (hv : e.eval (Midfall.Spec.Shell.callState W H call).env Midfall.Spec.Shell.headVars
      (Midfall.Spec.Shell.entryStore A.ctx.L fmp) = 0) {σ' : Store}
    (hr : semL A.ctx (Midfall.Spec.Shell.callState W H call).env (Oracle.ordinary P) A.code
      (Midfall.Spec.Shell.entryVars W) (Midfall.Spec.Shell.entryStore A.ctx.L fmp) =
        .returned 1 σ') :
    BlocksAccept (ordinaryCalls P) ExternalGas.any A (shellState fmp W H call) := by
  -- Strategy: `accK_head`; then the run `main_triple` gives ends as the meaning says.
  obtain ⟨R, hR⟩ := h.checked
  obtain ⟨R', hR'⟩ := hm.checked
  obtain ⟨n, hn⟩ := hm.sites
  rw [he] at hR
  rw [BlocksAccept, show A.headGuard = [.cond e.toYul [revertYul]] by rw [h.block, he]; rfl]
  refine (accK_head ((inv_headEntry hm).eok _ (guard_ok hR))).2 hv fun st' hs => ?_
  obtain ⟨V1, st1, o, hrun, Vb, ω', hω', hp⟩ :=
    (main_triple (World.ordinaryAny P) hm hl hR' hn (ω := Oracle.ordinary P) rfl hs [[], [], []]).2
  have hω' : ω' = Oracle.ordinary P := hω'
  subst hω'
  rw [hr] at hp
  obtain ⟨rfl, ht, -⟩ := hp
  exact accK_cons.2 (Or.inl ⟨V1, st1, hrun, ht⟩)

end

end Midfall.Proofs.Lowering
