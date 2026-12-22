import Midfall.Statements
import Midfall.Proofs.Lowering.MayFail
import Midfall.Proofs.Lowering.Shell.Blocks
import Midfall.Proofs.Lowering.Shell.AllRuns

/-!
# Midfall.Proofs.Lowering.Main: the whole contract runs as its meaning

## Purpose
The generator's contract is solc's shell around two generated assembly blocks. This file proves, for
every output that satisfies the facts `GenFacts`, that the contract as a whole behaves as the
meaning of its annotated code says, and derives five of the ten statements of
`Midfall.Statements` for every generator whose outputs satisfy those facts. Layer: the lowering
proofs (SPEC §3, §12).

## Main definitions
None.

## Main statements
* `shell_lowering`: the contract returns `true` exactly when the call carries no value and the
  meaning accepts.
* `shell_failure_monotone`: if it can return `true` when precompile calls may fail, it returns
  `true` when they do not.
* `guard_rejects`: with the free-memory pointer above the base of the `raised` layout, the meaning
  accepts nothing.
* `lowering_of_facts`, `everyRunAgrees_of_facts`, `failureMonotone_of_facts`,
  `guardFailsClosed_of_facts`, `memorySafe_of_facts`: the statements `Lowering`, `EveryRunAgrees`,
  `FailureMonotone`, `GuardFailsClosed` and `MemorySafe`.

## Proof strategy
The walk of the shell (`accepts_iff_blocks`) holds for any answers of external calls. It leaves the
value check, the selector, solc's decoder, and the two blocks. The decoder's condition follows from
the meaning's acceptance (`GenFacts.decoder`). The two blocks run as their meaning
(`blocks_sound`, `blocks_complete`). When calls may fail, the same argument gives a meaning that
returns 1 with no failure recorded, and such a meaning is the ordinary one (`mono_semL`). That
every run of an accepted call ends in the same way is a second walk, for all runs instead of some
run (`every_run_returns_true`, `Shell/AllRuns.lean`).

## Assumptions
None beyond the hypotheses of each theorem: the facts, and `Linked`.

## Not covered
The statements `Algebra`, `CertifiedGenerator`, `Coverage` and `SoundDespiteFailures`. That the
certified generator's outputs satisfy the facts: `Midfall.Proofs.Lowering.Assemble` proves it of the
last stage, for any records of the planner.

## References
SPEC §2.4, §12; PLAN §3, decisions 38, 40, 43; `docs/SKELETON.md` §2, tasks L1, L3, L4.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open Midfall Midfall.Spec Midfall.Generator Midfall.Ir Midfall.Proofs.Yul
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout

/-! ### The three theorems on one output -/

/-- **The contract returns `true` exactly when its meaning accepts** (task L1). Reading guide:
    * Statement: for an output `A` with the facts `f`, and a chain state `W` where the verifier is
      linked to its key: some run of the whole contract on `call` returns the ABI word `true` if and
      only if the call carries no value and the meaning of the generated code accepts. It holds for
      every behaviour `P` of the precompiles, every hash `H`, and every free-memory pointer `fmp`
      solc may have compiled in.
    * Hypotheses: `f`, the generator's facts about `A`: both blocks passed the check, the first is
      one guard, and an accepting meaning implies solc's argument checks. They come from the
      generator's last stage (`genFacts_of_assemble`). `hl`, the code at the address in the
      immutable is the key's, and that address is not 1: a deployment fact. The key's code is what
      gives a meaning to the reads of the key region.
    * `fmp` is not bounded: the shell's own `return false` writes at `fmp` and returns 0 wherever
      that is, and the generated code reads the pointer only through the slot `fmp`, whose word
      the meaning's store holds too.
    * It does not say: that accepting is right (`Statements.Algebra`); how much gas the call needs;
      whether a call that is not accepted reverts or returns `false`.
    * Used by `lowering_of_facts` and `guardFailsClosed_of_facts`. -/
theorem shell_lowering {I : GenInput} {A : Artifacts} (f : GenFacts I A) (fmp : U256)
    (W : ExecEnv) (P : Precompiles) (H : Halo2.Hash) (call : Call) (hl : Linked A W) :
    Contract.Accepts A fmp W P H call ↔ call.value = 0 ∧ Meaning.Accepts A fmp W P H call := by
  -- Strategy: the walk; then `blocks_sound` from left to right, and `blocks_complete` with the
  -- decoder's fact from right to left.
  obtain ⟨e, he⟩ := f.head.shape
  show AcceptsIn (ordinaryCalls P) ExternalGas.any A fmp W H call ↔ _
  rw [accepts_iff_blocks _ _ A fmp W H call hl.notOne]
  refine and_congr Iff.rfl ⟨fun ⟨hs, _, hb⟩ => ?_, fun ha => ⟨ha.1, f.decoder _ _ _ _ _ ha, ?_⟩⟩
  · obtain ⟨h0, ω, σ', hω, -, hr⟩ :=
      blocks_sound (World.ordinaryAny P) ⟨_, rfl⟩ f.main f.head he hl hb
    have hω : ω = Oracle.ordinary P := hω
    subst hω
    exact (meaningAccepts_iff he fmp W P H call).2 ⟨hs, h0, σ', hr⟩
  · obtain ⟨_, h0, σ, hr⟩ := (meaningAccepts_iff he fmp W P H call).1 ha
    exact blocks_complete P f.main f.head he hl h0 hr

/-- **Failing precompile calls make the contract accept nothing more** (task L3). Reading guide:
    * Statement: if the contract can return `true` on a call when every precompile call may either
      fail or answer as `P`, then it returns `true` on that call when all of them answer as `P`.
      Running out of gas inside a precompile call is such a failure.
    * Hypotheses: as `shell_lowering`: the generator's facts, and the linked key.
    * It does not say: the converse, which is not needed; nor that a call accepted with enough gas
      is accepted with little.
    * Used by `failureMonotone_of_facts`. -/
theorem shell_failure_monotone {I : GenInput} {A : Artifacts} (f : GenFacts I A) (fmp : U256)
    (W : ExecEnv) (P : Precompiles) (H : Halo2.Hash) (call : Call) (hl : Linked A W) :
    Contract.AcceptsDespiteFailures A fmp W P H call → Contract.Accepts A fmp W P H call := by
  -- Strategy: walk; the meaning at some choice of failing sites returns 1 with the ghost at 0;
  -- by `mono_semL` it is the meaning of the ordinary world; walk back.
  obtain ⟨e, he⟩ := f.head.shape
  show AcceptsIn (Ir.mayFail P) ExternalGas.any A fmp W H call →
    AcceptsIn (ordinaryCalls P) ExternalGas.any A fmp W H call
  rw [accepts_iff_blocks _ _ A fmp W H call hl.notOne,
    accepts_iff_blocks _ _ A fmp W H call hl.notOne]
  rintro ⟨h1, h2, h3, hb⟩
  refine ⟨h1, h2, h3, ?_⟩
  obtain ⟨h0, ω, σ', ⟨c, rfl⟩, hg, hr⟩ :=
    blocks_sound (World.mayFail P) ⟨_, fun _ => false, rfl⟩ f.main f.head he hl hb
  refine blocks_complete P f.main f.head he hl h0 (σ' := σ') ?_
  rw [mono_semL A.ctx _ (chosen_le P c) A.code _ _ (by rw [hr]; exact hg), hr]

/-- **With solc's memory above the layout's base, the meaning accepts nothing** (task L4). Reading
    guide:
    * Statement: for an output `A` with the `raised` layout, if the free-memory pointer solc
      compiled in is above the base of the layout, the meaning of the generated code rejects every
      call, in every chain state, linked or not.
    * Hypotheses: `f`, of which it uses that the main code starts with the layout guard, that the
      check accepted it (so the word the guard reads is the one at `0x40`), and that the first
      block writes nothing (so that word is still the pointer); `hr`, the layout is `raised`; `hf`,
      the pointer is above the base.
    * It does not say anything about the `pin` layout, which has no guard.
    * Used by `guardFailsClosed_of_facts`. -/
theorem guard_rejects {I : GenInput} {A : Artifacts} (f : GenFacts I A) (fmp : U256)
    (W : ExecEnv) (P : Precompiles) (H : Halo2.Hash) (call : Call)
    (hr : I.render.layout = .raised) (hf : I.layoutBase < fmp.toNat) :
    ¬ Meaning.Accepts A fmp W P H call := by
  -- Strategy: (1) the check accepted the guard's load, so the slot `fmp` is at `0x40`; (2) the
  -- store holds `fmp` there; (3) the guard's comparison holds, so the main code rejects.
  obtain ⟨e, he⟩ := f.head.shape
  obtain ⟨rest, hc⟩ := f.guard hr
  obtain ⟨R, hR⟩ := f.main.checked
  -- (1)
  have hok := guard_ok (hc ▸ hR)
  simp only [AExpr.ok, AExpr.stat, Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq,
    and_true, true_and] at hok
  have haddr : A.ctx.L.addr "fmp" 0 = 0x40 := by
    have hb := A.ctx.L.addr_lt (of_decide_eq_true hok.1.2)
    have h := congrArg BitVec.toNat hok.1.1
    exact ((toNat_ofNat_small (show A.ctx.L.addr "fmp" 0 < 2 ^ 32 by omega)).symm.trans h.symm)
  -- (2)
  have hload : Shell.entryStore A.ctx.L fmp (.mem "fmp" 0) = fmp := by
    show loadWord (storeWord _ 0x40 fmp) (A.ctx.L.addr "fmp" 0) = fmp
    rw [haddr, Word.loadWord_storeWord_same]
  -- (3)
  have hgt : (BitVec.ofNat 256 I.layoutBase).ult fmp = true := by
    rw [GenInput.layoutBase, hr] at hf ⊢
    exact decide_eq_true hf
  rw [meaningAccepts_iff he]
  rintro ⟨-, -, σ, h⟩
  rw [hc] at h
  simp only [semL, ACode.sem, AExpr.eval, Op2.eval, hload] at h
  rw [GenInput.layoutBase, hr] at hgt
  rw [hgt] at h
  cases h

/-! ### The five statements

Each takes the facts for every output of the generator. For the certified generator they will come
from unfolding its last stage (`docs/SKELETON.md`, task A8). -/

/-- **`Lowering` from the facts.** For every output of the generator, in every chain state where
    the verifier is linked to its key, the contract returns `true` exactly when the call carries no
    value and the meaning accepts. Hypothesis `h`: every output satisfies `GenFacts`. -/
theorem lowering_of_facts {gen : Generator}
    (h : ∀ H I A, gen H I = .ok A → GenFacts I A) : Statements.Lowering gen :=
  fun H I A fmp W P call hg hl => shell_lowering (h H I A hg) fmp W P H call hl

/-- **`EveryRunAgrees` from the facts.** If some run of the contract on a call returns `true`, then
    every run on that call that ends returns `true`. Hypothesis `h`: every output satisfies
    `GenFacts`. -/
theorem everyRunAgrees_of_facts {gen : Generator}
    (h : ∀ H I A, gen H I = .ok A → GenFacts I A) : Statements.EveryRunAgrees gen :=
  fun H I A fmp W P call hg hl hacc V' st' o hr =>
    every_run_returns_true (h H I A hg) P hl hacc V' st' o hr

/-- **`FailureMonotone` from the facts.** If the contract can return `true` when precompile calls
    may fail, it returns `true` when they do not. Hypothesis `h`: every output satisfies
    `GenFacts`. -/
theorem failureMonotone_of_facts {gen : Generator}
    (h : ∀ H I A, gen H I = .ok A → GenFacts I A) : Statements.FailureMonotone gen :=
  fun H I A fmp W P call hg hl => shell_failure_monotone (h H I A hg) fmp W P H call hl

/-- **`GuardFailsClosed` from the facts.** For the `raised` layout, if solc reserved memory beyond
    the layout's base, the contract returns `true` on no call. Hypothesis `h`: every output
    satisfies `GenFacts`. -/
theorem guardFailsClosed_of_facts {gen : Generator}
    (h : ∀ H I A, gen H I = .ok A → GenFacts I A) : Statements.GuardFailsClosed gen :=
  fun H I A fmp W P call hg hl hr hf hacc =>
    guard_rejects (h H I A hg) fmp W P H call hr hf
      ((shell_lowering (h H I A hg) fmp W P H call hl).mp hacc).2

/-- **`MemorySafe` from the facts.** In a linked deployment the main block neither reads nor writes
    memory between `0x80` and the layout's base. Hypothesis `h`: every output satisfies `GenFacts`,
    of which only `MainChecked` is used. -/
theorem memorySafe_of_facts {gen : Generator}
    (h : ∀ H I A, gen H I = .ok A → GenFacts I A) : Statements.MemorySafe gen :=
  memorySafe_of gen fun H I A hg => (h H I A hg).main

end Midfall.Proofs.Lowering
