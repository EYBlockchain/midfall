import Extracted
import Equivalence.Same
import Equivalence.Rules
import Equivalence.Permutation
import Equivalence.Expressions
import Equivalence.Evaluate
import Midfall.Reference.Exec.Trash

/-!
# The trash argument: the extracted verifier's is the Reference's

The verifier side of the trash-can argument, as Aeneas translated it from the patched crate, against its
port in `Midfall/Reference/Exec/Trash.lean`:

| Rust (patched) | Extracted | Reference |
|---|---|---|
| `trash/verifier.rs` `Argument::read_committed` | `Extracted.plonk.trash.verifier.Argument.read_committed` | `Trash.readCommitted` |
| `trash/verifier.rs` `Committed::evaluate` | `Extracted.plonk.trash.verifier.Committed.evaluate` | `Trash.Committed.evaluate` |
| `trash.rs` `Evaluated::expressions` | `Extracted.plonk.trash.Evaluated.expressions` | `Trash.expressions` |

The two reads are `SameM`, as the permutation slice's (`Equivalence/Permutation.lean`); the identity is
`SameV`, as its `expressions`.

**What the theorems assume.** The reads: a read through the dictionaries given is the Reference's read
(`ReadAs`, the transcript slice, decision 130 of `docs/PLAN.md`). The identity: the field (`FieldAs`), and
the argument's expressions related to the Reference's (`RelTrashArg`). The slice is decision 134.

**Axioms.** Lean's three.

**Not covered.** `Evaluated::queries` (the opening of the trash commitment), which builds a
`VerifierQuery`: it belongs with the other queries, to the slice of the multi-open argument.

**Proof strategy.** The reads: one read each, whose three outcomes (a value, an error, a panic) are those
of the Reference by `ReadAs`. The identity: Rust's loop over the constraints is the Reference's left fold
(`trash_loop_same`, by induction on the constraints left), each constraint evaluated by
`evaluate_field_same` with the trash argument's closures; then the selector, and the last four field
operations, which `FieldAs` makes the Reference's.
-/

namespace Midfall.Extraction

open Aeneas Aeneas.Std
open Midfall.Halo2 (Expression Fault TrashArgument Transcript IoErrorKind)

/-- **The trash argument of Rust against the Reference's**: related selectors, and related constraint
    expressions, in the same order. The name is left free: the verifier never reads it. -/
structure RelTrashArg {F : Type} {p : ℕ} (RF : F → Midfall.Fr p → Prop)
    (arg : Extracted.plonk.trash.Argument F) (arg' : TrashArgument (Midfall.Fr p)) : Prop where
  selector : RelExpr RF arg.selector arg'.selector
  constraints : List.Forall₂ (RelExpr RF) arg.constraint_expressions.val arg'.constraintExpressions.toList

/-- `Aeneas.Std.bind` taken apart on the left (`(x >>= f) >>= K`) against the Reference's `y >>= g`: the
    first steps agree, and the rest on related values. -/
theorem SameV.std_bind_bind {α β γ δ ε : Type} {R1 : α → β → Prop} {R : δ → ε → Prop} {x : Result α}
    {y : Except Fault β} {f : α → Result γ} {K : γ → Result δ} {g : β → Except Fault ε}
    (h : SameV R1 x y) (hk : ∀ a b, R1 a b → SameV R (Aeneas.Std.bind (f a) K) (g b)) :
    SameV R (Aeneas.Std.bind (Aeneas.Std.bind x f) K) (y >>= g) := by
  rw [Std.bind_assoc]
  exact SameV.std_bind h hk

variable {F CS T Repr Par VPar C VG CRepr CRepr2 H I O : Type} {p : ℕ} [Fact (Nat.Prime p)]

/-! ## The identity -/

/-- **The loop over the constraints is the Reference's fold.** From constraint `k`, with Rust's
    accumulator related to the Reference's: Rust's loop gives what the Reference's `foldlM` over the
    constraints from `k` gives, `acc * trash_challenge + eval` at each, or fails where it has an error.

    Proof: induction on the constraints left. At the end, both return the accumulator. Before, both
    evaluate the constraint (`evaluate_field_same`; a failure is the failure of both); Rust then multiplies
    and adds, which `FieldAs` makes the Reference's `acc * trash_challenge + eval`, and goes on. -/
theorem trash_loop_same (pf : Extracted.ff.PrimeField F Repr) (RF : F → Midfall.Fr p → Prop)
    {delta : Midfall.Fr p} (hF : FieldAs pf RF delta)
    {cb : Expression.Callbacks (Midfall.Fr p) (Except Fault (Midfall.Fr p))}
    {adv' fix' inst' ch' : Array (Midfall.Fr p)} (hcb : EvalShape cb adv' fix' inst' ch')
    {adv fix inst ch : Slice F}
    (hadv : List.Forall₂ RF adv.val adv'.toList) (hfix : List.Forall₂ RF fix.val fix'.toList)
    (hinst : List.Forall₂ RF inst.val inst'.toList) (hch : List.Forall₂ RF ch.val ch'.toList)
    (tc : F) (tc' : Midfall.Fr p) (htc : RF tc tc')
    (s : Slice (Extracted.plonk.circuit.Expression F)) (l' : List (Expression (Midfall.Fr p)))
    (hl : List.Forall₂ (RelExpr RF) s.val l') :
    ∀ (m k : Nat) (acc : F) (acc' : Midfall.Fr p), s.val.length - k = m → RF acc acc' →
      SameV RF
        (loop (fun x => Extracted.plonk.trash.Evaluated.expressions_loop.body pf tc adv fix inst ch x.1 x.2)
          (⟨s, k⟩, acc))
        ((l'.drop k).foldlM (fun acc e => do
            let v ← Expression.evaluate cb e
            pure (acc * tc' + v)) acc') := by
  have hlen := hl.length_eq
  intro m
  induction m with
  | zero =>
    intro k acc acc' hm hacc
    have hk : ¬ k < (s.len : Nat) := by simp; omega
    rw [loop.eq_1, List.drop_eq_nil_of_le (by omega)]
    simp only [Extracted.plonk.trash.Evaluated.expressions_loop.body,
      core.slice.iter.IteratorSliceIter.next, dif_neg hk, bind_ok, uncurry_apply_pair, List.foldlM_nil]
    exact ⟨acc, rfl, hacc⟩
  | succ m ih =>
    intro k acc acc' hm hacc
    have hk : k < s.val.length := by omega
    have hk' : k < (s.len : Nat) := by simpa using hk
    rw [loop.eq_1, List.drop_eq_getElem_cons (by omega), List.foldlM_cons]
    simp only [Extracted.plonk.trash.Evaluated.expressions_loop.body,
      core.slice.iter.IteratorSliceIter.next, dif_pos hk', bind_ok, uncurry_apply_pair, bind_assoc,
      pure_bind]
    refine SameV.std_bind_bind (evaluate_field_same pf RF hF hcb hadv hfix hinst hch _ _
      (forall₂_getElem hl k hk (by omega))) fun v v' hv => ?_
    obtain ⟨t, ht, hRt⟩ := hF.mul hacc htc
    obtain ⟨c1, hc1, hRc1⟩ := hF.add hRt hv
    simp only [ht, hc1, bind_ok]
    exact ih (k + 1) c1 _ (by omega) hRc1

/-- **`Evaluated::expressions` of the trash argument is the Reference's.** For a related argument, a
    related trash evaluation, a related trash challenge and related evaluation vectors, both give the one
    identity `compressed - (1 - q) * trash_eval`, related, or Rust fails where the Reference panics.

    Hypotheses: the field (`FieldAs`); the argument (`RelTrashArg`).

    Proof: Rust's `ZERO` is `0` and its loop is the Reference's fold (`trash_loop_same` from constraint
    0); the selector is evaluated as the Reference evaluates it (`evaluate_field_same` with the trash
    closures, `trash_evalCallbacks_shape`); `ONE`, the two `sub` and the `mul` are the Reference's
    operations; the vector of one element is the Reference's array of one. -/
theorem trash_expressions_same (pf : Extracted.ff.PrimeField F Repr) (RF : F → Midfall.Fr p → Prop)
    {delta : Midfall.Fr p} (hF : FieldAs pf RF delta)
    (self : Extracted.plonk.trash.Evaluated F Repr) (ev : Midfall.Halo2.Trash.Eval (Midfall.Fr p))
    (hev : RF self.trash_eval ev.trashEval)
    (arg : Extracted.plonk.trash.Argument F) (arg' : TrashArgument (Midfall.Fr p)) (harg : RelTrashArg RF arg arg')
    (tc : F) (tc' : Midfall.Fr p) (htc : RF tc tc')
    {adv fix inst ch : Slice F} {adv' fix' inst' ch' : Array (Midfall.Fr p)}
    (hadv : List.Forall₂ RF adv.val adv'.toList) (hfix : List.Forall₂ RF fix.val fix'.toList)
    (hinst : List.Forall₂ RF inst.val inst'.toList) (hch : List.Forall₂ RF ch.val ch'.toList) :
    SameV (fun (w : alloc.vec.Vec F) (r : Array (Midfall.Fr p)) => List.Forall₂ RF w.val r.toList)
      (Extracted.plonk.trash.Evaluated.expressions pf self arg tc adv fix inst ch)
      (Midfall.Halo2.Trash.expressions ev arg' tc' adv' fix' inst' ch') := by
  have hcb := trash_evalCallbacks_shape adv' fix' inst' ch'
  obtain ⟨z, hz, hRz⟩ := hF.zero
  unfold Extracted.plonk.trash.Evaluated.expressions Midfall.Halo2.Trash.expressions
  simp only [Extracted.plonk.trash.Evaluated.expressions_loop, hz, bind_ok, core.slice.Slice.iter,
    Extracted.plonk.trash.Argument.impl.selector]
  have hloop := trash_loop_same pf RF hF hcb hadv hfix hinst hch tc tc' htc
    (alloc.vec.Vec.deref arg.constraint_expressions) arg'.constraintExpressions.toList
    (by simpa [alloc.vec.Vec.deref] using harg.constraints) _ 0 z 0 rfl hRz
  rw [List.drop_zero] at hloop
  refine SameV.std_bind hloop fun c c' hc => ?_
  refine SameV.std_bind (evaluate_field_same pf RF hF hcb hadv hfix hinst hch _ _ harg.selector)
    fun q q' hq => ?_
  obtain ⟨o, ho, hRo⟩ := hF.one
  obtain ⟨t1, ht1, hRt1⟩ := hF.sub_val hRo hq
  obtain ⟨t2, ht2, hRt2⟩ := hF.mul_val hRt1 hev
  obtain ⟨t3, ht3, hRt3⟩ := hF.sub_val hc hRt2
  simp only [ho, ht1, ht2, ht3, bind_ok, lift]
  exact ⟨_, rfl, by simpa [alloc.slice.Slice.into_vec, alloc.vec.Vec.val] using hRt3⟩

/-! ## The reads -/

section Reads

variable (pf : Extracted.ff.PrimeField F Repr)
  (pcs : Extracted.poly.commitment.PolynomialCommitmentScheme CS F Par VPar C VG CRepr CRepr2)
  (ti : Extracted.transcript.Transcript T H I O)
  (tib : Extracted.transcript.TranscriptInputBytes I)
  (RelT : T → Transcript → Prop) (RelIo : _root_.core.io.error.Error → IoErrorKind → Prop)

/-- **`Argument::read_committed` of the trash argument is the Reference's `readCommitted`.** One
    commitment is read, and kept.

    Hypothesis: a commitment read through `ti` and `hc` is the Reference's read with `hG`, the two
    commitments related by `RC` (`ReadAs`).

    Proof: the one read has the Reference's three outcomes (`ReadAs.at`): a value, which both keep; an
    error, which Rust's `?` returns as `Error::Transcript`; a panic, which is a panic of both. -/
theorem trash_read_committed_same
    (hc : Extracted.transcript.Hashable C H) {G₁ : Type} (hG : Midfall.Halo2.Hashable G₁)
    (RC : C → G₁ → Prop) (hread : ReadAs RelT RelIo RC (ti.read hc) hG)
    (self : Extracted.plonk.trash.Argument F) {F' : Type} (arg' : TrashArgument F') :
    SameM RelT (fun c (c' : Midfall.Halo2.Trash.Committed G₁) => RC c.trash_commitment c'.trashCommitment)
      (RelErr RelIo)
      (Extracted.plonk.trash.verifier.Argument.read_committed pf pcs ti hc tib self)
      (Midfall.Halo2.Trash.readCommitted arg' hG) := by
  intro t u htu
  have hr := hread.at htu
  unfold Extracted.plonk.trash.verifier.Argument.read_committed Midfall.Halo2.Trash.readCommitted
  rw [run_bind_pure, tmRead_run]
  apply SameRun.map
  revert hr
  cases hu : u.read hG with
  | ok q =>
    obtain ⟨b, u2⟩ := q
    rintro ⟨a, t2, hrd, hR, htu2⟩
    simp only [hrd, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨_, _, rfl, hR, htu2⟩
  | error f =>
    cases f with
    | error e => read_error_case
    | panic s => read_panic_case

/-- **`Committed::evaluate` of the trash argument is the Reference's.** One field element is read, the
    trash polynomial's evaluation at `x`; the commitment is kept.

    Hypothesis: a field element read through `ti` and `hf` is the Reference's read of an `Fr p`
    (`ReadAs`). The commitments are related by any `RC`: none is read here.

    Proof: as `trash_read_committed_same`. -/
theorem trash_Committed_evaluate_same
    (hf : Extracted.transcript.Hashable F H) (RF : F → Midfall.Fr p → Prop)
    (hread : ReadAs RelT RelIo RF (ti.read hf) Midfall.Halo2.hashableFr)
    {G₁ : Type} (RC : C → G₁ → Prop)
    (self : Extracted.plonk.trash.verifier.Committed F CS Repr Par VPar C VG CRepr CRepr2)
    (coms : Midfall.Halo2.Trash.Committed G₁) (hcoms : RC self.trash_commitment coms.trashCommitment) :
    SameM RelT
      (fun e (e' : Midfall.Halo2.Trash.Evaluated (Midfall.Fr p) G₁) =>
        RC e.committed.trash_commitment e'.committed.trashCommitment ∧
        RF e.evaluated.trash_eval e'.evaluated.trashEval)
      (RelErr RelIo)
      (Extracted.plonk.trash.verifier.Committed.evaluate pf pcs ti hf tib self)
      (Midfall.Halo2.Trash.Committed.evaluate (p := p) coms) := by
  intro t u htu
  have hr := hread.at htu
  unfold Extracted.plonk.trash.verifier.Committed.evaluate Midfall.Halo2.Trash.Committed.evaluate
  rw [run_bind_pure, tmRead_run]
  apply SameRun.map
  revert hr
  cases hu : u.read (Midfall.Halo2.hashableFr (p := p)) with
  | ok q =>
    obtain ⟨b, u2⟩ := q
    rintro ⟨a, t2, hrd, hR, htu2⟩
    simp only [hrd, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨_, _, rfl, ⟨hcoms, hR⟩, htu2⟩
  | error f =>
    cases f with
    | error e => read_error_case
    | panic s => read_panic_case

end Reads

end Midfall.Extraction
