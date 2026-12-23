import Extracted
import Equivalence.Same
import Equivalence.Rules
import Midfall.Reference.Exec.Permutation

/-!
# The permutation argument: the extracted reads are the Reference's

`docs/EXTRACTION-PLAN.md` §5, first rows. Three functions of `proofs/src/plonk/permutation/verifier.rs`, as Aeneas
translated them from the patched crate, against their ports in `Midfall/Reference/Exec/Permutation.lean`:

| Rust (patched) | Extracted | Reference |
|---|---|---|
| `Argument::read_product_commitments` | `Extracted.plonk.permutation.verifier.Argument.read_product_commitments` | `Permutation.readProductCommitments` |
| `VerifyingKey::evaluate` | `Extracted.plonk.permutation.verifier.VerifyingKey.evaluate` | `Permutation.VerifyingKey.evaluate` |
| `Committed::evaluate` | `Extracted.plonk.permutation.verifier.Committed.evaluate` | `Permutation.Committed.evaluate` |

Each theorem says `SameM` (`Equivalence/Same.lean`): from related transcripts, the two functions read the
same number of values in the same order, keep them in the same places, fail with a read's error at the same
read, and panic on the same keys.

**What each theorem assumes.** A read through the dictionaries it is given is the Reference's read (`ReadAs`
below): that is the transcript slice, which these theorems do not prove (decision 130 of `docs/PLAN.md`). The
field and commitment-scheme dictionaries are arbitrary, since the reading functions never use them.
-/

namespace Midfall.Extraction

open Aeneas Aeneas.Std
open Midfall.Halo2 (Transcript TranscriptM Fault IoErrorKind tmRead tmReadN PermutationArgument)

/-- The error of a read (`io::Error`) against the Reference's. A read of the Reference fails only with
    `Error.transcript k`; `RelIo` says which `io::Error` goes with which kind `k`. -/
def RelIoErr (RelIo : _root_.core.io.error.Error → IoErrorKind → Prop) :
    _root_.core.io.error.Error → Midfall.Halo2.Error → Prop
  | e, .transcript k => RelIo e k
  | _, _ => False

/-- The verifier's error type against the Reference's, for the errors these functions can return: a read's
    `io::Error`, which Rust's `?` turns into `Error::Transcript` (`plonk/error.rs:44-49`). -/
def RelErr (RelIo : _root_.core.io.error.Error → IoErrorKind → Prop) :
    Extracted.plonk.error.Error → Midfall.Halo2.Error → Prop
  | .Transcript e, .transcript k => RelIo e k
  | _, _ => False

/-- The hypothesis of the slice: `read`, one transcript read, is the Reference's `tmRead h`, with values
    related by `R`. In the theorems, `read` is `ti.read hd`: the transcript dictionary's `read` method at the
    `Hashable` dictionary of the type read. -/
def ReadAs {τ α β : Type} (RelT : τ → Transcript → Prop)
    (RelIo : _root_.core.io.error.Error → IoErrorKind → Prop) (R : α → β → Prop)
    (read : τ → Result (core.result.Result α _root_.core.io.error.Error × τ))
    (h : Midfall.Halo2.Hashable β) : Prop :=
  SameM RelT R (RelIoErr RelIo) read (tmRead h)

/-- One evaluated set of the extracted verifier against the Reference's: the same three evaluations, the
    third absent in both or present in both. -/
def RelSet {F β Repr : Type} (RF : F → β → Prop) (s : Extracted.plonk.permutation.Evaluated F Repr)
    (s' : Midfall.Halo2.Permutation.SetEvaluated β) : Prop :=
  RF s.permutation_product_eval s'.permutationProductEval ∧
  RF s.permutation_product_next_eval s'.permutationProductNextEval ∧
  Option.Rel RF s.permutation_product_last_eval s'.permutationProductLastEval

/-- A read that agrees, at one pair of related transcripts: the three cases of `SameRun`, with the
    Reference's read run as a plain function. -/
theorem ReadAs.at {τ α β : Type} {RelT : τ → Transcript → Prop}
    {RelIo : _root_.core.io.error.Error → IoErrorKind → Prop} {R : α → β → Prop}
    {read : τ → Result (core.result.Result α _root_.core.io.error.Error × τ)}
    {h : Midfall.Halo2.Hashable β} (hr : ReadAs RelT RelIo R read h) {t : τ} {u : Transcript}
    (htu : RelT t u) :
    SameRun RelT R (RelIoErr RelIo) (read t) (u.read h) := by
  have := hr t u htu
  rwa [tmRead_run] at this

/-- A read's error, related to the Reference's, is related once Rust's `?` has made it an
    `Error::Transcript`. -/
theorem relErr_of_relIoErr {RelIo : _root_.core.io.error.Error → IoErrorKind → Prop}
    {e' : _root_.core.io.error.Error} {e : Midfall.Halo2.Error} (h : RelIoErr RelIo e' e) :
    RelErr RelIo (.Transcript e') e := by
  cases e <;> simp_all [RelIoErr, RelErr]

/-- A read that failed with an error of the Reference: Rust's `?` returns it as `Error::Transcript`, with
    the loop's transcript. -/
macro "read_error_case" : tactic => `(tactic|
  (rintro ⟨e', t', hrd, hE⟩
   simp only [hrd, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
     core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
     Extracted.plonk.error.Error.Insts.CoreConvertFromError,
     Extracted.plonk.error.Error.Insts.CoreConvertFromError.from, bind_tc_ok]
   exact ⟨_, t', rfl, relErr_of_relIoErr hE⟩))

/-- A read that panicked in the Reference: Rust panics there too. -/
macro "read_panic_case" : tactic => `(tactic|
  (rintro ⟨e, hrd⟩
   simp only [hrd, bind_fail]
   exact ⟨e, rfl⟩))

variable {F CS T Repr Par VPar C VG CRepr CRepr2 H I O : Type}
  (pf : Extracted.ff.PrimeField F Repr)
  (pcs : Extracted.poly.commitment.PolynomialCommitmentScheme CS F Par VPar C VG CRepr CRepr2)
  (ti : Extracted.transcript.Transcript T H I O)
  (tib : Extracted.transcript.TranscriptInputBytes I)
  (RelT : T → Transcript → Prop) (RelIo : _root_.core.io.error.Error → IoErrorKind → Prop)

/-- The loop of `read_product_commitments`, from item `i` of the range `i..n`: it is the Reference's `n - i`
    reads after `acc'`, when the commitments read so far, `acc`, are related to `acc'`.

    Proof: induction on the reads left. At the end of the range both stop. Otherwise both read: where the
    Reference reads a value, Rust reads a related one and pushes it (the vector has fewer than `n` items, so
    the push succeeds), and the induction hypothesis takes the rest; where the Reference fails with an error,
    Rust's `?` returns that error as `Error::Transcript`; where the Reference panics, Rust panics. -/
theorem read_product_commitments_loop_same
    (hc : Extracted.transcript.Hashable C H) {G₁ : Type} (hG : Midfall.Halo2.Hashable G₁)
    (RC : C → G₁ → Prop) (hread : ReadAs RelT RelIo RC (ti.read hc) hG) (n : Usize) :
    ∀ (m : Nat) (i : Usize) (acc : alloc.vec.Vec C) (acc' : Array G₁) (t : T)
      (u : Transcript), n.val - i.val = m → acc.length ≤ i.val →
      List.Forall₂ RC acc.val acc'.toList → RelT t u →
      SameRun RelT
        (fun c (a : Array G₁) => List.Forall₂ RC c.permutation_product_commitments.val a.toList)
        (RelErr RelIo)
        (Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop F CS Repr Par VPar VG
          CRepr CRepr2 ti hc { start := i, «end» := n } t acc)
        (Transcript.readN.go hG u acc' m) := by
  intro m
  induction m with
  | zero =>
    intro i acc acc' t u hm _ hrel htu
    rw [Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop, loop.eq_1]
    simp only [Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop.body,
      next_ge i n (by omega), bind_ok, uncurry_apply_pair, readN_go_zero]
    exact ⟨_, _, rfl, hrel, htu⟩
  | succ m ih =>
    intro i acc acc' t u hm hacc hrel htu
    obtain ⟨i', hi', hnext⟩ := next_lt i n (by omega)
    have hr := hread.at htu
    rw [Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop, loop.eq_1, readN_go_succ]
    simp only [Extracted.plonk.permutation.verifier.Argument.read_product_commitments_loop.body, hnext, bind_ok,
      uncurry_apply_pair]
    revert hr
    cases hu : u.read hG with
    | ok q =>
      obtain ⟨b, u2⟩ := q
      rintro ⟨a, t2, hrd, hR, htu2⟩
      have hlen : acc.length < Usize.max := by scalar_tac
      obtain ⟨acc1, hacc1, hpush⟩ := push_ok acc a hlen
      simp only [hrd, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hpush]
      refine ih i' acc1 (acc'.push b) t2 u2 (by omega) ?_ ?_ htu2
      · simp [alloc.vec.Vec.length, hacc1] at hacc ⊢; omega
      · rw [hacc1, Array.toList_push]
        exact List.rel_append hrel (List.Forall₂.cons hR List.Forall₂.nil)
    | error f =>
      cases f with
      | error e => read_error_case
      | panic s => read_panic_case

/-- The Reference's `readProductCommitments` when `cs_degree - 2 = 0`: it panics, before any read. -/
theorem readProductCommitments_run_panic {G₁ : Type} (perm : PermutationArgument) (d : Nat)
    (h : Midfall.Halo2.Hashable G₁) (u : Transcript) (hd : d - 2 = 0) :
    (Midfall.Halo2.Permutation.readProductCommitments perm d h).run u =
      .error (.panic "proofs/src/plonk/permutation/verifier.rs:45") := by
  simp [Midfall.Halo2.Permutation.readProductCommitments, hd, StateT.run, Bind.bind, StateT.bind,
    Except.bind, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.pure, Pure.pure, StateT.pure]

/-- The Reference's `readProductCommitments` when `cs_degree - 2 > 0`: `numChunksOf` reads, kept as
    they are. -/
theorem readProductCommitments_run {G₁ : Type} (perm : PermutationArgument) (d : Nat)
    (h : Midfall.Halo2.Hashable G₁) (u : Transcript) (hd : d - 2 ≠ 0) :
    (Midfall.Halo2.Permutation.readProductCommitments perm d h).run u =
      mapRun (fun a => { permutationProductCommitments := a })
        ((tmReadN h (Midfall.Halo2.Permutation.numChunksOf perm.columns.size (d - 2))).run u) := by
  have hpos : d - 2 > 0 := Nat.pos_of_ne_zero hd
  unfold Midfall.Halo2.Permutation.readProductCommitments
  simp only [hpos, ↓reduceIte]
  exact run_bind_pure _ _ u

/-- Rust's count of chunks, `if len == 0 { 0 } else { (len - 1) / c + 1 }`, is the Reference's
    `divCeil len c`, for `c > 0`. -/
theorem chunks_eq (len c : Nat) (hc : 0 < c) (hlen : 0 < len) :
    (len - 1) / c + 1 = Midfall.Halo2.Permutation.numChunksOf len c := by
  simp only [Midfall.Halo2.Permutation.numChunksOf, Midfall.Halo2.divCeil]
  have : len + c - 1 = (len - 1) + c := by omega
  rw [this, Nat.add_div_right _ hc]

/-- The same count for no columns: no chunk. -/
theorem chunks_zero (c : Nat) (hc : 0 < c) : Midfall.Halo2.Permutation.numChunksOf 0 c = 0 := by
  simp only [Midfall.Halo2.Permutation.numChunksOf, Midfall.Halo2.divCeil]
  exact Nat.div_eq_of_lt (by omega)

/-- **`read_product_commitments` is the Reference's.** One product commitment is read for each chunk of
    `cs_degree - 2` columns, in order, and the call panics when `cs_degree` is below 3 (Rust: a `usize`
    underflow below 2, `panic!()` at 2; the Reference: `chunks(0)` in both cases).

    Hypotheses: a commitment read through `ti` and `hc` is the Reference's read with `hG`, the two
    commitments related by `RC`; and the Reference's argument has as many columns as Rust's. -/
theorem read_product_commitments_same
    (hc : Extracted.transcript.Hashable C H) {G₁ : Type} (hG : Midfall.Halo2.Hashable G₁)
    (RC : C → G₁ → Prop) (hread : ReadAs RelT RelIo RC (ti.read hc) hG)
    (self : Extracted.plonk.permutation.Argument)
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (perm : PermutationArgument) (hcols : perm.columns.size = self.columns.length) :
    SameM RelT
      (fun c c' => List.Forall₂ RC c.permutation_product_commitments.val
        c'.permutationProductCommitments.toList)
      (RelErr RelIo)
      (Extracted.plonk.permutation.verifier.Argument.read_product_commitments pf pcs ti hc tib self vk)
      (Midfall.Halo2.Permutation.readProductCommitments perm vk.cs_degree.val hG) := by
  intro t u htu
  simp only [Extracted.plonk.permutation.verifier.Argument.read_product_commitments]
  by_cases hd : vk.cs_degree.val - 2 = 0
  · rw [readProductCommitments_run_panic perm _ hG u hd]
    by_cases hlt : vk.cs_degree.val < 2
    · rw [usize_sub_fail _ _ (by simpa using hlt), bind_fail]
      exact ⟨_, rfl⟩
    · obtain ⟨c, hsub, hcv⟩ := usize_sub_ok vk.cs_degree 2#usize (by simp; omega)
      have hc0 : c = 0#usize := by scalar_tac
      simp only [hsub, bind_ok, hc0, massert, not_true_eq_false, ↓reduceIte, bind_fail]
      exact ⟨_, rfl⟩
  · rw [readProductCommitments_run perm _ hG u hd, tmReadN_run, Transcript.readN]
    apply SameRun.map
    obtain ⟨c, hsub, hcv⟩ := usize_sub_ok vk.cs_degree 2#usize (by simp; omega)
    have hc0 : ¬ c = 0#usize := by scalar_tac
    have hcpos : 0 < c.val := by scalar_tac
    simp only [hsub, bind_ok, hc0, massert, not_false_eq_true, ↓reduceIte, alloc.vec.Vec.is_empty]
    by_cases hempty : self.columns.length = 0
    · simp only [hempty, decide_true, ↓reduceIte, bind_ok]
      refine read_product_commitments_loop_same ti RelT RelIo hc hG RC hread _ _ 0#usize _ #[] t u ?_
        (by simp [alloc.vec.Vec.length, alloc.vec.Vec.with_capacity]) List.Forall₂.nil htu
      rw [hcols, hempty, chunks_zero _ (by omega)]; simp
    · simp only [hempty, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (alloc.vec.Vec.len self.columns) 1#usize (by scalar_tac)
      obtain ⟨i2, hi2, hi2v⟩ := usize_div_ok i1 c (by omega)
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok i2 1#usize (by
        have : i2.val ≤ i1.val := by rw [hi2v]; exact Nat.div_le_self _ _
        scalar_tac)
      simp only [hi1, hi2, hi3, bind_ok, bind_tc_ok]
      refine read_product_commitments_loop_same ti RelT RelIo hc hG RC hread _ _ 0#usize _ #[] t u ?_
        (by simp [alloc.vec.Vec.length, alloc.vec.Vec.with_capacity]) List.Forall₂.nil htu
      have hcv' : c.val = vk.cs_degree.val - 2 := by simpa using hcv
      rw [hcols, ← chunks_eq _ _ (by omega) (by omega)]
      simp [hi3v, hi2v, hi1v, hcv']

/-- The loop of `VerifyingKey::evaluate`, from item `i` of the range `i..n`: it is the Reference's `n - i`
    reads after `acc'`, when the values read so far, `acc`, are related to `acc'`.

    Proof: induction on the reads left. At the end of the range both stop. Otherwise both read: where the
    Reference reads a value, Rust reads a related one and pushes it (the vector has fewer than `n` items, so
    the push succeeds), and the induction hypothesis takes the rest; where the Reference fails with an error,
    Rust's `?` returns that error as `Error::Transcript`; where the Reference panics, Rust panics. -/
theorem VerifyingKey_evaluate_loop_same {p : ℕ} [Fact (Nat.Prime p)]
    (hf : Extracted.transcript.Hashable F H) (RF : F → Midfall.Fr p → Prop)
    (hread : ReadAs RelT RelIo RF (ti.read hf) Midfall.Halo2.hashableFr) (n : Usize) :
    ∀ (m : Nat) (i : Usize) (acc : alloc.vec.Vec F) (acc' : Array (Midfall.Fr p)) (t : T)
      (u : Transcript), n.val - i.val = m → acc.length ≤ i.val →
      List.Forall₂ RF acc.val acc'.toList → RelT t u →
      SameRun RelT
        (fun c (a : Array (Midfall.Fr p)) => List.Forall₂ RF c.permutation_evals.val a.toList)
        (RelErr RelIo)
        (Extracted.plonk.permutation.verifier.VerifyingKey.evaluate_loop Repr ti hf
          { start := i, «end» := n } t acc)
        (Transcript.readN.go Midfall.Halo2.hashableFr u acc' m) := by
  intro m
  induction m with
  | zero =>
    intro i acc acc' t u hm _ hrel htu
    rw [Extracted.plonk.permutation.verifier.VerifyingKey.evaluate_loop, loop.eq_1]
    simp only [Extracted.plonk.permutation.verifier.VerifyingKey.evaluate_loop.body,
      next_ge i n (by omega), bind_ok, uncurry_apply_pair, readN_go_zero]
    exact ⟨_, _, rfl, hrel, htu⟩
  | succ m ih =>
    intro i acc acc' t u hm hacc hrel htu
    obtain ⟨i', hi', hnext⟩ := next_lt i n (by omega)
    have hr := hread.at htu
    rw [Extracted.plonk.permutation.verifier.VerifyingKey.evaluate_loop, loop.eq_1, readN_go_succ]
    simp only [Extracted.plonk.permutation.verifier.VerifyingKey.evaluate_loop.body, hnext, bind_ok,
      uncurry_apply_pair]
    revert hr
    cases hu : u.read (Midfall.Halo2.hashableFr (p := p)) with
    | ok q =>
      obtain ⟨b, u2⟩ := q
      rintro ⟨a, t2, hrd, hR, htu2⟩
      have hlen : acc.length < Usize.max := by scalar_tac
      obtain ⟨acc1, hacc1, hpush⟩ := push_ok acc a hlen
      simp only [hrd, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hpush]
      refine ih i' acc1 (acc'.push b) t2 u2 (by omega) ?_ ?_ htu2
      · simp [alloc.vec.Vec.length, hacc1] at hacc ⊢; omega
      · rw [hacc1, Array.toList_push]
        exact List.rel_append hrel (List.Forall₂.cons hR List.Forall₂.nil)
    | error f =>
      cases f with
      | error e => read_error_case
      | panic s => read_panic_case

/-- **`VerifyingKey::evaluate` is the Reference's.** One field element is read for each sigma commitment
    of the key, in order.

    Hypotheses: a field element read through `ti` and `hf` is the Reference's read of an `Fr p`, the two
    related by `RF`; and the Reference's key has as many commitments as Rust's. -/
theorem VerifyingKey_evaluate_same {p : ℕ} [Fact (Nat.Prime p)]
    (hf : Extracted.transcript.Hashable F H) (RF : F → Midfall.Fr p → Prop)
    (hread : ReadAs RelT RelIo RF (ti.read hf) Midfall.Halo2.hashableFr)
    (self : Extracted.plonk.permutation.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    {G₁ : Type} (vk : Midfall.Halo2.Permutation.VerifyingKey G₁)
    (hlen : vk.commitments.size = self.commitments.length) :
    SameM RelT
      (fun c c' => List.Forall₂ RF c.permutation_evals.val c'.permutationEvals.toList)
      (RelErr RelIo)
      (Extracted.plonk.permutation.verifier.VerifyingKey.evaluate pf pcs ti hf tib self)
      (Midfall.Halo2.Permutation.VerifyingKey.evaluate (p := p) vk) := by
  intro t u htu
  simp only [Extracted.plonk.permutation.verifier.VerifyingKey.evaluate,
    Midfall.Halo2.Permutation.VerifyingKey.evaluate]
  rw [run_bind_pure, tmReadN_run, Transcript.readN]
  apply SameRun.map
  exact VerifyingKey_evaluate_loop_same ti RelT RelIo hf RF hread _ _ 0#usize _ #[] t u
    (by simp [hlen]) (by simp [alloc.vec.Vec.length, alloc.vec.Vec.with_capacity]) List.Forall₂.nil htu

/-- One step of the Reference's loop in `Committed.evaluate`, at item `i` of `0..K`, run from `u`: two reads
    of a scalar, a third when `i < K - 1`, and the set pushed onto `s`. A failed read fails the step. -/
def setStepRun {p : ℕ} [Fact (Nat.Prime p)] (K i : Nat)
    (s : Array (Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p))) (u : Transcript) :
    Except Fault (ForInStep (Array (Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p))) × Transcript) :=
  match u.read Midfall.Halo2.hashableFr with
  | .error e => .error e
  | .ok (e1, u1) =>
    match u1.read Midfall.Halo2.hashableFr with
    | .error e => .error e
    | .ok (e2, u2) =>
      if i < K - 1 then
        match u2.read Midfall.Halo2.hashableFr with
        | .error e => .error e
        | .ok (e3, u3) => .ok (.yield (s.push ⟨e1, e2, some e3⟩), u3)
      else .ok (.yield (s.push ⟨e1, e2, none⟩), u2)

/-- The loop of `Committed::evaluate`, from item `i` of `i..k`: it is the Reference's loop over
    `List.range' i m`, `m = k - i`, when the sets read so far are related. `body` is the Reference's loop
    body, given by its run (`hbody`), so that this lemma does not depend on how the `for` elaborates.

    Proof: induction on the items left. At the end both stop, Rust with the commitments it was given.
    Otherwise each reads two scalars, and a third when `i + 1 < k` (Rust) or `i < k - 1` (the Reference),
    the same condition; each read has the three cases of `ReadAs`. -/
theorem Committed_evaluate_loop_same {p : ℕ} [Fact (Nat.Prime p)]
    (hf : Extracted.transcript.Hashable F H) (RF : F → Midfall.Fr p → Prop)
    (hread : ReadAs RelT RelIo RF (ti.read hf) Midfall.Halo2.hashableFr)
    {G₁ : Type} (RC : C → G₁ → Prop) (v : alloc.vec.Vec C)
    (coms : Midfall.Halo2.Permutation.Committed G₁)
    (hcoms : List.Forall₂ RC v.val coms.permutationProductCommitments.toList) (k : Usize)
    (body : Nat → Array (Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p)) →
      TranscriptM (ForInStep (Array (Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p)))))
    (hbody : ∀ i s u, (body i s).run u = setStepRun k.val i s u) :
    ∀ (m : Nat) (i : Usize) (acc : alloc.vec.Vec (Extracted.plonk.permutation.Evaluated F Repr))
      (acc' : Array (Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p))) (t : T) (u : Transcript),
      k.val - i.val = m → acc.length ≤ i.val → List.Forall₂ (RelSet RF) acc.val acc'.toList →
      RelT t u →
      SameRun RelT
        (fun e (s : Array (Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p))) =>
          List.Forall₂ RC e.coms.permutation_product_commitments.val
            coms.permutationProductCommitments.toList ∧
          List.Forall₂ (RelSet RF) e.sets.val s.toList)
        (RelErr RelIo)
        (Extracted.plonk.permutation.verifier.Committed.evaluate_loop CS Par VPar VG CRepr CRepr2 ti hf
          { start := i, «end» := k } v t acc k)
        ((forIn (List.range' i.val m) acc' body).run u) := by
  intro m
  induction m with
  | zero =>
    intro i acc acc' t u hm _ hrel htu
    rw [Extracted.plonk.permutation.verifier.Committed.evaluate_loop, loop.eq_1]
    simp only [Extracted.plonk.permutation.verifier.Committed.evaluate_loop.body,
      next_ge i k (by omega), bind_ok, uncurry_apply_pair, List.range'_zero, forIn_nil_run]
    exact ⟨_, _, rfl, ⟨hcoms, hrel⟩, htu⟩
  | succ m ih =>
    intro i acc acc' t u hm hacc hrel htu
    obtain ⟨i', hi', hnext⟩ := next_lt i k (by omega)
    rw [Extracted.plonk.permutation.verifier.Committed.evaluate_loop, loop.eq_1, List.range'_succ,
      forIn_cons_run, hbody]
    simp only [Extracted.plonk.permutation.verifier.Committed.evaluate_loop.body, hnext, bind_ok,
      uncurry_apply_pair, setStepRun]
    have hr1 := hread.at htu
    revert hr1
    cases hu1 : u.read (Midfall.Halo2.hashableFr (p := p)) with
    | ok q1 =>
      obtain ⟨b1, u1⟩ := q1
      rintro ⟨a1, t1, hrd1, hR1, htu1⟩
      simp only [hrd1, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
      have hr2 := hread.at htu1
      revert hr2
      cases hu2 : u1.read (Midfall.Halo2.hashableFr (p := p)) with
      | ok q2 =>
        obtain ⟨b2, u2⟩ := q2
        rintro ⟨a2, t2, hrd2, hR2, htu2⟩
        obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok i 1#usize (by scalar_tac)
        simp only [hrd2, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hi1]
        have hlen : acc.length < Usize.max := by scalar_tac
        by_cases hlast : i.val + 1 < k.val
        · have hlt : i1 < k := by scalar_tac
          have hlt' : i.val < k.val - 1 := by omega
          simp only [hlt, ↓reduceIte, hlt']
          have hr3 := hread.at htu2
          revert hr3
          cases hu3 : u2.read (Midfall.Halo2.hashableFr (p := p)) with
          | ok q3 =>
            obtain ⟨b3, u3⟩ := q3
            rintro ⟨a3, t3, hrd3, hR3, htu3⟩
            obtain ⟨acc1, hacc1, hpush⟩ := push_ok acc ⟨a1, a2, some a3⟩ hlen
            simp only [hrd3, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
              hpush]
            rw [← hi']
            refine ih i' acc1 _ t3 u3 (by omega) ?_ ?_ htu3
            · simp [alloc.vec.Vec.length, hacc1] at hacc ⊢; omega
            · rw [hacc1, Array.toList_push]
              exact List.rel_append hrel (List.Forall₂.cons ⟨hR1, hR2, Option.Rel.some hR3⟩ .nil)
          | error f =>
            cases f with
            | error e => read_error_case
            | panic s => read_panic_case
        · have hlt : ¬ i1 < k := by scalar_tac
          have hlt' : ¬ i.val < k.val - 1 := by omega
          simp only [hlt, ↓reduceIte, hlt']
          obtain ⟨acc1, hacc1, hpush⟩ := push_ok acc ⟨a1, a2, none⟩ hlen
          simp only [hpush, bind_ok]
          rw [← hi']
          refine ih i' acc1 _ t2 u2 (by omega) ?_ ?_ htu2
          · simp [alloc.vec.Vec.length, hacc1] at hacc ⊢; omega
          · rw [hacc1, Array.toList_push]
            exact List.rel_append hrel (List.Forall₂.cons ⟨hR1, hR2, Option.Rel.none⟩ .nil)
      | error f =>
        cases f with
        | error e => read_error_case
        | panic s => read_panic_case
    | error f =>
      cases f with
      | error e => read_error_case
      | panic s => read_panic_case

/-- **`Committed::evaluate` is the Reference's.** For each product commitment, in order, the evaluations
    at `x` and `ωx` are read, and the evaluation at `ω^last x` too, except for the last commitment; the
    commitments are kept as they are.

    Hypotheses: a field element read through `ti` and `hf` is the Reference's read of an `Fr p`; and the
    Reference's commitments are related one by one to Rust's by `RC` (no read of a commitment happens here,
    so `RC` is any relation). -/
theorem Committed_evaluate_same {p : ℕ} [Fact (Nat.Prime p)]
    (hc : Extracted.transcript.Hashable C H) (hf : Extracted.transcript.Hashable F H)
    (RF : F → Midfall.Fr p → Prop)
    (hread : ReadAs RelT RelIo RF (ti.read hf) Midfall.Halo2.hashableFr)
    {G₁ : Type} (RC : C → G₁ → Prop)
    (self : Extracted.plonk.permutation.verifier.Committed F CS Repr Par VPar C VG CRepr CRepr2)
    (coms : Midfall.Halo2.Permutation.Committed G₁)
    (hcoms : List.Forall₂ RC self.permutation_product_commitments.val
      coms.permutationProductCommitments.toList) :
    SameM RelT
      (fun e e' => List.Forall₂ RC e.coms.permutation_product_commitments.val
          e'.coms.permutationProductCommitments.toList ∧
        List.Forall₂ (RelSet RF) e.sets.val e'.sets.toList)
      (RelErr RelIo)
      (Extracted.plonk.permutation.verifier.Committed.evaluate pf pcs ti hc hf tib self)
      (Midfall.Halo2.Permutation.Committed.evaluate (p := p) coms) := by
  intro t u htu
  have hk : (alloc.vec.Vec.len self.permutation_product_commitments).val =
      coms.permutationProductCommitments.size := by
    have := List.Forall₂.length_eq hcoms
    simp only [Array.length_toList] at this
    simpa [alloc.vec.Vec.len, alloc.vec.Vec.length] using this
  simp only [Extracted.plonk.permutation.verifier.Committed.evaluate,
    Midfall.Halo2.Permutation.Committed.evaluate]
  rw [run_bind_pure, List.range_eq_range']
  apply SameRun.map
  refine Committed_evaluate_loop_same ti RelT RelIo hf RF hread RC _ coms hcoms _ _ ?_ _ 0#usize _ #[]
    t u (by simp [hk]) (by simp [alloc.vec.Vec.length]) List.Forall₂.nil htu
  intro i s u
  rw [hk]
  simp only [run_bind, run_pure, tmRead_run, setStepRun]
  generalize Transcript.read (Midfall.Halo2.hashableFr (p := p)) u = r1
  rcases r1 with e | ⟨a, u1⟩
  · rfl
  dsimp only
  generalize Transcript.read (Midfall.Halo2.hashableFr (p := p)) u1 = r2
  rcases r2 with e | ⟨b, u2⟩
  · rfl
  dsimp only
  by_cases hi : i < coms.permutationProductCommitments.size - 1
  · simp only [hi, ↓reduceIte, run_bind, run_pure, tmRead_run]
    generalize Transcript.read (Midfall.Halo2.hashableFr (p := p)) u2 = r3
    rcases r3 with e | ⟨c, u3⟩ <;> dsimp only
  · simp only [hi, ↓reduceIte, run_bind, run_pure]

end Midfall.Extraction
