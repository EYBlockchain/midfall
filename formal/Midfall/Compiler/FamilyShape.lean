import Midfall.Compiler.NativeShape
import Midfall.Compiler.Schedule

/-! Compare arities to the protocol independently of any field evaluation.
A successful native evaluator of the declared input widths then supplies
the exact bucket vector required by the VM schedule. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

open Midfall.CheckedGenerator.Fold

structure Widths where
  sets : Nat
  permutation : Nat
  helpers : List Nat
  trash : Nat
  deriving DecidableEq

def declared (l : Plan) : Widths :=
  let p := l.meta_.protocol
  ⟨p.numPermutationZs, p.permutationColumns.length, p.lookupChunks, p.numTrashcans⟩

def actual (a : Arguments r) : Widths :=
  ⟨a.pe.size, a.common.permutationEvals.size, a.le.toList.map (·.helperEvals.size), a.te.size⟩

variable {G : Type}

def counts (vk : VerifyingKey FrR G) (w : Widths) (cs : Chunks r) : Nat × Nat × Nat :=
  let d := vk.csDegree - 2
  let n := min w.sets (min (Permutation.numChunksOf vk.cs.permutation.columns.size d)
      (Permutation.numChunksOf w.permutation d))
  let np := (if w.sets = 0 then 0 else 2) + (w.sets - 1) + n
  let nl := ((w.helpers.zip cs.toList).map fun x =>
    min x.2.inputExpressionChunks.size x.1 + 2).sum
  (np, nl, min w.trash vk.cs.trashcans.size)

private theorem chunks_of_widths (ev : List (Logup.Evals FrR))
    (cs : List (LogupChunkedArgument FrR)) :
    ((ev.map (·.helperEvals.size)).zip cs).map
      (fun x => min x.2.inputExpressionChunks.size x.1 + 2) =
    (ev.zip cs).map lookupCount := by
  induction ev generalizing cs with
  | nil => simp
  | cons e ev ih =>
    cases cs with
    | nil => simp
    | cons c cs => simp [ih, lookupCount]

theorem total_extra (vk : VerifyingKey FrR G) (a : Arguments r) (cs : Chunks r) :
    let n := counts vk (actual a) cs
    extra vk a cs = n.1 + n.2.1 + n.2.2 := by
  simp only [extra, counts, actual, permCount, chunks_of_widths]
  rfl

def arities (vk : VerifyingKey FrR G) (l : Plan) : Bool :=
  let n := l.meta_.protocol.quotient
  match chunk vk with
  | .error _ => false
  | .ok cs => decide (counts vk (declared l) cs = (n.permutation, n.lookup, n.trash))

theorem arities_correct {vk : VerifyingKey FrR G} {l : Plan} (h : arities vk l = true)
    {a : Arguments r} (hw : actual a = declared l) {cs : Chunks r} (hc : chunk vk = .ok cs) :
    let n := l.meta_.protocol.quotient
    extra vk a cs = n.permutation + n.lookup + n.trash := by
  simp only [arities, hc, decide_eq_true_eq] at h
  have ht := total_extra vk a cs
  simpa only [hw, h] using ht

theorem native_order {vk : VerifyingKey FrR G} {l : Plan} {rows : Rows}
    (hc : compileGates vk.cs vk.cs.gates.toList = some rows)
    (sizes : arities vk l = true) {a : Arguments r} (hw : actual a = declared l)
    (read : Slot → FrR) {es : Terms r} (ok : native vk a (values vk.cs read) = .ok es) :
    es.toList.map Prod.fst = targets l rows := by
  obtain ⟨cs, hcs, ho⟩ := native_shape vk a read hc ok
  rw [arities_correct sizes hw hcs] at ho
  exact ho

theorem native_fold {vk : VerifyingKey FrR G} {l : Plan} {rows : Rows} {q : PlannedQuotient}
    (hc : compileGates vk.cs vk.cs.gates.toList = some rows)
    (sizes : arities vk l = true) (hs : schedule l rows q = true)
    {a : Arguments r} (hw : actual a = declared l)
    (read : Slot → FrR) {es : Terms r} (ok : native vk a (values vk.cs read) = .ok es)
    (y : FrR) :
    let grouped := (linearizationFold y es.toList).1
    vmBucket y.val es.toList none = bucket none grouped ∧
    ∀ ct ∈ tails q,
      selector ct.1 y.val ct.2 es.toList q.plan.selectorFold.gapsByIdentity 0 =
        bucket (some ct.1) grouped := by
  have order := native_order hc sizes hw read ok
  have answer := fold_ok hs es.toList order y.val
  have hy : (y.val : Scalar) = y := ZMod.natCast_zmod_val y
  rw [hy] at answer
  exact answer

#assert_axioms arities_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_order [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_fold [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
