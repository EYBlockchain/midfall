import Midfall.Generator.Quotient.VmReference
import Midfall.Halo2.Exec.Linearization
import Midfall.Tools.Done
import Mathlib.Tactic.Ring

/-!
A shared algebraic specification for QVM and quotient-hybrid's Direct lowering.
This is about the fold of already evaluated identities. It does not prove that
either planner obtains those identities, that emitted code follows the schedule,
or that the Solidity stores implement these operations.
-/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Fold

open Midfall Midfall.Generator Midfall.Halo2

abbrev Bucket := Option Nat -- none for the main accumulator, some c for fixed column c
abbrev Row (F : Type) := Bucket × F

variable {F : Type} [CommRing F]

def term (b : Bucket) (e : Row F) : F := if e.1 = b then e.2 else 0

/-- Value of one bucket in an association list. -/
def bucket (b : Bucket) : List (Row F) → F
  | [] => 0
  | e :: es => term b e + bucket b es

/-- The weighting of the full identity stream, *including* rows of other buckets. -/
def weighted (b : Bucket) (y : F) : List (Row F) → F
  | [] => 0
  | e :: es => y ^ es.length * term b e + weighted b y es

private theorem bucket_insert (b k : Bucket) (v : F) (xs : List (Row F)) :
    bucket b (groupedAdd xs k v) = bucket b xs + term b (k, v) := by
  unfold groupedAdd
  induction xs with
  | nil => simp [groupedAdd.go, bucket]
  | cons e xs ih =>
    rcases e with ⟨c, x⟩
    rw [groupedAdd.go]
    split
    · next h =>
      have he : c = k := eq_of_beq h
      subst c
      by_cases hk : k = b <;> simp [bucket, term, hk]
      ring
    · split
      · simp only [bucket]; ring
      · simp only [bucket, ih]; ring

/-- Literally the reverse grouped fold inside Halo2.computeLinearizationCommitment. -/
def linearizationFold (y : F) (xs : List (Row F)) : List (Row F) × F :=
  xs.reverse.foldl (fun st e => (groupedAdd st.1 e.1 (st.2 * e.2), st.2 * y)) ([], 1)

theorem reference (b : Bucket) (y : F) (xs : List (Row F)) :
    bucket b (linearizationFold y xs).1 = weighted b y xs ∧
    (linearizationFold y xs).2 = y ^ xs.length := by
  induction xs with
  | nil => simp [linearizationFold, bucket, weighted]
  | cons e xs ih =>
    have step : linearizationFold y (e :: xs) =
        (groupedAdd (linearizationFold y xs).1 e.1 ((linearizationFold y xs).2 * e.2),
         (linearizationFold y xs).2 * y) := by
      simp [linearizationFold]
    rw [step]
    simp only [bucket_insert, ih.1, ih.2, weighted, List.length_cons, pow_succ]
    by_cases hb : e.1 = b <;> simp [term, hb, add_comm]

/-! Direct. Sites are compared with an independent manifest. Values are supplied
    per global identity, after the separate expression/family correctness step. -/

structure Site where
  index : Nat
  target : Bucket
  exponent : Nat
  deriving DecidableEq, Repr

def manifest (i : Nat) : List Bucket → List Site
  | [] => []
  | b :: bs => ⟨i, b, bs.length⟩ :: manifest (i+1) bs

def rows (value : Nat → F) (i : Nat) : List Bucket → List (Row F)
  | [] => []
  | b :: bs => (b, value i) :: rows value (i+1) bs

omit [CommRing F] in
@[simp] private theorem rows_length (value : Nat → F) (i : Nat) (bs : List Bucket) :
    (rows value i bs).length = bs.length := by
  induction bs generalizing i <;> simp_all [rows]

def directSum (b : Bucket) (y : F) (value : Nat → F) (sites : List Site) : F :=
  (sites.map fun s => y ^ s.exponent * term b (s.target, value s.index)).sum

private theorem direct_ordered (b : Bucket) (y : F) (value : Nat → F)
    (i : Nat) (bs : List Bucket) :
    directSum b y value (manifest i bs) = weighted b y (rows value i bs) := by
  induction bs generalizing i with
  | nil => simp [directSum, manifest, weighted, rows]
  | cons c cs ih =>
    simp only [directSum, manifest, List.map_cons, List.sum_cons, rows, weighted, rows_length]
    exact congrArg (_ + ·) (ih (i+1))

/-- A decidable permutation check includes the tag, the index and the exponent.
    Equal values or equal powers cannot disguise a missing identity. -/
def checkSites (targets : List Bucket) (sites : List Site) : Bool :=
  decide (sites.Perm (manifest 0 targets))

theorem direct (b : Bucket) (y : F) (value : Nat → F) {targets : List Bucket}
    {sites : List Site} (h : checkSites targets sites = true) :
    directSum b y value sites = weighted b y (rows value 0 targets) := by
  have perm : sites.Perm (manifest 0 targets) := of_decide_eq_true h
  rw [← direct_ordered]
  exact (perm.map _).sum_eq

/-! QVM. Use the project's modular Nat operations, projected to the scalar ring. -/

abbrev Scalar := ZMod qvmFrModulus
local instance : NeZero qvmFrModulus := ⟨by decide⟩

theorem vm_step (a y v : Nat) :
    (evalQuotientStreamStep a y v : Scalar) = (a : Scalar) * y + v := by
  simp only [evalQuotientStreamStep, qvmFrAdd, qvmFrMul, ZMod.natCast_mod, Nat.cast_add,
    Nat.cast_mul]

private theorem vm_fold_from (b : Bucket) (y a : Nat) (xs : List (Row Scalar)) :
    (evalQuotientStreamFoldFrom a y (xs.map fun e => (term b e).val) : Scalar) =
      (a : Scalar) * (y : Scalar) ^ xs.length + weighted b (y : Scalar) xs := by
  induction xs generalizing a with
  | nil => simp [weighted]
  | cons e es ih =>
    rw [List.map_cons, evalQuotientStreamFoldFrom_cons, ih, vm_step, weighted,
      List.length_cons, pow_succ]
    simp only [ZMod.natCast_zmod_val]
    ring

/-- Dense projection, used for the main bucket. A selector row advances y with zero. -/
theorem vm_main (y : Nat) (xs : List (Row Scalar)) :
    (evalQuotientStreamFold y (xs.map fun e => (term none e).val) : Scalar) =
      weighted none (y : Scalar) xs := by
  simp [evalQuotientStreamFold, evalQuotientStreamInit, vm_fold_from]

/-- The actual selector reference step projected to the field, including nonzero gaps. -/
theorem vm_selector_step (y a : Nat) (mem : Nat → Nat) (s gap v : Nat) :
    ((evalQuotientStreamSelectorStep y a mem s gap v).2 s : Scalar) =
      (mem s : Scalar) * (y : Scalar) ^ gap + v := by
  rw [evalQuotientStreamSelectorStep_bucket]
  by_cases h : gap = 0
  · simp [h, qvmFrAdd, ZMod.natCast_mod]
  · simp [h, qvmFrAdd, qvmFrMul, evalQuotientStreamYPower, ZMod.natCast_mod]

/-- One projected selector. None means unseen. Some (a,k) means the last stored
    word was a and k rows from other buckets have since been traversed. -/
abbrev Pending := Option (Nat × Nat)

def flush (y : Nat) : Pending → Scalar
  | none => 0
  | some (a, k) => (a : Scalar) * (y : Scalar) ^ k

def advance (c y : Nat) (state : Pending) (e : Row Scalar) : Pending :=
  if e.1 = some c then
    let (before, gap) := match state with
      | none => (0, 0)
      | some (a, k) => (a, k + 1)
    some ((evalQuotientStreamSelectorStep y 0 (fun _ => before) 0 gap e.2.val).2 0, 0)
  else state.map (fun x => (x.1, x.2 + 1))

private theorem advance_ok (c y : Nat) (s : Pending) (e : Row Scalar) :
    flush y (advance c y s e) = flush y s * y + term (some c) e := by
  cases s with
  | none =>
    by_cases h : e.1 = some c <;> simp [advance, flush, term, h, vm_selector_step]
  | some ak =>
    rcases ak with ⟨a, k⟩
    by_cases h : e.1 = some c <;>
      simp [advance, flush, term, h, vm_selector_step, pow_succ, mul_assoc]

private theorem vm_sparse_from (c y : Nat) (s : Pending) (xs : List (Row Scalar)) :
    flush y (xs.foldl (advance c y) s) =
      flush y s * (y : Scalar) ^ xs.length + weighted (some c) (y : Scalar) xs := by
  induction xs generalizing s with
  | nil => simp [weighted]
  | cons e es ih =>
    rw [List.foldl_cons, ih, advance_ok, List.length_cons, pow_succ, weighted]
    ring

/-- The required sparse schedule, with the first gap zero and the tail flushed.
    Proving that each actual plan obeys this schedule is a separate obligation. -/
theorem vm_selector (c y : Nat) (xs : List (Row Scalar)) :
    flush y (xs.foldl (advance c y) none) = weighted (some c) (y : Scalar) xs := by
  rw [vm_sparse_from]
  simp [flush]

def vmBucket (y : Nat) (xs : List (Row Scalar)) : Bucket → Scalar
  | none => evalQuotientStreamFold y (xs.map fun e => (term none e).val)
  | some c => flush y (xs.foldl (advance c y) none)

/-- The three arithmetic routes coincide for every challenge and bucket. The
    caller still has to negate the main result and resolve column-to-slot maps. -/
theorem same_bucket (b : Bucket) (y : Nat) (value : Nat → Scalar)
    {targets : List Bucket} {sites : List Site} (h : checkSites targets sites = true) :
    let xs := rows value 0 targets
    directSum b (y : Scalar) value sites = vmBucket y xs b ∧
    vmBucket y xs b = bucket b (linearizationFold (y : Scalar) xs).1 := by
  intro xs
  have vm : vmBucket y xs b = weighted b (y : Scalar) xs := by
    cases b with
    | none => exact vm_main y xs
    | some c => exact vm_selector c y xs
  exact ⟨(direct b (y : Scalar) value h).trans vm.symm,
    vm.trans (reference b (y : Scalar) xs).1.symm⟩

-- Reordering sites is allowed. Substituting a bucket, a power or a duplicate is not.
example : checkSites [some 9, none] [⟨1, none, 0⟩, ⟨0, some 9, 1⟩] = true := by decide
example : checkSites [some 9, none] [⟨0, none, 1⟩, ⟨1, none, 0⟩] = false := by decide
example : checkSites [some 9, none] [⟨0, some 9, 0⟩, ⟨1, none, 1⟩] = false := by decide
example : checkSites [some 9, none] [⟨0, some 9, 1⟩, ⟨0, some 9, 1⟩] = false := by decide

#assert_axioms reference [propext, Quot.sound] native []
#assert_axioms direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms vm_main [propext, Quot.sound] native []
#assert_axioms vm_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms same_bucket [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Fold
