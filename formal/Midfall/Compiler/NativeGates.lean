import Midfall.Compiler.Gates

/-! Replace exactly the gate evaluator in the one-proof native identity
calculation. All later computations and all their failures are preserved.
The theorem is quantified over the field assignments. Linking these to
actual memory and proving the other three families are separate steps. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

structure Arguments (p : ℕ) [Fact (Nat.Prime p)] where
  delta : Fr p
  pe : Array (Permutation.SetEvaluated (Fr p))
  le : Array (Logup.Evals (Fr p))
  te : Array (Trash.Eval (Fr p))
  common : Permutation.CommonEvaluated (Fr p)
  x : Fr p
  xn : Fr p
  beta : Fr p
  gamma : Fr p
  theta : Fr p
  trash : Fr p

structure Values (F : Type) where
  advice : Array F
  fixed : Array F
  inst : Array F
  challenges : Array F

def values {F : Type} [Field F] (cs : ConstraintSystem F) (read : Slot → F) :
    Values F where
  advice := inputs cs.adviceQueries fun c r => read (.advice c r)
  fixed := inputs cs.fixedQueries fun c r =>
    if cs.hasSimpleSelectorCol c then 1 else read (.fixed c r)
  inst := inputs cs.instanceQueries fun c r => read (.instanceCol c r)
  challenges := Array.ofFn fun i : Fin cs.numChallenges => read (.challenge i.val)

def native (vk : VerifyingKey (Fr p) G) (a : Arguments p) (v : Values (Fr p)) :=
  partiallyEvaluateIdentities a.delta vk v.fixed #[v.inst] #[v.advice] #[a.pe] #[a.le] #[a.te]
    a.common a.x a.xn a.beta a.gamma a.theta a.trash v.challenges

abbrev Terms (p : ℕ) := Array (Option Nat × Fr p)

/-- Common continuation of the single-proof computation. The three
    structured families remain on the reference implementation here. -/
def finish (vk : VerifyingKey (Fr p) G) (a : Arguments p) (v : Values (Fr p))
    (tri : LagrangeTriple (Fr p)) (gates : Terms p) : Except Fault (Terms p) := do
  let perm ← Permutation.expressions (p := p) vk.cs vk.csDegree a.pe a.common
    v.advice v.fixed v.inst tri.l0 tri.lLast tri.lBlind a.beta a.gamma a.x a.delta
  let chunked ← mapExceptArray (fun l => l.chunkByDegree vk.csDegree) vk.cs.lookups
  let lookups ← (List.zip a.le.toList chunked.toList).foldlM (init := #[]) fun acc pair => do
    let es ← Logup.expressions (p := p) pair.1 tri.l0 tri.lLast tri.lBlind a.theta a.beta
      pair.2 v.advice v.fixed v.inst v.challenges
    pure (acc ++ (es.map fun e => (none, e)))
  let trash ← (List.zip a.te.toList vk.cs.trashcans.toList).foldlM (init := #[]) fun acc pair => do
    let es ← Trash.expressions (p := p) pair.1 pair.2 a.trash
      v.advice v.fixed v.inst v.challenges
    pure (acc ++ (es.map fun e => (none, e)))
  pure (gates ++ (perm.map fun e => (none, e)) ++ lookups ++ trash)

def withGates (vk : VerifyingKey (Fr p) G) (a : Arguments p) (v : Values (Fr p))
    (gates : Except Fault (Terms p)) : Except Fault (Terms p) := do
  let tri ← lagrangeTriple vk a.x a.xn
  let terms ← gates
  finish vk a v tri terms

private theorem singleton_fold {A B : Type} (f : A → Except Fault (Array B)) (x : A) :
    (do
      let ys ← [x].foldlM (init := (#[] : Array B)) fun acc e => do
        let y ← f e
        pure (acc ++ y)
      pure ys : Except Fault (Array B)) = f x := by
  rw [List.foldlM_cons]
  cases f x <;> simp [Bind.bind, Except.bind, pure, Except.pure]

theorem native_split (vk : VerifyingKey (Fr p) G) (a : Arguments p) (v : Values (Fr p)) :
    native vk a v = withGates vk a v
      (vk.cs.gates.toList.foldlM (gateStep
        (Expression.verifierCallbacks v.advice v.fixed v.inst v.challenges)) #[]) := by
  unfold native partiallyEvaluateIdentities withGates
  apply congrArg (fun k => (lagrangeTriple vk a.x a.xn).bind k)
  funext tri
  dsimp only
  simp only [List.zip_cons_cons, List.zip_nil_left]
  rw [singleton_fold]
  rfl

theorem native_gates_correct (vk : VerifyingKey (Fr p) G) (a : Arguments p)
    (read : Slot → Fr p) {program : List (Identity (Fr p))}
    (h : compileGates vk.cs vk.cs.gates.toList = some program) :
    native vk a (values vk.cs read) =
      withGates vk a (values vk.cs read) (.ok (evalRows read program).toArray) := by
  rw [native_split]
  apply congrArg (withGates vk a (values vk.cs read))
  have hgate := compileGates_correct vk.cs read h #[]
  rw [Array.empty_append] at hgate
  exact hgate

#assert_axioms native_split [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_gates_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
