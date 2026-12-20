import Midfall.Compiler.DirectFamilies.Permutation
import Midfall.Compiler.DirectFamilies.Lookup

/-! Symbolic compiler for the single-proof permutation, lookup and
trash families in the Lean verifier. A successful compilation determines
the complete native return for arbitrary openings and challenges. The
result includes both the ordered rows and the failure branch. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

abbrev LookupPair (A : Type) := Logup.Evals A × LogupChunkedArgument FrR
abbrev TrashPair (A : Type) := Trash.Eval A × TrashArgument FrR

def lookupList (v : Values Term) (I : Inputs) :
    List (LookupPair Term) → Array Term → Except Fault (Guarded (Array Term))
  | [], acc => .ok ⟨[], acc⟩
  | (ev, arg) :: ps, acc =>
    chain (lookupTerms v I ev arg) fun es => lookupList v I ps (acc ++ es)

def trashList (v : Values Term) (I : Inputs) (ps : List (TrashPair Term)) (acc : Array Term) :
    Except Fault (Array Term) :=
  ps.foldlM (init := acc) fun ys p => do
    let es ← trashTerms v I.trash p.1 p.2
    return ys ++ es

theorem lookupList_correct (m : Memory) (v : Values Term) (I : Inputs)
    (ps : List (LookupPair Term)) (acc : Array Term) :
    let q := evalValues m v
    let t := I.lagrange m
    Checks (Guarded.run m (toRows m)) (lookupList v I ps acc)
      ((ps.map (Prod.map (evalLookup m) id)).foldlM (init := toRows m acc) fun ys p => do
        let es ← Logup.expressions p.1 t.l0 t.lLast t.lBlind (I.theta.eval m)
          (I.beta.eval m) p.2 q.advice q.fixed q.inst q.challenges
        pure (ys ++ (es.map fun e => (none, e)))) := by
  dsimp only
  induction ps generalizing acc with
  | nil => exact Checks.unit rfl
  | cons p ps ih =>
    rcases p with ⟨ev, arg⟩
    rw [lookupList, List.map_cons, List.foldlM_cons, bind_assoc]
    refine Checks.chain (lookup_correct m v I ev arg) fun es => ?_
    simpa only [pure_bind, toRows, Array.map_append, Array.map_map, Function.comp_def] using
      ih (acc ++ es)

theorem trashList_correct (m : Memory) (v : Values Term) (I : Inputs)
    (ps : List (TrashPair Term)) (acc : Array Term) :
    let q := evalValues m v
    Sim (toRows m) (trashList v I ps acc)
      ((ps.map (Prod.map (evalTrash m) id)).foldlM (init := toRows m acc) fun ys p => do
        let es ← Trash.expressions p.1 p.2 (I.trash.eval m) q.advice q.fixed q.inst q.challenges
        pure (ys ++ (es.map fun e => (none, e)))) := by
  dsimp only
  rw [List.foldlM_map]
  refine Sim.fold ?_ _ _
  rintro ys ⟨ev, arg⟩
  refine Sim.bind (trash_correct m v I.trash ev arg) fun es => Sim.pure ?_
  simp [toRows, Function.comp_def]

variable {G : Type}

def compile (vk : VerifyingKey FrR G) (I : Inputs) : Except Fault Output := do
  let v := I.queries vk.cs
  let perm ← permutationTerms vk.cs vk.csDegree v I
  let chunks ← mapExceptArray (fun l => l.chunkByDegree vk.csDegree) vk.cs.lookups
  let lookups ← lookupList v I (I.le.toList.zip chunks.toList) #[]
  let trash ← trashList v I (I.te.toList.zip vk.cs.trashcans.toList) #[]
  return ⟨lookups.guards, perm, lookups.value, trash⟩

private theorem bind_ok {A B : Type} {s : Except Fault A} {k : A → Except Fault B}
    {y : B} (h : (s >>= k) = .ok y) : ∃ x, s = .ok x ∧ k x = .ok y := by
  cases s with
  | error => cases h
  | ok x => exact ⟨x, rfl, h⟩

theorem compile_correct {vk : VerifyingKey FrR G} {I : Inputs} {O : Output}
    (hc : compile vk I = .ok O) (m : Memory) (gates : Terms r) :
    finish vk (I.args m) (I.values vk.cs m) (I.lagrange m) gates =
      if O.good m then .ok (gates ++ O.extra m) else .error inverseFault := by
  unfold compile at hc
  obtain ⟨perm, hp, hc⟩ := bind_ok hc
  obtain ⟨chunks, hchunks, hc⟩ := bind_ok hc
  obtain ⟨ls, hl, hc⟩ := bind_ok hc
  obtain ⟨ts, ht, hc⟩ := bind_ok hc
  cases hc
  let v := I.queries vk.cs
  have hp' := permutation_correct m vk.cs vk.csDegree v I perm hp
  have hl' := lookupList_correct m v I _ #[] ls hl
  have ht' := trashList_correct m v I _ #[] ts ht
  have hempty : toRows m #[] = #[] := by simp [toRows]
  rw [hempty] at hl' ht'
  rw [queries_correct]
  unfold finish
  rw [hp']
  simp only [Bind.bind, Except.bind, hchunks]
  simp only [Inputs.args, Array.toList_map, List.zip_map_left, Bind.bind, Except.bind, v] at hl' ht' ⊢
  rw [hl', ht']
  by_cases h : nonzero m ls.guards
  · simp only [Guarded.run, Output.good, h, ite_true, pure, Except.pure]
    simp [Output.extra, Output.terms, toRows, Function.comp_def, Array.append_assoc]
  · simp [Guarded.run, Output.good, h]

theorem native_correct {vk : VerifyingKey FrR G} {I : Inputs} {O : Output}
    {gs : List (Identity FrR)} (hc : compile vk I = .ok O)
    (hg : compileGates vk.cs vk.cs.gates.toList = some gs) (m : Memory)
    (htri : lagrangeTriple vk (I.x.eval m) (I.xn.eval m) = .ok (I.lagrange m)) :
    native vk (I.args m) (I.values vk.cs m) =
      if O.good m then .ok ((evalRows (I.readAt m) gs).toArray ++ O.extra m)
      else .error inverseFault := by
  rw [Inputs.values, native_gates_correct vk (I.args m) (I.readAt m) hg]
  unfold withGates
  change lagrangeTriple vk (I.x.eval m) (I.xn.eval m) >>= _ = _
  rw [htri]
  exact compile_correct hc m _

#assert_axioms lookupList_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms trashList_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms compile_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

