import Midfall.Compiler.CallbackWeighted

/-! Straight-line native argument fallback for the certified literal Direct
generator. Logical sites are reconstructed in protocol order and still pass
through the original manifest checker. The pointer bindings are obtained
from the same data as the emitted plan. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Callback

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.QuotientFold
open Direct (Write Layout Families)
open Direct.Structured (Inputs Output inputsAt permutationTerms lookupList trashList)

def permutationLabels (n : Nat) : List FoldLabel :=
  if n = 0 then [] else
    [.permutationFirstBoundary, .permutationLastBoundary] ++
    ((List.range (n-1)).map fun i => .permutationContinuity (i+1)) ++
    ((List.range n).map FoldLabel.permutationProduct)

def lookupLabels (i k : Nat) : List FoldLabel :=
  [.lookupBoundary i] ++ ((List.range k).map (FoldLabel.lookupHelper i)) ++
    [.lookupAccumulator i]

def labels (m : ConstraintSystemMeta) : List FoldLabel :=
  permutationLabels m.numPermutationZs ++
    (m.protocol.lookupChunks.zipIdx.flatMap fun (k,i) => lookupLabels i k) ++
    ((List.range m.protocol.quotient.trash).map FoldLabel.trash)

def sites : List FoldLabel → List FoldSite
  | [] => []
  | x :: xs => ⟨"", .fixed x, .fixed xs.length, .main⟩ :: sites xs

def expressions (cs : ConstraintSystem FrR) (d : Nat) (I : Inputs) : Except Fault Output := do
  let v := I.queries cs
  let perm ← permutationTerms cs d v I
  let chunks ← mapExceptArray (fun l => l.chunkByDegree d) cs.lookups
  let lookups ← lookupList v I (I.le.toList.zip chunks.toList) #[]
  let trash ← trashList v I (I.te.toList.zip cs.trashcans.toList) #[]
  return ⟨lookups.guards, perm, lookups.value, trash⟩

theorem expressions_eq {G : Type} (v : VerifyingKey FrR G) (I : Inputs) :
    expressions v.cs v.csDegree I = Direct.Structured.compile v I := rfl

def family (cs : ConstraintSystem FrR) (δ : FrR) (l : Vm.Plan) (p : Layout) :
    Except Fault Families := do
  let d ← cs.degree
  let some I := inputsAt cs δ l | throw (.panic "Direct evaluation inputs")
  let O ← expressions cs d I
  return ⟨(weighted p O.terms.toList).map Write.text, sites (labels l.meta_)⟩

theorem family_ok {G : Type} {v : VerifyingKey FrR G} {δ : FrR} {l : Vm.Plan}
    {I : Inputs} {O : Output} (p : Layout) (hd : v.cs.degree = .ok v.csDegree)
    (hi : inputsAt v.cs δ l = some I)
    (hc : Direct.Structured.compile v I = .ok O) :
    family v.cs δ l p = .ok ⟨(weighted p O.terms.toList).map Write.text,sites (labels l.meta_)⟩ := by
  unfold family
  simp only [hd,bind,Except.bind,hi,expressions_eq,hc]
  rfl

#assert_axioms expressions_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms family_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Callback
