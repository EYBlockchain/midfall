import Midfall.Compiler.Coverage.Flow.PcsSimEvalRegisters

/-! The two evaluation strategies share a single pointwise fused multiply–add proof. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


open Typing (mapRaw mapExpr mapStmt Supply atom)
open PcsCode (numbered)
variable {cs : Source.Table} {D : Nat}

open PlanNew (pn)
open Opening (header wordAt)
variable {l : Vm.Plan}


namespace Evaluations

open Opening (weights powTerm)
open Vm.Execution (plus times)
open PcsProof (scalar vector combineRow content matrix evalAddr)
open PcsCode (evaluationName block3 foldAt seed persist staged stage advance cursor)
variable {es : List CommitmentEntry} {entry : CommitmentEntry} {wd : Generator.Word}
  {α β : Opening.Heap} {as₀ bs₀ : List Vm.Term} {a₀ b₀ : Vm.Term}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

variable {w₀ : Vm.Term}

theorem mulAdd (href : Supply Typing.common cs) (hk : 257 ≤ k)
    (ha : FreshVars ls) (hi : as₀[i]? = some a₀)
    (he : Read ctx 2 (registers s ls as₀) (slot cs 62 e) (.field b₀))
    (hf : Read ctx 2 (registers s ls as₀) (slot cs 62 f) (.field w₀)) :
    Raw cs ctx (d+1) k (registers s ls as₀) [foldAt i e f]
      (registers s ls (as₀.set i (plus a₀ (times b₀ w₀)))) := by
  have hr {d D : Nat} (hd : d < 32) (hD : 0 < D) :
      Read ctx d (registers s ls as₀) (slot cs D (yvar "r")) R :=
    Read.localAt hd hD href (by decide +kernel) ha.modulus
  have ha₀ : Read ctx 1 (registers s ls as₀) (slot cs 63 (yvar (evaluationName i))) (.field a₀) :=
    Read.named (by decide) (by decide) href stem (ha.get hi)
  have hu := Read.mul (d := 1) (by decide) he.scalar hf.scalar (hr (D := 62) (by decide) (by decide))
  have hv := Read.sum (d := 0) (by decide) ha₀.scalar hu.scalar
    (hr (D := 63) (by decide) (by decide))
  exact Raw.assign hk hv (ha.set (List.getElem?_eq_some_iff.mp hi).choose)

def mixing (s : State) (ls : Locals) (as₀ bs₀ : List Vm.Term) (w₀ : Vm.Term) (i : Nat) :=
  registers s ls (mixed as₀ (combineRow as₀ (bs₀,w₀)) i)

theorem mix_zero :
    mixing s ls as₀ bs₀ w₀ 0 = registers s ls as₀ := by rw [mixing,mixed_zero]

theorem mix_end (hl : bs₀.length = as₀.length) :
    mixing s ls as₀ bs₀ w₀ as₀.length = registers s ls (combineRow as₀ (bs₀,w₀)) := by
  rw [mixing,mixed_end (by simp [combineRow,hl])]

theorem mix_step (href : Supply Typing.common cs) (hk : 257 ≤ k)
    (ha : FreshVars ls) (hi : i < as₀.length) (hb : bs₀[i]? = some b₀)
    (he : Read ctx 2 (mixing s ls as₀ bs₀ w₀ i) (slot cs 62 e) (.field b₀))
    (hf : Read ctx 2 (mixing s ls as₀ bs₀ w₀ i) (slot cs 62 f) (.field w₀)) :
    Raw cs ctx (d+1) k (mixing s ls as₀ bs₀ w₀ i)
      [foldAt i e f] (mixing s ls as₀ bs₀ w₀ (i+1)) := by
  have hz : (combineRow as₀ (bs₀,w₀))[i]? = some (plus as₀[i] (times b₀ w₀)) := by
    rw [combineRow,List.getElem?_zipWith,List.getElem?_eq_getElem hi,hb]
  have hu := (List.getElem?_eq_some_iff.mp hz).choose
  have ht := mulAdd (d := d) href hk ha ((mixed_at hu).trans (List.getElem?_eq_getElem hi)) he hf
  rw [mixed_set hz hi] at ht
  exact ht

#assert_axioms mix_step [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
