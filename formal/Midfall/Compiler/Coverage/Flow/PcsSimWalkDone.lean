import Midfall.Compiler.Coverage.Flow.PcsSimWalkBoth

/-! Execution and permissions for the full, non-tracing PCS rotation block. -/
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


namespace Walkers

open PcsProof (forward backward)
open Opening (byPower rotate)
open Vm.Execution (times)
variable {rs : List Int} {r r' : Int} {a₀ b₀ : Vm.Term} {root : State}
    {P Q : Int → Prop}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

def Output (l : Vm.Plan) (rs : List Int) (root t : State) :=
  t.guards = root.guards ∧ Writes root.heap t.heap (baseAddr l) (rs.length*32) ∧
  ∀ r ∈ rs, Placed l rs t r

theorem finish (h : Input cs l rs root) (ha : posInv l rs root (intMaxOr 0 rs).toNat s) :
    Reaches cs ctx 62 2600 s
      (if intMinOr 0 rs < 0 then
        [yset "x_pow_of_omega" (yvar "x")] ++ backwards rs (intMinOr 0 rs)
       else []) (Output l rs root) := by
  have hp : Invariant l rs root (Neg 0) (byPower (X l) (omega l) (intMaxOr 0 rs).toNat) s := by
    apply Invariant.restrict ha
    intro r hr he
    have hm := PcsProof.max_rotation hr
    unfold Pos
    unfold Neg at he
    omega
  split
  · apply (reset h.refs hp).append
    intro t ht
    apply (down h ht (intMinOr 0 rs)).weaken
    intro u hu
    refine ⟨hu.guards,hu.writes,fun r hr => hu.cells r hr ?_⟩
    have hm := PcsProof.min_rotation hr
    unfold Neg
    omega
  · refine .nil (by decide) ⟨hp.guards,hp.writes,fun r hr => hp.cells r hr ?_⟩
    have hm := PcsProof.min_rotation hr
    unfold Neg
    omega

theorem walk (h : Input cs l rs s) (ps : List (List Int)) :
    Reaches cs ctx 62 2600 s
      (pcsBlock1Ast rs (intMaxOr 0 rs) (intMinOr 0 rs) false ps) (Output l rs s) := by
  simp only [pcsBlock1Ast,Bool.false_eq_true,ite_false,List.append_nil]
  exact ((origin h).append (fun _ ht => up h ht _)).append (fun _ ht => finish h ht)

theorem complete {z : Generator.IntermediateSets} (h : Input cs l (Pcs.Render.rotations z) s)
    (ctx : Context) :
    ∃ t, Series cs ctx s [PcsCode.walk z] t ∧ t.vars = [] ∧ t.table = [] ∧
      Output l (Pcs.Render.rotations z) s t := by
  obtain ⟨t,ht,hg,hf,hp⟩ := walk (ctx := ctx) h z.pointSets
  exact ⟨t.clear,.single ht h.vars h.table,rfl,rfl,hg,hf,hp⟩

#assert_axioms complete [propext, Classical.choice, Quot.sound] native []

end Walkers

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
