import Midfall.Compiler.Coverage.Flow.PcsSimInterpSet

/-! The reverse walk preserves the precise order of inverse guards and computes the specified Horner fold. -/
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


namespace Interpolation

noncomputable section

open Opening (x2At x3At byPower rotate minus product batch recover fValue termStep
  qAt Row guards adjust)
open Vm.Execution (plus times)
open PcsText (offset)
open Pcs.Render (powerCount rotations)
open Evaluations (result baseAt)
variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {rs ps : List Int} {a₀ b₀ c₀ : Vm.Term} {as₀ bs₀ : List Vm.Term}
    {entry : CommitmentEntry} {es : List CommitmentEntry}
    {α β : Opening.Heap} {r₀' r₁ : Int}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}


open PcsText (stem stems)
open PcsCode (rotRef)
variable {ss : List Int} {row : Row} {p₀ z₀ : Vm.Term}
    {us vs : Locals} {lhs rhs : String}


open PcsCode (invName prefixProducts)
variable {locs : Locals} {y₀ : Vm.Term}

variable {ds bs' ys' ts : List Vm.Term} {acc : Vm.Term}

variable {rows : List Row}
def Suffix (ctx : Context) (l : Vm.Plan) (out : Generator.IntermediateSets) (rows : List Row)
    (s : State) (i : Nat) (t : State) : Prop :=
  ∃ v, t.vars = frame l (rotations out) v ∧
    v.value.canonical = some (fValue (rows.drop i) (x2At l) (x3At l)) ∧
    (i < rows.length → v = .field (fValue (rows.drop i) (x2At l) (x3At l))) ∧
    t.guards = s.guards ++ guards (rows.drop i) (x3At l) ∧ Writes s.heap t.heap ctx.scratch 192

theorem Sets.start (h : Sets cs ctx l out bs rows s) :
    Suffix ctx l out rows s out.pointSets.length (running l (rotations out) s (.known 0)) := by
  refine ⟨_,rfl,?_,?_,?_,.refl⟩
  · rw [← h.indexed.size,List.drop_length]; exact zero_canonical
  · rw [h.indexed.size]; exact fun hx => (Nat.lt_irrefl _ hx).elim
  · rw [← h.indexed.size,List.drop_length]
    simp [running,guards]

theorem fValue_cons :
    fValue (row::rows) a₀ b₀ = termStep a₀ b₀ (fValue rows a₀ b₀) row := by
  simp only [fValue,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem guards_cons :
    guards (row::rows) b₀ = guards rows b₀ ++ [row.guard b₀] := by
  simp only [guards,List.reverse_cons,List.map_append,List.map_singleton]

theorem Sets.walk (h : Sets cs ctx l out bs rows s) :
    Reaches cs ctx 62 2600 (running l (rotations out) s (.known 0))
      ((List.range out.pointSets.length).reverse.flatMap (forSet out))
      (Suffix ctx l out rows s 0) := by
  apply Reaches.reverse (Suffix ctx l out rows s) (body := forSet out) (i := 0)
    (by decide) (Nat.zero_le _) h.start
  intro j _ hj t ht
  obtain ⟨v,hv,hc,_,hg,hw⟩ := ht
  obtain ⟨row,hr,hrun⟩ := h.step hj hc hv hw
  refine hrun.post ?_
  unfold Suffix
  rw [drop_step hr,fValue_cons,guards_cons]
  refine ⟨_,rfl,rfl,fun _ => rfl,?_,hw.trans .forget⟩
  simp only [finish,running,changed,hg,List.append_assoc]

#assert_axioms Sets.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms fValue_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms guards_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Sets.walk [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
