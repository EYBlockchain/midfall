import Midfall.Compiler.Coverage.Flow.PcsSimInterpDistinct

/-! Identify each symbolic interpolation row with the evaluations already stored for the corresponding group, after the compiler sort. -/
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


variable {i' : Nat} {ps' : List Int} {row row' : Row}

open Midfall.Generator.Certified Midfall.Assumptions Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold
variable {rows : List Row} {vk : Key} {pro : Opening.Program} {o : CertOut}
    {δ : Fr r} {blind : Nat} {chunks : Array Nat} {cfg : VerifierMemoryLayoutConfig}
def actual (l : Vm.Plan) (bs : Pcs.Render.Grouping) (i : Nat)
    (rs : List Int) (es : List CommitmentEntry) := make l i rs (result l (powerCount bs) es)

structure Indexed (l : Vm.Plan) (out : Generator.IntermediateSets) (bs : Pcs.Render.Grouping)
    (rows : List Row) : Prop where
  unique : out.pointSets.Nodup
  plan : Pcs.Planned l.meta_ l.data out bs
  size : rows.length = out.pointSets.length
  group : ∀ ⦃i rs es⦄, out.pointSets[i]? = some rs → bs[i]? = some es →
    rows[i]? = some (actual l bs i rs es)

theorem load_row (h : PcsProof.Specs vk n blind chunks k cfg o.out.plan)
    (hp : Pcs.Planned o.out.plan.meta_ o.out.plan.data out bs)
    (hw : PcsProof.Prepared vk o (schedule vk blind chunks) δ out bs pro)
    (hi : out.pointSets[i]? = some rs) (he : bs[i]? = some es) :
    (pro.rows vk o.out.plan)[i]? = some (actual o.out.plan bs i rs es) := by
  have hr :
      (PcsProof.pointArray vk rs).map (Opening.rotation vk o.out.plan) =
        (rs.map (point o.out.plan)).toArray := by
    apply Array.toList_inj.mp
    simp only [PcsProof.pointArray,Array.toList_map,List.toList_toArray,List.map_map]
    exact List.map_congr_left (fun _ hx =>
      h.rotation (h.active_rotation hp (List.mem_of_getElem? hi) hx))
  simp only [Opening.Program.rows,hw.matrix,PcsProof.groupJoint,PcsProof.joint,
    Opening.Joint.rows,Opening.Joint.tables,PcsProof.fields,List.toList_toArray,
    List.getElem?_map,List.getElem?_zipIdx,List.zip_eq_zipWith,List.getElem?_zipWith,
    he,hi,Option.map_some,Nat.zero_add,Opening.makeRow,hr,actual,make,result,Array.toArray_toList]

theorem indexed (h : PcsProof.Specs vk n blind chunks k cfg o.out.plan)
    (hp : Pcs.Planned o.out.plan.meta_ o.out.plan.data out bs)
    (hw : PcsProof.Prepared vk o (schedule vk blind chunks) δ out bs pro) :
    Indexed o.out.plan out bs (pro.rows vk o.out.plan) := by
  obtain ⟨z,ha⟩ := h.stream.align
  refine ⟨(h.reindexed hp ha).points.perm.nodup_iff.mp (matches_unique ha.tables),
    hp,?_,fun _ _ _ => load_row h hp hw⟩
  simp only [Opening.Program.rows,hw.matrix,PcsProof.groupJoint,PcsProof.joint,
    Opening.Joint.rows,Opening.Joint.tables,PcsProof.fields,List.toList_toArray,
    List.length_map,List.length_zipIdx,List.length_zip,hp.groups.size,min_self]

#assert_axioms load_row [propext, Classical.choice, Quot.sound] native []
#assert_axioms indexed [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
