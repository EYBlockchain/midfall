import Midfall.Compiler.Coverage.Flow.PcsSimMsmEntry

/-! The nested commitment folds use one cursor and stage the source's nested combined point in order. -/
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


namespace Fused

noncomputable section

open Opening (x3At x4At fullPower powTerm qAt weights qTerms dot vTerm Row Point unitPoint scaled)
open Interpolation (unit_left unit_right)
open Vm.Execution (plus times)
open PcsText (offset)
open Pcs.Render (powerCount rotations)

variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {rs ps : List Int} {a₀ b₀ c₀ : Vm.Term} {as₀ bs₀ : List Vm.Term}
    {entry : CommitmentEntry} {es : List CommitmentEntry}
    {α β γ : Opening.Heap} {r₀' r₁ : Int}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}


open PcsText (stem stems)
open PcsCode (rotRef)
variable {ss : List Int} {row : Row} {p₀ z₀ : Vm.Term}
    {us vs : Locals} {lhs rhs : String}



variable {locs : Locals} {y₀ : Vm.Term}

variable {ds bs' ys' ts : List Vm.Term} {acc : Vm.Term}

variable {rows : List Row}

open Opening (samePoint sameCoefficient monomial msmPoints)
open Vm.Poly (Factors expand)
variable {ξ η ζ : Factors} {u₀ v₁ : Vm.Term} {P Q X Y Z : Point}

open PcsCode (Cursor finalPass)
variable {v₂ : Vm.Execution.Value} {from_ mid to_ : Cursor}
    {A B C : State → Prop} {col : EcPoint} {dst : Nat}

variable {env : Setup}

open Opening (byPower)
variable {rj ri : Nat}

open Opening (combinePoints finalPoint)
open PcsProof (combination content)
theorem combined {δ : Type} (xs : List δ) (f : δ → Point) (k : Nat) (h : xs.length ≤ n) :
    combinePoints (xs.map f) (weights k n) =
      (enumIdx xs).flatMap (fun x => scaled (powTerm k x.1) (f x.2)) := by
  have he : (xs.map f).zip (weights k n) =
      (enumIdx xs).map (fun x => (f x.2,powTerm k x.1)) := by
    apply List.ext_getElem
    · simp [weights,enumIdx,h]
    · intro i hi hj
      simp only [weights,enumIdx,List.getElem_zip,List.getElem_map,List.getElem_range]
  rw [combinePoints,he,List.flatMap_map]

theorem Course.fold {δ : Type} {xs : List δ} {emit : Cursor → δ → Cursor} {target : δ → Point}
    (h : ∀ b, ∀ x ∈ xs, Course env b (emit b x) (target x) Any Any) :
    Course env from_ (xs.foldl emit from_) (xs.flatMap target) Any Any := by
  induction xs generalizing from_ with
  | nil => exact Course.empty
  | cons x xs ih =>
    rw [List.foldl_cons,List.flatMap_cons]
    exact (h _ _ List.mem_cons_self).append
      (ih (fun _ _ hx => h _ _ (List.mem_cons_of_mem _ hx)))

def groupPoint (l : Vm.Plan) (m : Nat) (es : List CommitmentEntry) :=
  combination l (linear l) (weights 2 m) (es.map content)

theorem group_eq (he : es.length ≤ m) :
    scaled (powTerm 3 j) (groupPoint l m es) =
      (enumIdx es).flatMap (fun c => expected j c.1 (source l c.2.comm)) := by
  have h : groupPoint l m es =
      combinePoints (es.map (fun c => source l c.comm)) (weights 2 m) := by
    rw [groupPoint,combination,List.map_map]; rfl
  rw [h,combined _ _ _ he,scaled,List.map_flatMap]
  rfl

def groupStep (l : Vm.Plan) := PcsCode.group l.meta_ l.data (finalPass l.memory)

theorem group (h : Assets env) (hj : j < env.n) (he : es.length ≤ env.m)
    (hc : ∀ c ∈ es, sourceOf env c.comm) :
    Course env from_ (groupStep env.l from_ (j,es))
      (scaled (powTerm 3 j) (groupPoint env.l env.m es)) Any Any := by
  rw [group_eq he]
  apply Course.fold (emit := one env.l j)
  rintro b ⟨i,c⟩ hh
  have hi := List.mem_range.mp (List.of_mem_zip hh).1
  exact step h hj (hi.trans_le he) (hc c (List.of_mem_zip hh).2)

def assigned (l : Vm.Plan) (m : Nat) (bs : Pcs.Render.Grouping) :=
  bs.map (groupPoint l m)

def aggregate (l : Vm.Plan) (m : Nat) (bs : Pcs.Render.Grouping) :=
  combinePoints (assigned l m bs) (weights 3 bs.length)

def material (l : Vm.Plan) := PcsCode.materialize l.meta_ l.data l.memory

theorem materialize (h : Assets env) (hn : bs.length = env.n)
    (hw : ∀ es ∈ bs, es.length ≤ env.m)
    (hc : ∀ es ∈ bs, ∀ c ∈ es, sourceOf env c.comm) :
    Course env (0,[]) (material env.l bs) (aggregate env.l env.m bs) Any Any := by
  rw [aggregate,assigned,combined _ _ _ le_rfl]
  apply Course.fold (emit := groupStep env.l)
  rintro b ⟨i,es⟩ hh
  have hi := List.mem_range.mp (List.of_mem_zip hh).1
  have he : es ∈ bs := (List.of_mem_zip hh).2
  exact group h (hn ▸ hi) (hw es he) (hc es he)

#assert_axioms combined [propext, Classical.choice, Quot.sound] native []
#assert_axioms Course.fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms group_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms group [propext, Classical.choice, Quot.sound] native []
#assert_axioms materialize [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
