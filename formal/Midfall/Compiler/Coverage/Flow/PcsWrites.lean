import Midfall.Compiler.Coverage.Flow.PcsDecisions

/-! Separating the native third pass into independent writes for each commitment. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace PcsProof

open PlanNew (pn)
open Vm.Execution (selectorSlot resultSlot)
open Direct.Structured (Bindings load)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {δ : Fr r} {o : CertOut}
  {z : Site} {e : Weights.Openings (Fr r)} {i p : Nat}


attribute [local instance] Pcs.ecTest Pcs.ecLaw Allocation.columns_lawful
open Pcs (ref go consume)
open Midfall.LoweringV3 (adviceQueryFn fixedQueryFn instanceQueryFn)
variable {src : PcsQuerySource} {d : Data} {q : Column × Rotation} {j : Nat}


open Pcs (firsts pos keys rows row rot onKey)
open Midfall.LoweringV3 (findIdx?_congr listAt_eq_getElem listReplaceAt_eq_take_append_drop)
open constructIntermediateSets (pass1 pass2 pass3)
open Opening (slotEq)
variable {qs pre : List Generator.Query} {u : Generator.Query} {c c' : EcPoint}
    {rs : List Pcs.Row} {b : Pcs.Row}
noncomputable section


def applyPair (l : Vm.Plan) (rs : List Pcs.Row) (b : Pcs.Row)
    (cd : Opening.Data Nat) (p : Nat × Generator.Word) : Opening.Data Nat :=
  { cd with setIndex := slotNo rs b,evals := arraySetD cd.evals ((Pcs.key b).idxOf p.1) (value l p.2) }

def copy (l : Vm.Plan) (qs : List Generator.Query) (b : Pcs.Row)
    (cd : Opening.Data Nat) (q : Generator.Query) :=
  if b.1 == q.comm then
    applyPair l (rows qs) b cd (pos (rot qs) q.rotation,q.eval)
  else cd

def Tagged (l : Vm.Plan) (qs : List Generator.Query) (f : Pcs.Row → Opening.Data Nat) : Prop :=
  ∀ b ∈ rows qs, (f b).commitment = tagged l.data b.1

variable {f : Pcs.Row → Opening.Data Nat}

theorem Tagged.next (hf : Tagged l qs f) (u : Generator.Query) :
    Tagged l qs (fun b => copy l qs b (f b) u) := by
  intro b hb
  simp only [copy]
  split <;> exact hf b hb

theorem Stream.writes (h : Stream v l qs) (hu : u ∈ qs) (hf : Tagged l qs f) :
    ((rows qs).map f).map (fun cd =>
      if slotEq cd.commitment (back v l u).commitment then
        {cd with
          setIndex := slotNo (rows qs) (row qs u.comm)
          evals := arraySetD cd.evals ((Pcs.key (row qs u.comm)).idxOf (pos (rot qs) u.rotation))
            (back v l u).eval} else cd) = (rows qs).map (fun b => copy l qs b (f b) u) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro b hb
  have he := hf b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  have hs : slotEq (f (row qs c)).commitment (back v l u).commitment = (c == u.comm) := by
    rw [he]
    exact h.beq ((Pcs.first_mem _ _).mp hc) (List.mem_map_of_mem hu)
  rw [Function.comp_apply,hs,copy]
  by_cases hx : c = u.comm
  · subst c; rfl
  · have hn : (c == u.comm) ≠ true := mt eq_of_beq hx
    rw [show (row qs c).1 = c by rfl,ite_eq_right hn,ite_eq_right hn]

theorem Stream.updates (h : Stream v l qs) (hf : Tagged l qs f) (hpre : pre ⊆ qs) :
    pass3 slotEq (pre.map (back v l)) (pts v qs) (numbering (rows qs))
      ((rows qs).map (record l.data)) ((rows qs).map f) =
      .ok ((rows qs).map fun b => pre.foldl (copy l qs b) (f b)) := by
  induction pre generalizing f with
  | nil => rfl
  | cons u us ih =>
    have hu := hpre List.mem_cons_self
    have hne : (Pcs.key (row qs u.comm)).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem (in_row hu))
    rw [List.map_cons,pass3,h.point hu]
    dsimp only
    rw [h.recorded hu]
    simp only [record,hne,Bool.false_eq_true,↓reduceIte,h.number (has_row hu),
      index_at (in_row hu)]
    rw [h.writes hu hf]
    exact ih (hf.next u) (fun _ hm => hpre (List.mem_cons_of_mem _ hm))

#assert_axioms Stream.updates [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
