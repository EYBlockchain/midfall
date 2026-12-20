import Midfall.Compiler.Coverage.Flow.PcsFirst

/-! The native insertion-order catalog carries the same indices as the sorted compiler table. -/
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


open Midfall.LoweringV3 (btreeMapEntryOrInsert_length_of_not_mem btreeMapEntryOrInsert_of_mem
  btreeMapEntryOrInsert_any_of_not_mem natSort_eq_btreeSetFromList_of_nodup)
variable {ns gs : Pcs.Index}

structure Numbered (ns gs : Pcs.Index) : Prop where
  same : ∀ p, p ∈ ns ↔ p ∈ gs
  size : ns.length = gs.length
  ids : ns.map Prod.snd = List.range ns.length

def addMask (ns : Pcs.Index) (k : List Nat) : Pcs.Index :=
  if k ∈ ns.map Prod.fst then ns else ns ++ [(k,ns.length)]

theorem Numbered.insert (h : Numbered ns gs) (k : List Nat) :
    Numbered (addMask ns k) (btreeMapEntryOrInsert gs k) := by
  have he : (gs.any (fun x => x.1 == k)) = true ↔ k ∈ ns.map Prod.fst := by
    simp only [List.any_eq_true,List.mem_map,h.same,beq_iff_eq]
  cases hg : gs.any (fun x => x.1 == k) with
  | true =>
    rw [btreeMapEntryOrInsert_of_mem _ _ hg,addMask,ite_eq_left (he.mp hg)]
    exact h
  | false =>
    have hn : k ∉ ns.map Prod.fst := fun hk => Bool.false_ne_true (hg.symm.trans (he.mpr hk))
    rw [addMask,ite_eq_right hn]
    constructor
    · intro p
      have ha := btreeMapEntryOrInsert_any_of_not_mem _ _ hg (fun q => p == q)
      simpa [List.any_eq_true,h.same,h.size] using (congrArg (· = true) ha).symm
    · rw [List.length_append,List.length_singleton,h.size,
        btreeMapEntryOrInsert_length_of_not_mem _ _ hg]
    · rw [List.map_append,h.ids,List.length_append,List.length_singleton,List.range_succ]; rfl

def numbering (rs : List Pcs.Row) (ini : Pcs.Index := []) :=
  rs.foldl (fun m b => addMask m (Pcs.key b)) ini

theorem Numbered.fold (h : Numbered ns gs) (rs : List Pcs.Row) :
    Numbered (numbering rs ns) (Pcs.build rs gs) := by
  induction rs generalizing ns gs with
  | nil => exact h
  | cons b rs ih => exact ih (h.insert (Pcs.key b))

theorem numbered (rs : List Pcs.Row) : Numbered (numbering rs) (Pcs.build rs) :=
  Numbered.fold (ns := []) (gs := []) ⟨fun _ => Iff.rfl,rfl,rfl⟩ rs

theorem addMask_eq (ns : Pcs.Index) (k : List Nat) :
    (match ns.findIdx? (fun p => p.1 == k) with
     | some _ => ns
     | none => ns ++ [(k,ns.length)]) = addMask ns k := by
  have he : ns.findIdx? (fun p => p.1 == k) = none ↔ k ∉ ns.map Prod.fst := by
    simp only [List.findIdx?_eq_none_iff,List.mem_map,not_exists,not_and,Bool.eq_false_iff,ne_eq,beq_iff_eq]
  unfold addMask
  by_cases hk : k ∈ ns.map Prod.fst
  · rw [ite_eq_left hk]
    cases hg : ns.findIdx? fun p => p.1 == k with
    | none => exact (he.mp hg hk).elim
    | some => rfl
  · rw [ite_eq_right hk, he.mpr hk]

def record (d : Data) (b : Pcs.Row) := (tagged d b.1,Pcs.key b)

theorem pass2_all (d : Data) (hn : ∀ b ∈ rs, b.2.1.Nodup) (ns : Pcs.Index)
    (cs : List (Opening.Ref Nat × List Nat)) :
    pass2 ((rs.map (emptyCD d))) ns cs =
      (cs.reverse ++ rs.map (record d),numbering rs ns) := by
  induction rs generalizing ns cs with
  | nil => simp [pass2,numbering]
  | cons b bs ih =>
    rw [List.map_cons,pass2]
    have hs : natSort (emptyCD d b).pointIndices.toList = Pcs.key b :=
      natSort_eq_btreeSetFromList_of_nodup _ (hn b List.mem_cons_self)
    rw [hs]
    rw [ih (fun y hy => hn _ (List.mem_cons_of_mem _ hy)),List.reverse_cons,
      List.append_assoc,List.singleton_append,List.map_cons]
    apply congrArg₂ Prod.mk rfl
    conv => rhs; change numbering bs (addMask ns (Pcs.key b));rw [← addMask_eq]
    cases ns.findIdx? (fun p => p.1 == Pcs.key b) <;> rfl

theorem Stream.second (h : Stream v l qs) :
    pass2 ((rows qs).map (emptyCD l.data)) [] [] =
      ((rows qs).map (record l.data),numbering (rows qs)) :=
  pass2_all l.data (Pcs.fits h.unique).distinct [] []

#assert_axioms Stream.second [propext, Classical.choice, Quot.sound] native []
#assert_axioms numbered [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
