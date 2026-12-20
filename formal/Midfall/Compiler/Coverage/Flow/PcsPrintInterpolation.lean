import Midfall.Compiler.Coverage.Flow.PcsPrintSet
import Midfall.Compiler.Coverage.Pcs.Stage
import Midfall.Compiler.Coverage.Flow.PcsPrintWalk
import Midfall.Compiler.Coverage.Flow.PcsPrintPowers

/-! The walk, powers, per-set evaluation blocks and reverse interpolation have the exact grammar. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E)
open Source (Body Toks)
open Scope.Grammar (body expression statement)
open GenAst GenAstPcs

namespace PcsText

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open Coverage.Syntax (Piece Fenced Comment Numeral projected pieceCheck enclosed)
open Coverage.Syntax.Pcs (Printed row rows)
open Backend.Lex (Chars)
open Backend
variable {s t u : String} {ts us : Toks} {b : Body} {xs ys : List String}
    {n i j k p : Nat} {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

variable {m : ConstraintSystemMeta} {d : Data}

theorem offset_le (h : Pcs.Indexed 2000 z) (i : Nat) : offset z i ≤ 4000000 := by
  have e := Pcs.sum (z := 0) (xs := (z.pointSets.take i).map List.length) (n := 2000) (by
    intro r hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact (h.rows _ (List.mem_of_mem_take hu)).2)
  rw [List.length_map,List.length_take] at e
  have hw := h.width
  exact e.trans (by omega)

theorem rotations_le (h : Pcs.Indexed 2000 z) :
    (Pcs.Render.rotations z).length ≤ 4000000 :=
  (Pcs.tree_max _ _).trans ((Pcs.mass (xs := z.pointSets)
      (fun _ h' => (h.rows _ h').2)).trans (Nat.mul_le_mul_right _ h.width))

theorem interpolateComment (n : Nat) :
    Printed ["// f_eval via Horner over " ++ toString n ++ " reversed set(s)"] [] := by
  refine comment (((show Comment " f_eval via Horner over ".toList by decide).append
    (Comment.decimal n)).append (show Comment " reversed set(s)".toList by decide)) ?_
  simp only [String.toList_append,List.append_assoc]
  rfl

theorem interpolation (h : Pcs.Indexed 2000 z) :
    Printed (Pcs.Render.interpolate z)
      (pcsBlock4Ast z.pointSets.length (Pcs.Render.rotations z) z.pointSets) := by
  simp only [Pcs.Render.interpolate,pcsBlock4Ast]
  refine Printed.append (Printed.append (Printed.append
    (skip (interpolateComment _) (literal (by decide +kernel))) ?_) ?_) (literal (by decide +kernel))
  · apply mapped
    rintro ⟨j,x⟩ hj
    have ht := (List.mem_range.mp (List.of_mem_zip hj).1).trans_le (rotations_le h)
    exact rotLocal j x (by change j * 32 < _; omega)
  · rw [← List.flatMap_def]
    apply Printed.flatMap
    intro i hi
    have hi' := List.mem_range.mp (List.mem_reverse.mp hi)
    have hz := getD_mem [] hi'
    have hw := h.width
    obtain ⟨hp,hp'⟩ := h.rows _ hz
    exact set_ok hz hp (by change i * 32 < _; omega)
      (by have := offset_le h i; change (offset z i + _) * 32 < _; omega)

def slots (z : Generator.IntermediateSets) (p : Nat) (bs : Pcs.Render.Grouping) :=
  (enumIdx bs).map fun (i,es) => pcsBlock3Ast i es z p

def Accessible (z : Generator.IntermediateSets) : Prop :=
  ∀ c ∈ z.commitments, ∀ w ∈ c.evals, Readable w.ptr.value

theorem columns (hz : Pcs.Indexed 2000 z) (hg : Pcs.Groups z bs)
    (ha : Accessible z) {es : List CommitmentEntry} (hes : es ∈ bs) : Columns es := by
  have hs {c : CommitmentEntry} (hc : c ∈ es) : c ∈ z.commitments := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hes
    have hi' := hg.size ▸ hi
    have e := Option.some.inj ((hg.set i hi').symm.trans (List.getElem?_eq_getElem hi))
    rw [← e] at hc
    exact (List.mem_filter.mp hc).1
  refine ⟨(hg.limits hz hes).2.trans (by decide),?_, fun c hc => ha _ (hs hc)⟩
  intro c hc
  obtain ⟨r,hr,hc'⟩ := hz.aligned c (hs hc)
  rw [hc']
  exact (hz.rows _ (List.mem_of_getElem? hr)).2.trans (by decide)

theorem relation {α : Type} (xs : List α) {f : α → List String} {g : α → Body}
    (h : ∀ x ∈ xs, Printed (f x) (g x)) :
    List.Forall₂ Printed (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (h _ List.mem_cons_self)
      (ih fun _ hm => h _ (List.mem_cons_of_mem _ hm))

theorem evaluations (h : Pcs.Planned m d z bs) (ha : Accessible z) (hp : p ≤ 2^240) :
    List.Forall₂ Printed ((enumIdx bs).map (Pcs.Render.evaluationAt z p)) (slots z p bs) := by
  apply relation
  rintro ⟨i,es⟩ he
  have hs : es ∈ bs := (List.of_mem_zip he).2
  obtain ⟨e,es,rfl,_⟩ := Pcs.Render.first_safe h hs
  exact evalAt i p z e es (columns h.indexed h.groups ha hs) hp
    ((offset_le h.indexed i).trans (by decide))

#assert_axioms interpolation [propext, Classical.choice, Quot.sound] native []
#assert_axioms evaluations [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
