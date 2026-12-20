import Midfall.Compiler.Opening.Msm
import Midfall.Compiler.Opening.Third

/-!
Reconstruct the term list consumed by native `buildQ`, including its zip
against labels. The linear query carries one scalar and one label per
base, so the native zip never drops a limb or a selector.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

open Midfall.Lowering (FrR)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times)


def scalarAt (a : FrR) : Term :=
  if a = 0 then .lit 0 else .load (0,a.val)

def pointOf (lin : Point) : Ref Nat → Point
  | .onePiece _ i => if i = 0 then [] else unitPoint i
  | .linear _ _ _ => lin

def termLabels {G : Type} (d : Data G) (n : Nat) : Array CommitmentLabel :=
  match d.commitment with
  | .linear _ _ labels => labels
  | _ => arrayReplicate n d.commitmentLabel

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {ι : Inputs G} {m n : Msm G} {x y : G}

variable {u : Rename G} {lin : Point}

/-- The native query can omit selector terms with zero coefficient. The
physical MSM still reads the full table in its planned order. -/
inductive Trim (mem : Memory) : Point → Point → Prop where
  | nil : Trim mem [] []
  | keep {xs ys} (e : Nat × Term) : Trim mem xs ys → Trim mem (e :: xs) (e :: ys)
  | drop {xs ys} {i : Nat} {a : Term} :
      a.eval mem = 0 → Trim mem xs ys → Trim mem ((i,a) :: xs) ys

theorem Trim.prepend {m : Memory} {xs ys : Point} (h : Trim m xs ys) (ps : Point) :
    Trim m (ps ++ xs) (ps ++ ys) := by
  induction ps with
  | nil => exact h
  | cons e ps ih => exact .keep e ih

theorem Trim.refl (m : Memory) (xs : Point) : Trim m xs xs := by
  simpa only [List.append_nil] using (Trim.prepend (m := m) .nil xs)

theorem Trim.sum {xs ys : Point} (h : Trim ι.scalar xs ys) :
    sumPoint ι xs = sumPoint ι ys := by
  induction h with
  | nil => rfl
  | keep e _ ih => rcases e with ⟨i,a⟩; rw [sumPoint,sumPoint,ih]
  | drop he _ ih => rw [sumPoint,he,gsmul_zero,one_mul,ih]

structure Representation (ι : Inputs G) (u : Rename G) (lin : Point) : Prop where
  bases : u.bases = (lin.map (fun e => ι.point e.1)).toArray
  scalars : u.scalars = (lin.map (fun e => e.2.eval ι.scalar)).toArray
  labels : u.labels.size = lin.length

structure Basis (ι : Inputs G) (u : Rename G) (lin : Point) : Prop where
  point : u.point = ι.point
  identity : ι.point 0 = 1
  eval : ∀ a, u.eval a = (scalarAt a).eval ι.scalar
  native : ∃ xs, Trim ι.scalar lin xs ∧ Representation ι u xs

def assemble (acc : Msm G) (ts : List (FrR × G)) (ls : List CommitmentLabel) : Msm G :=
  (ts.zip ls).foldl (fun m e => m.appendTerm e.1.1 e.1.2 e.2) acc

def materialize (d : Data G) : Except Fault (Msm G) := do
  let ts ← d.commitment.asTerms
  pure (assemble MSMKZG.init ts.toList (termLabels d ts.size).toList)

def linearTerms (ι : Inputs G) (lin : Point) : List (FrR × G) :=
  lin.map fun e => (e.2.eval ι.scalar,ι.point e.1)

theorem assemble_denotes (ι : Inputs G) (lin : Point) (ls : List CommitmentLabel)
    (hl : ls.length = lin.length) (hm : Denotes m x) :
    Denotes (assemble m (linearTerms ι lin) ls) (x * sumPoint ι lin) := by
  induction lin generalizing m x ls with
  | nil => simpa [assemble,linearTerms,sumPoint] using hm
  | cons e lin ih =>
    obtain ⟨i,a⟩ := e
    cases ls with
    | nil => cases hl
    | cons l ls =>
      have hs := ih ls (Nat.succ.inj hl) (hm.append (a.eval ι.scalar) (ι.point i) l)
      simpa only [assemble,linearTerms,List.map_cons,List.zip_cons_cons,List.foldl_cons,
        sumPoint,mul_assoc] using hs

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
theorem zip_linear (ι : Inputs G) (lin : Point) :
    ((lin.map (fun e => ι.point e.1)).zip (lin.map (fun e => e.2.eval ι.scalar))).map
      (fun e => (e.2,e.1)) = linearTerms ι lin := by
  induction lin with
  | nil => rfl
  | cons e lin ih =>
    simp only [linearTerms,List.map_cons,List.zip_cons_cons] at ih ⊢
    rw [ih]

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
theorem Representation.linear (hb : Representation ι u lin) :
    (CommitmentReference.linear u.bases u.scalars u.labels).asTerms =
      .ok (linearTerms ι lin).toArray := by
  rw [CommitmentReference.asTerms,hb.bases,hb.scalars]
  simp only [List.size_toArray,List.length_map,bne_self_eq_false,Bool.false_eq_true,
    ↓reduceIte,zip_linear]

theorem Basis.materialize (hb : Basis ι u lin) (d : Data Nat) :
    ∃ m, Opening.materialize (u.data d) = .ok m ∧ Denotes m (sumPoint ι (pointOf lin d.commitment)) := by
  obtain ⟨label,ref,idx,indices,evals⟩ := d
  cases ref with
  | onePiece slot i =>
    refine ⟨MSMKZG.appendTerm MSMKZG.init 1 (u.point i) (u.label (.onePiece slot i)),rfl,?_⟩
    have he : sumPoint ι (pointOf lin (.onePiece slot i)) = u.point i := by
      rw [pointOf,hb.point]
      split
      · subst i; exact hb.identity.symm
      · exact sumPoint_unit ι i
    rw [he]
    exact Denotes.base _ _
  | linear ps ss ls =>
    obtain ⟨xs,hs,hr⟩ := hb.native
    refine ⟨assemble MSMKZG.init (linearTerms ι xs) u.labels.toList,?_,?_⟩
    · simp only [Opening.materialize,Rename.data,Rename.ref,hr.linear,Bind.bind,Except.bind,
        termLabels]
      rfl
    · simpa only [pointOf,one_mul,hs.sum] using assemble_denotes ι xs u.labels.toList
        (by rw [Array.length_toList,hr.labels]) Denotes.init

#assert_axioms Basis.materialize [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
