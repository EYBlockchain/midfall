import Midfall.Compiler.Opening.Buckets

/-!
Checked symbolic counterpart of `evalsInnerProduct`. Both native fault
sites and every truncating zip are preserved.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

open Midfall.Lowering (FrR)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times)


def fieldArray (m : Memory) (xs : Array Term) : Array FrR := xs.map (Term.eval m)

def evalsFold (acc : Array Term) : List (Array Term × Term) → Option (Array Term)
  | [] => some acc
  | (xs,a)::rest =>
    if xs.size < acc.size then none else
      let ys := List.zipWith (fun x y => plus x (times y a)) acc.toList xs.toList
      evalsFold ys.toArray rest

def evals (d : Data Nat) := d.evals.map scalarAt

def evalsProduct (weights : List Term) (bs : Bucket) : Option (Array Term) :=
  let rows := bs.map evals
  match rows[0]? with
  | none => none
  | some x =>
    evalsFold (List.replicate x.size (.lit 0 : Term)).toArray (rows.toList.zip weights)

theorem evals_fold (m : Memory) (acc : Array Term) (xs : List (Array Term × Term))
    {ys : Array Term} (h : evalsFold acc xs = some ys) :
    evalsInnerProduct.go (fieldArray m acc)
      (xs.map (Prod.map (fieldArray m) (Term.eval m))) = .ok (fieldArray m ys) := by
  induction xs generalizing acc with
  | nil =>
    rw [evalsFold] at h
    cases h
    rw [List.map_nil,evalsInnerProduct.go]
  | cons x xs ih =>
    obtain ⟨vs,a⟩ := x
    rw [evalsFold] at h
    split at h
    · contradiction
    rename_i hle
    rw [List.map_cons,Prod.map_apply,evalsInnerProduct.go,
      ite_eq_right (by simpa only [fieldArray,Array.size_map] using hle)]
    have hh := ih _ h
    simp only [fieldArray,List.map_toArray,List.map_zipWith,Array.toList_map,List.zipWith_map,
      Vm.Execution.plus_eval,Vm.Execution.times_eval] at hh ⊢
    exact hh

variable {rows : Array (Array Term)} {weights : List Term} {bs : Bucket} {ys : Array Term}

theorem evals_product (m : Memory) (he : evalsProduct weights bs = some ys) :
    evalsInnerProduct ((bs.map evals).map (fieldArray m)) (weights.map (Term.eval m)) =
      .ok (fieldArray m ys) := by
  unfold evalsProduct at he
  dsimp only at he
  rw [evalsInnerProduct,Array.getElem?_map]
  cases hh : (bs.map evals)[0]? with
  | none => rw [hh] at he; contradiction
  | some first =>
    rw [hh] at he
    dsimp only at he
    have hs := evals_fold m _ _ he
    rw [Option.map_some]
    dsimp only
    rw [Array.toList_map,List.zip_map]
    simpa only [fieldArray,Array.size_map,List.map_toArray,List.map_replicate,Term.eval] using hs

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {ι : Inputs G} {u : Rename G} {lin : Point}

omit [Module (ZMod r) (Additive G)] in
theorem Basis.evals_product (hb : Basis ι u lin) (he : evalsProduct weights bs = some ys) :
    evalsInnerProduct (bs.map (asEvals u)) (weights.map (Term.eval ι.scalar)) =
      .ok (fieldArray ι.scalar ys) := by
  have hh : bs.map (asEvals u) = (bs.map evals).map (fieldArray ι.scalar) := by
    unfold asEvals
    simp only [Rename.data,fieldArray,evals,Array.map_map,Function.comp_def]
    rw [show u.eval = (fun t => (scalarAt t).eval ι.scalar) from funext hb.eval]
  rw [hh]
  exact Opening.evals_product _ he

omit [Module (ZMod r) (Additive G)] in
theorem Basis.all_evals (hb : Basis ι u lin) {ds : List Bucket} {zs : List (Array Term)}
    (he : ds.mapM (evalsProduct weights) = some zs) :
    (ds.map (Array.map (asEvals u))).mapM
      (fun xs => evalsInnerProduct xs (weights.map (Term.eval ι.scalar))) =
      .ok (zs.map (fieldArray ι.scalar)) := by
  induction ds generalizing zs with
  | nil =>
    rw [List.mapM_nil] at he
    cases he
    rfl
  | cons b ds ih =>
    rw [List.mapM_cons] at he
    obtain ⟨a,ha,he'⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨rest,hr,hend⟩ := Option.bind_eq_some_iff.mp he'
    cases hend
    rw [List.map_cons,List.mapM_cons,hb.evals_product ha]
    simp only [Bind.bind,Except.bind,ih hr]
    rfl

#assert_axioms Basis.all_evals [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
