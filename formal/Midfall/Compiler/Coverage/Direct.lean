import Midfall.Compiler.Coverage.Expression
import Midfall.Compiler.Gates

/-! Derive total expression translation and gate counts from native query well-formedness. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2


variable {F : Type} {cs : ConstraintSystem F}

theorem Site.resolve {qs : Array (Column × Rotation)} {i : Option Nat} {c : Nat} {d : Int}
    (h : Site qs i c d) : Direct.resolve qs i c d = true := decide_eq_true h

theorem Term.lower {e : Expression F} (h : Term cs e) : ∃ x, Direct.lower cs e = some x := by
  induction e with
  | constant => exact ⟨_,rfl⟩
  | selector | challenge => exact False.elim h
  | advice q =>
    rw [Term] at h
    rw [Direct.lower,h.2.resolve]
    exact ⟨_,rfl⟩
  | «instance» q =>
    rw [Term] at h
    rw [Direct.lower,h.resolve]
    exact ⟨_,rfl⟩
  | fixed q =>
    rw [Term] at h
    rw [Direct.lower,h.resolve,ite_eq_left rfl]
    split <;> exact ⟨_,rfl⟩
  | scaled a _ ih | negated a ih =>
    rw [Term] at h
    obtain ⟨x,hx⟩ := ih h
    rw [Direct.lower,hx]
    exact ⟨_,rfl⟩
  | sum a b ih ik | product a b ih ik =>
    rw [Term] at h
    obtain ⟨x,hx⟩ := ih h.1
    obtain ⟨y,hy⟩ := ik h.2
    rw [Direct.lower,hx,hy]
    exact ⟨_,rfl⟩

theorem lower_all {xs : List (Expression F)} (h : ∀ e ∈ xs, Term cs e) :
    ∃ es, xs.mapM (Direct.lower cs) = some es ∧ es.length = xs.length := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := (h _ List.mem_cons_self).lower
    obtain ⟨ys,hys,hl⟩ := ih fun e he => h _ (List.mem_cons_of_mem x he)
    exact ⟨y :: ys,by rw [List.mapM_cons,hy,hys]; rfl,by simp [hl]⟩

theorem Nodes.compile (h : Nodes cs) (gs : List (Gate F))
    (hg : ∀ g ∈ gs, g ∈ cs.gates.toList) :
    ∃ rows, Direct.compileGates cs gs = some rows ∧
      rows.length = (gs.flatMap fun g => g.polys.toList).length := by
  induction gs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons g gs ih =>
    obtain ⟨es,he,hl⟩ := lower_all fun _ he => h.gate (hg _ List.mem_cons_self) he
    obtain ⟨rs,hr,hm⟩ := ih fun _ hh => hg _ (List.mem_cons_of_mem _ hh)
    rw [Direct.compileGates,he,hr]
    exact ⟨(es.map fun e => (Direct.target g,e)) ++ rs,rfl,by simp [hl,hm,Gate.polynomials]⟩

theorem gate_coverage (h : Nodes cs) :
    ∃ rows, Direct.compileGates cs cs.gates.toList = some rows ∧
      rows.length = (cs.gates.toList.flatMap fun g => g.polys.toList).length :=
  h.compile _ fun _ x => x


#assert_axioms Site.resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Term.lower [propext, Classical.choice, Quot.sound] native []
#assert_axioms lower_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Nodes.compile [propext, Classical.choice, Quot.sound] native []
#assert_axioms gate_coverage [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
