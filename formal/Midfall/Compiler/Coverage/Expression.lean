import Midfall.Halo2.Exec.Verifier
import Midfall.Tools.Done

/-! Input-side language and query resolution, independent of quotient planners. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2


/-- The source expressions read by the native verifier identify sites by
index. Solidity operands use a column and a signed rotation. Both names
must denote the same entry of the original query vector. -/
def Site (qs : Array (Column × Rotation)) (i : Option Nat) (c : Nat) (d : Int) : Prop :=
  (i.bind fun k => qs[k]?.map fun q => (q.1.index,q.2.int)) = some (c,d)

instance (qs : Array (Column × Rotation)) (i : Option Nat) (c : Nat) (d : Int) :
    Decidable (Site qs i c d) := by unfold Site; infer_instance

variable {F : Type} {cs : ConstraintSystem F}

/-- Selectors in the key have been converted to fixed queries. The profile
does not have circuit challenges or multi-phase advice. -/
def Term (cs : ConstraintSystem F) : Expression F → Prop
  | .constant _ => True
  | .fixed q => Site cs.fixedQueries q.index q.columnIndex q.rotation.int
  | .advice q => q.phase.val = 0 ∧ Site cs.adviceQueries q.index q.columnIndex q.rotation.int
  | .instance q => Site cs.instanceQueries q.index q.columnIndex q.rotation.int
  | .negated a | .scaled a _ => Term cs a
  | .sum a b | .product a b => Term cs a ∧ Term cs b
  | .selector _ | .challenge _ => False

def term (cs : ConstraintSystem F) : Expression F → Bool
  | .constant _ => true
  | .fixed q => decide (Site cs.fixedQueries q.index q.columnIndex q.rotation.int)
  | .advice q => q.phase.val == 0 && decide (Site cs.adviceQueries q.index q.columnIndex q.rotation.int)
  | .instance q => decide (Site cs.instanceQueries q.index q.columnIndex q.rotation.int)
  | .negated a | .scaled a _ => term cs a
  | .sum a b | .product a b => term cs a && term cs b
  | .selector _ | .challenge _ => false

theorem term_iff (e : Expression F) : term cs e = true ↔ Term cs e := by
  induction e <;> simp_all [term, Term]

instance (cs : ConstraintSystem F) (e : Expression F) : Decidable (Term cs e) :=
  decidable_of_iff _ (term_iff e)

/-- Expression node count, including scalar coefficients from the scaled
constructor, before any optimization. -/
def weight : Expression F → Nat
  | .negated a => 1 + weight a
  | .scaled a _ => 2 + weight a
  | .sum a b | .product a b => 1 + weight a + weight b
  | _ => 1

def height : Expression F → Nat
  | .negated a | .scaled a _ => 1 + height a
  | .sum a b | .product a b => 1 + max (height a) (height b)
  | _ => 1

theorem weight_pos (e : Expression F) : 0 < weight e := by
  cases e <;> simp only [weight] <;> omega

theorem height_le (e : Expression F) : height e ≤ weight e := by
  induction e <;> simp only [height,weight] <;> omega

/-- All gate, lookup, and trash expressions. These are native data. -/
def expressions (cs : ConstraintSystem F) : List (Expression F) :=
  cs.gates.toList.flatMap (fun g => g.polys.toList) ++
  cs.lookups.toList.flatMap (fun l =>
    l.selector :: l.tableExpressions.toList ++ l.inputExpressions.toList.flatMap Array.toList) ++
  cs.trashcans.toList.flatMap (fun t => t.selector :: t.constraintExpressions.toList)

def Nodes (cs : ConstraintSystem F) : Prop := ∀ e ∈ expressions cs, Term cs e

instance (cs : ConstraintSystem F) : Decidable (Nodes cs) := by
  unfold Nodes
  infer_instance

theorem Nodes.gate (h : Nodes cs) {g : Gate F} (hg : g ∈ cs.gates.toList)
    {e : Expression F} (he : e ∈ g.polynomials.toList) : Term cs e :=
  h _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,hg,he⟩)))

theorem bad_site (qs : Array (Column × Rotation)) (c : Nat) (d : Int) :
    ¬ Site qs none c d := by simp [Site]

theorem bad_index (qs : Array (Column × Rotation)) (c : Nat) (d : Int) {i : Nat}
    (hi : qs.size ≤ i) : ¬ Site qs (some i) c d := by
  simp [Site,Array.getElem?_eq_none hi]


#assert_axioms term_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms weight_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms height_le [propext, Classical.choice, Quot.sound] native []
#assert_axioms Nodes.gate [propext, Classical.choice, Quot.sound] native []
#assert_axioms bad_site [propext, Classical.choice, Quot.sound] native []
#assert_axioms bad_index [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
