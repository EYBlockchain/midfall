import Midfall.Compiler.Coverage.Flow.AccessBudgetExpansion

/-! Count the final commitment staging, challenge powers, precompile status checks and pairing inputs. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open Scope (S E)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Coverage.Syntax.Budget (count)

namespace PcsBudget

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {α β : Type} {d n i j k p q : Nat} {xs : List α} {ys : List β}
    {m : ConstraintSystemMeta} {dat : Data} {w : VerifierMemoryLayout}
    {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {l : Vm.Plan} {rs ps : List Int} {es : List CommitmentEntry} {c : CommitmentEntry}

theorem groups (h : PcsText.Ready m dat w z bs) : bs.length ≤ 2000 :=
  h.planned.groups.size.trans_le h.planned.indexed.width

theorem group (h : PcsText.Ready m dat w z bs) (a : PcsCode.Cursor)
    (x : Nat × List CommitmentEntry) (hx : x ∈ enumIdx bs) :
    count 62 (PcsCode.group m dat (PcsCode.finalPass w) a x).2 ≤ count 62 a.2 + 1500000 := by
  have he := (h.planned.groups.limits h.planned.indexed (enumMem hx)).2
  rw [PcsCode.group]
  apply (folded _ a (xs := enumIdx x.2) (n := 682)
    (fun st t _ => step h.inputs (PcsCode.finalPass w) x.1 st t)).trans
  rw [enumLen]
  omega

theorem materialize (h : PcsText.Ready m dat w z bs) :
    count 62 (PcsCode.materialize m dat w bs).2 ≤ 3000000000 := by
  have hg := folded (PcsCode.group m dat (PcsCode.finalPass w)) (0,[]) (xs := enumIdx bs)
    (n := 1500000) (group h)
  rw [enumLen] at hg
  exact hg.trans (Nat.add_le_add (Nat.le_refl 0) (Nat.mul_le_mul_right _ (groups h)))

theorem x4Powers (n : Nat) : count 62 (pcsX4PowersAst n true) ≤ 1 + n*2 := by
  rw [pcsX4PowersAst,Budget.append]
  refine Nat.add_le_add (Nat.le_refl 1) ?_
  exact usingBound _ _ _ (List.length_range.le) (fun _ _ => Nat.le_refl 2)

theorem vLines (n : Nat) : count 62 (pcsVLinesAst n) ≤ 2 + n := by
  rw [pcsVLinesAst,Budget.append,Budget.append,simple (d := 61) _ (by intro x; rfl),
    List.length_drop,List.length_range]
  change 1 + (n-1) + 1 ≤ _
  omega

theorem final (h : PcsText.Ready m dat w z bs) :
    count 62 (PcsCode.final m dat w bs true) ≤ 4000000000 := by
  simp only [PcsCode.final,PcsCode.result,Budget.append]
  change 4 + count 62 (pcsX4PowersAst bs.length true) + count 62 (pcsVLinesAst bs.length) +
    count 62 (PcsCode.materialize m dat w bs).2 + 2 + 4 ≤ _
  have hx := x4Powers bs.length
  have hv := vLines bs.length
  have hm := materialize h
  have hn := groups h
  omega

theorem pair (p : Nat) : count 62 (pcsBlock6Ast p) = 19 := rfl

#assert_axioms groups [propext, Classical.choice, Quot.sound] native []
#assert_axioms group [propext, Classical.choice, Quot.sound] native []
#assert_axioms materialize [propext, Classical.choice, Quot.sound] native []
#assert_axioms x4Powers [propext, Classical.choice, Quot.sound] native []
#assert_axioms vLines [propext, Classical.choice, Quot.sound] native []
#assert_axioms final [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair [propext, Classical.choice, Quot.sound] native []
end PcsBudget

end Midfall.CheckedGenerator.Coverage.Flow
