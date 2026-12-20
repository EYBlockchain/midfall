import Midfall.Compiler.Coverage.Flow.PcsTypeInverse

/-! Interpolation terms, the running denominator and the shared Horner update. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Ctx Names prototypes expressionAllowance)
open Source (Body)
open GenAst GenAstPcs

namespace PcsTyping

set_option maxRecDepth 32768
set_option maxHeartbeats 590000

open Syntax.Typing (Name atom main common line expr seq region region_eq seq_append)
open PcsCode (numbered)
open PcsText (Readable stems stem)
variable {s t u : String} {b c : Body} {x y z : E} {γ : Ctx}
    {n i j k p d ar : Nat} {sets : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

variable {e f g : Env} {v : Pool}

open Pcs.Render (rotations)
variable {m a : Nat} {ps : List Int} {rot : Int}

open PcsCode (batch inverse invName)

def denEnv (a m : Nat) := (revEnv a m 0).add "den_inv"
def valueEnv (a m : Nat) := (denEnv a m).add "eval"
def termEnv (a m n : Nat) := family (valueEnv a m) "term_" n

theorem update (ha : "f_eval" ∈ e.fixed) (hx : "x2" ∈ e.fixed) (hy : "eval" ∈ e.fixed) :
    Step d e [PcsCode.update] e :=
  Step.assign (.fix ha) (by decide) (op31 (by decide) rfl
    (op31 (by decide) rfl (fixed (by decide) ha) (fixed (by decide) hx)
      (outer (by decide) (by decide))) (fixed (by decide) hy) (outer (by decide) (by decide)))

theorem proofEval (hd : d + 2 < 64) (hi : i < 2000) (hx : "Q_EVAL_CPTR" ∈ e.fixed) :
    Check e d 1 (PcsCode.proofEval i) :=
  op11 (by omega) rfl (op21 (by omega) rfl (fixed (by omega) hx)
    (number (by omega) (offset (by omega))))

theorem denom (hm : 0 < m) :
    Step d (revEnv a m 0) ([ylet "den_inv" (yvar (invName m 0))] ++
      ((List.range m).drop 1).map PcsCode.denominator) (denEnv a m) := by
  have hf : Static (revEnv a m 0).fixed "den_inv" := by
    change Static ("bq" :: scope4) _; decide +kernel
  rw [invName,ite_eq_left hm]
  apply Step.append (f := denEnv a m)
  · exact Step.bind hf (named (by decide) (by decide) (.inl ⟨rfl,hm,by omega⟩))
  · apply Step.map
    intro j hj
    have hj' := List.mem_range.mp (List.mem_of_mem_drop hj)
    exact Step.assign (.fix List.mem_cons_self) (by decide)
      (op31 (by decide) rfl (fixed (by decide) List.mem_cons_self)
        (named (by decide) (by decide) (.inl ⟨rfl,hj',by omega⟩))
        (outer (by decide) (by decide)))

theorem term (hj : j < m) (hk : k+m ≤ 4002000) :
    Step d (termEnv a m j) (PcsCode.term k j) (termEnv a m (j+1)) := by
  have hdx : (termEnv a m j).tags "dx_inv_" j := .inr (.inl ⟨rfl,hj,by omega⟩)
  have hlb : (termEnv a m j).tags "lbasis_inv_" j := .inr (.inr (.inl ⟨rfl,hj,by omega⟩))
  have ht : (termEnv a m (j+1)).tags "term_" j := family_cell _ _ (by omega)
  have hf : ¬(valueEnv a m).tags "term_" j := by
    simp [valueEnv,denEnv,revEnv,Env.set,qEnv,Env.add,bpEnv,basisEnv,diffEnv,rotEnv,
      rotBase,family,empty]
  apply Step.cons (f := termEnv a m (j+1))
  · unfold termEnv
    rw [family_next]
    exact Step.put (by decide) (family_fresh hf)
      (op31 (by decide) rfl (op31 (by decide) rfl
        (op11 (by decide) rfl (op21 (by decide) rfl (constant (by decide) (by decide +kernel))
          (number (by decide) (by change (k+j) * 32 < _; omega))))
        (named (by decide) (by decide) hdx) (outer (by decide) (by decide)))
        (named (by decide) (by decide) hlb) (outer (by decide) (by decide)))
  · exact Step.assign (.fix List.mem_cons_self) (by decide)
      (subtract (by decide) (fixed (by decide) List.mem_cons_self) (named (by decide) (by decide) ht))

#assert_axioms term [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
