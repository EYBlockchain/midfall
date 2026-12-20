import Midfall.Compiler.Coverage.Flow.PcsTypePowers
import Midfall.Compiler.Coverage.Flow.PcsCodeEvaluation

/-! Typing all staged literals, seeds, straight-line folds and final stores in a single point set. -/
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

variable {a a' : CommitmentEntry} {es : List CommitmentEntry} {o : Nat}
open PcsCode (Shape)

def evalEnv (n : Nat) := family Env.start "q_eval_set_" n
def rollEnv (n : Nat) := ((evalEnv n).add "pow_p").add "eval_p"
def rollCounter (n : Nat) := (rollEnv n).add "i"
def rollInner (n : Nat) := (rollCounter n).add "pow"

theorem evalLive (hi : i < n) : (evalEnv n).tags "q_eval_set_" i :=
  family_cell _ _ hi

theorem offset (hi : i < 4000001) : i * wordBytes < 2^256 := by change i * 32 < _; omega

theorem xpower (hd : d + 2 < 64) (hi : i < 2000) : Check e d 1 (x1Pow i) :=
  op11 (by omega) rfl (op21 (by omega) rfl
    (constant hd (by decide +kernel)) (number hd (offset (by omega))))

theorem seed (xs : List Generator.Word) (hr : ∀ v ∈ xs, Readable v.ptr.value) :
    Step d Env.start ((enumIdx xs).map PcsCode.seed) (evalEnv xs.length) := by
  have h : Step d (evalEnv 0) ((enumIdx xs).map PcsCode.seed) (evalEnv xs.length) := by
    apply Step.enumerate evalEnv
    intro i _ v hv
    rw [evalEnv,evalEnv,family_next]
    exact Step.put (by decide) (family_fresh (by exact fun h => h.elim)) (word (by decide) (hr _ hv))
  rwa [evalEnv,family_zero] at h

theorem store (hi : e.tags "q_eval_set_" i)
    (hk : (o+i) * wordBytes < 2^256) :
    Step d e [PcsCode.persist o i] e := by
  refine Step.run (op20 (by decide) rfl ?_ (named (by decide) (by decide) hi))
  exact op21 (by decide) rfl (constant (by decide) (by decide +kernel)) (number (by decide) hk)

theorem stores (ho : o ≤ 4000000) (hn : n ≤ 2000)
    (hs : ∀ i < n, e.tags "q_eval_set_" i) :
    Step d e ((List.range n).map (PcsCode.persist o)) e := by
  apply Step.map
  intro i hi
  have hi' := List.mem_range.mp hi
  exact store (hs i hi') (by change (o+i)*32 < _; omega)

theorem foldAt (h : e.tags "q_eval_set_" i)
    (hx : Check e 2 1 x) (hy : Check e 2 1 y) :
    Step d e [PcsCode.foldAt i x y] e :=
  Step.setId (by decide) h (op31 (by decide) rfl
    (named (by decide) (by decide) h)
    (op31 (by decide) rfl hx hy (outer (by decide) (by decide)))
    (outer (by decide) (by decide)))

theorem straight (h : PcsCode.Shape p o a es) :
    Step d (evalEnv a.evals.length)
      (((enumIdx (a::es)).drop 1).flatMap PcsCode.straight) (evalEnv a.evals.length) := by
  apply Step.flatMap
  rintro ⟨i,c⟩ hc
  have hb := List.of_mem_zip (List.mem_of_mem_drop hc)
  have hi : i < 2000 := (List.mem_range.mp hb.1).trans_le h.count
  apply Step.map
  rintro ⟨k,w⟩ hk
  have hw := List.of_mem_zip hk
  have hk' : k < a.evals.length := (h.width c hb.2) ▸ List.mem_range.mp hw.1
  exact foldAt (evalLive hk') (word (by decide) (h.words _ hb.2 _ hw.2))
    (xpower (by decide) hi)

theorem stage (h : PcsCode.Shape p o a es) :
    Step d Env.start ((enumIdx (a::es)).flatMap (PcsCode.stage p a.evals.length)) Env.start := by
  apply Step.flatMap
  rintro ⟨i,c⟩ hc
  have hb := List.of_mem_zip hc
  have hi : i < 2000 := (List.mem_range.mp hb.1).trans_le h.count
  apply Step.map
  rintro ⟨k,w⟩ hk
  have hw := List.of_mem_zip hk
  have hk' : k < a.evals.length := (h.width c hb.2) ▸ List.mem_range.mp hw.1
  have hx := Nat.mul_le_mul hi.le h.size
  have hp := h.source
  have hn := h.size
  refine Step.run (op20 (by decide) rfl (number (by decide) ?_)
    (pointer (by decide) (h.words _ hb.2 _ hw.2)))
  change p + (i * a.evals.length+k)*32 < _
  omega

#assert_axioms stage [propext, Classical.choice, Quot.sound] native []
#assert_axioms straight [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
