import Midfall.Compiler.Coverage.Flow.PcsTypeExpr

/-! Composition of template checks through sequential declarations, nested blocks and compiler loops. -/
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

abbrev table := Syntax.Typing.common

structure Step (d : Nat) (e : Env) (b : Body) (f : Env) : Prop where
  noFns : prototypes b = []
  checked : ∀ ⦃γ : Ctx⦄, Fits e γ →
    Syntax.Typing.seq d table γ b = true ∧ Fits f (γ.afterAll b)

theorem Step.region (h : Step d e b f) (he : Fits e γ) :
    region (d+1) table γ b = true := by
  have hg : γ.enter b = γ := by rw [Ctx.enter,h.noFns]; rfl
  rw [region_eq,h.noFns,hg]
  refine ⟨?_,(h.checked he).1⟩
  simp [Syntax.Typing.Free,Syntax.Typing.Local]

theorem Step.nil : Step d e [] e := ⟨rfl,fun _ h => ⟨rfl,h⟩⟩

theorem Step.append (h : Step d e b f) (j : Step d f c g) : Step d e (b ++ c) g := by
  constructor
  · rw [prototypes,List.filterMap_append]
    exact congrArg₂ List.append h.noFns j.noFns
  intro γ he
  obtain ⟨ha,hf⟩ := h.checked he
  obtain ⟨hb,hg⟩ := j.checked hf
  rw [seq_append,ha,hb,Ctx.afterAll,List.foldl_append]
  exact ⟨rfl,hg⟩

theorem Step.cons {s : S} (h : Step d e [s] f) (j : Step d f c g) :
    Step d e (s :: c) g := h.append j

theorem Step.single {s : S} (hp : prototypes [s] = [])
    (h : ∀ ⦃γ : Ctx⦄, Fits e γ →
      Syntax.Typing.line (Syntax.Typing.region d table) table γ s = true ∧ Fits f (γ.after s)) :
    Step d e [s] f := by
  refine ⟨hp,?_⟩
  intro γ he
  obtain ⟨hl,hf⟩ := h he
  unfold Syntax.Typing.seq
  rw [Syntax.Typing.spine,hl,Syntax.Typing.spine]
  exact ⟨rfl,hf⟩

theorem Step.bind (hs : Static e.fixed s) (hx : Check e 0 1 x) :
    Step d e [ylet s x] (e.add s) := by
  apply single rfl
  intro γ he
  refine ⟨?_,he.bind hs _⟩
  rw [ylet,Syntax.Typing.line,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by simp,he.fresh hs⟩,hx he⟩

theorem Step.put (hs : s ∈ stems) (hi : ¬ e.tags s i) (hx : Check e 0 1 x) :
    Step d e [ylet (numbered s i) x] (e.put s i) := by
  apply single rfl
  intro γ he
  refine ⟨?_,he.put hs i _⟩
  rw [ylet,Syntax.Typing.line,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by simp,he.fresh_id hs hi⟩,hx he⟩

theorem Step.assign (hs : e.Var s) (ht : s ≠ "vk" ∧ s ≠ "quotientEvaluator")
    (hx : Check e 0 1 x) : Step d e [yset s x] e := by
  apply single rfl
  intro γ he
  refine ⟨?_,he⟩
  rw [yset,Syntax.Typing.line,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨by simp,by simp,?_⟩,hx he⟩
  intro t ht'
  cases List.mem_singleton.mp ht'
  exact ⟨(he.member _).mpr hs,ht⟩

theorem Step.setId (hs : s ∈ stems) (hi : e.tags s i) (hx : Check e 0 1 x) :
    Step d e [yset (numbered s i) x] e := by
  refine assign (.number hs hi) ?_ hx
  have hm : stem (numbered s i) ∈ stems := by rw [numbered,PcsText.stem_eq hs]; exact hs
  exact ⟨fun eq => main_static "vk" (by decide +kernel) (eq ▸ hm),
    fun eq => main_static "quotientEvaluator" (by decide +kernel) (eq ▸ hm)⟩

theorem Step.run (hx : Check e 0 0 x) : Step d e [yexpr x] e :=
  single rfl (fun _ he => ⟨hx he,he⟩)

theorem Step.cond (hx : Check e 0 1 x) (hb : Step d e b f) :
    Step (d+1) e [yif x b] e := by
  apply single rfl
  intro γ he
  refine ⟨?_,he⟩
  rw [yif,Syntax.Typing.line,Bool.and_eq_true]
  exact ⟨hx he,hb.region he⟩

theorem Step.block (hb : Step d e b f) : Step (d+1) e [yblock b] e :=
  single rfl (fun _ he => ⟨hb.region he,he⟩)

theorem Step.loop {ini post : Body} {h : Env}
    (hi : Step d e ini f) (hx : Check f 0 1 x)
    (hp : Step d f post h) (hb : Step d f b g) :
    Step (d+1) e [yfor ini x post b] e := by
  apply single rfl
  intro γ he
  have hf := (hi.checked he).2
  refine ⟨?_,he⟩
  simp only [yfor,Syntax.Typing.line,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨hi.noFns,hi.region (he.loop false true)⟩,hx hf⟩,hp.region (hf.loop false false)⟩,
    hb.region (hf.loop true false)⟩

theorem Step.main (h : Step 61 Env.start b e) : Syntax.Typing.region 62 table Syntax.Typing.main b = true :=
  h.region initial

#assert_axioms Step.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Step.put [propext, Classical.choice, Quot.sound] native []
#assert_axioms Step.main [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
