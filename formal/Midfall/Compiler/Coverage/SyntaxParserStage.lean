import Midfall.Compiler.Coverage.SyntaxSeen
import Midfall.Compiler.Coverage.SyntaxLoadScope
import Midfall.Compiler.Coverage.SyntaxParserImage

/-! Compose typed transcript phases without enumerating every combination of optional lookup, permutation and trashcan sections. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing.Transcript
open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open GenAst
open Flow (headRaw endRaw squeezeRaw visitRaw optionalRaw rowRaw lookRaw fieldRaw cutRaw)
set_option maxRecDepth 32768
set_option maxHeartbeats 2600000
variable {cs : Table} {a xs ys hs : Names} {γ δ : Ctx} {b f : Body}
  {p : Decider.Shell.Pin} {c : Bool} {extra : Prototypes}
  {n i j k : Nat} {z : Flow.Site}

/-- Only the transcript length and proof cursor are reused after a stage.
All earlier cursors still reserve their names in the enclosing frame. -/
def reused (i : Nat) : Names := if i = 1 then [] else ["buf_len","proof_cptr"]

def env (i : Nat) : Ctx :=
  {seen (walked.take i) with vars := reused i ++ (seen (walked.take i)).vars}

def Space (i : Nat) (xs : Names) : Prop := reused i ⊆ xs ∧ xs ⊆ walked.take i

theorem bridge (h : Supply common cs) (he : Optional extra)
    (p : Decider.Shell.Pin) (c : Bool) (hx : Space i xs) :
    Bridge common (env i) (frame cs p c extra (xs ++ active)) := by
  have hw : Local walked := by decide +kernel
  have hh := bridge_seen h p c he (hw.sub (List.take_subset _ _)) hx.2
  refine ⟨hh.supply,hh.locals,?_,?_,hh.funs,rfl,rfl,rfl⟩
  · intro x hu
    rcases List.mem_append.mp hu with hm|hm
    · exact List.mem_append_left _ (List.mem_append_left _ (hx.1 hm))
    · exact hh.vars hm
  · intro x ha hu
    have hh' := hh.used x ha hu
    simp only [Ctx.used,env,List.mem_append] at hh' ⊢
    tauto

structure Stage (i j : Nat) (b : Body) : Prop where
  scope : ∀ {xs}, Space i xs → Space j (declared b ++ xs)
  chunk : ∀ {cs p c extra xs}, Supply common cs → Optional extra → Space i xs →
    Chunk (frame cs p c extra (xs ++ active)) b

theorem Stage.make (h : seq 63 common (env i) b = true) (hd : declared b = ys)
    (ha : reused j ⊆ ys ++ reused i) (hb : ys ++ walked.take i ⊆ walked.take j) :
    Stage i j b := by
  constructor
  · intro xs hx
    rw [hd]
    constructor
    · intro x h
      rcases List.mem_append.mp (ha h) with h|h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (hx.1 h)
    · intro x h
      rcases List.mem_append.mp h with h|h
      · exact hb (List.mem_append_left _ h)
      · exact hb (List.mem_append_right _ (hx.2 h))
  · intro cs p c extra xs hs he hx
    exact .of_seq (bridge hs he p c hx) h

theorem Stage.join (h : Stage i j b) (g : Stage j k f) : Stage i k (b ++ f) := by
  constructor
  · intro xs hx
    rw [declared_append,List.append_assoc]
    exact g.scope (h.scope hx)
  · intro cs p c extra xs hs he hx
    refine (h.chunk hs he hx).append ?_
    rw [after_frame,← List.append_assoc]
    exact g.chunk hs he (h.scope hx)

theorem Stage.optional {q : Prop} [Decidable q] (h : Stage i j b)
    (ha : reused j ⊆ reused i) (hb : walked.take i ⊆ walked.take j) :
    Stage i j (if q then b else []) := by
  split
  · exact h
  · exact ⟨fun hx => ⟨List.Subset.trans ha hx.1,List.Subset.trans hx.2 hb⟩,fun _ _ _ => .nil _⟩

#assert_axioms bridge [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stage.make [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stage.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stage.optional [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing.Transcript
