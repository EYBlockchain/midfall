import Midfall.Compiler.Coverage.Flow.PcsTypeExpansion

/-! The final-MSM pair cursor is a fresh subscript for linearization temporaries. -/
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

open PcsCode (Cursor addr)
variable {m : ConstraintSystemMeta} {dat : Data} {w : VerifierMemoryLayout}
    {tr : Bool} {q cur : String} {acc : Cursor} {es : List CommitmentEntry} {cmt : CommitmentEntry}

open PcsCode (finalPass)

def liveEnv (e : Env) (k : Nat) := (e.put "lin_query_scalar_" k).put "lin_cur_scalar_" k

theorem FinalEnv.advance (h : FinalEnv e n k) (hi : k < i) : FinalEnv (liveEnv e k) n i := by
  refine ⟨h.value,h.split,h.scale,fun j hj hj' => .inr (.inr (h.power j hj hj')),?_⟩
  intro j hj
  obtain ⟨ha,hb⟩ := h.fresh j (by omega)
  simp [liveEnv,Env.put,mark,ha,hb,show j ≠ k by omega]

theorem bindings (h : FinalEnv e n k) (hi : i < 2000) (hj : j < n) :
    Step d e (PcsCode.bindings (finalPass w) (query k) (current k) (pcsFinalMsmScalar j i))
      (liveEnv e k) := by
  obtain ⟨ha,hb⟩ := h.fresh k (Nat.le_refl _)
  have hc : ¬(e.put "lin_query_scalar_" k).tags "lin_cur_scalar_" k := by
    simp [Env.put,mark,hb]
  exact Step.cons (Step.put (by decide) ha (scalar h hi hj (by decide)))
    (Step.put (by decide) hc (op31 (by decide) rfl (named (by decide) (by decide) (.inl ⟨rfl,rfl⟩))
      (fixed (by decide) h.scale) (outer (by decide) (by decide))))

def Tracked (d : Nat) (e : Env) (n : Nat) (acc : Cursor) : Prop :=
  ∃ f, Step d e acc.2 f ∧ FinalEnv f n acc.1

theorem step (h : PcsText.Inputs m dat w) (hl : 0 < linearizationTermCount m)
    (hs : Tracked d e n acc) (hi : i < 2000) (hj : j < n)
    (hc : Readable cmt.comm.base.value)
    (hk : (PcsCode.step m dat (finalPass w) j acc (i,cmt)).1 ≤ 2^64) :
    Tracked d e n (PcsCode.step m dat (finalPass w) j acc (i,cmt)) := by
  rw [PcsCode.step_cursor] at hk
  have hb : acc.1 ≤ 2^64 := (Nat.le_add_right _ _).trans hk
  simp only [PcsCode.step,Pcs.Render.cost] at hk ⊢
  split
  · exact hs
  · rename_i ha
    rw [ite_eq_right ha] at hk
    obtain ⟨f,hf,hg⟩ := hs
    split
    · rename_i hx
      rw [ite_eq_left hx] at hk
      refine ⟨liveEnv f acc.1, (hf.append (bindings (w := w) hg hi hj)).append ?_,
        hg.advance ?_⟩
      · exact expansion h hk (.inr (.inl ⟨rfl,rfl⟩)) (.inl ⟨rfl,rfl⟩) hg.split
      · dsimp only
        rw [PcsCode.expansion_cursor]
        omega
    · exact ⟨f,hf.append (pair (PcsText.addrFits h.base hb) (pointer (by decide) hc)
        (scalar hg hi hj (by decide))), hg.weaken (Nat.le_succ _)⟩

#assert_axioms step [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
