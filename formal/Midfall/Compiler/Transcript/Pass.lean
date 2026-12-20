import Midfall.Compiler.Transcript.Schedule

/-! Consecutive reads with all the intermediate transcript states.
The single-step rule requires the real reader to succeed and produce
the value being recorded, not merely advance its byte count. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)
variable {α β γ : Type} {h : Halo2.Hashable α} {t u v : Transcript} {x : α} {xs ys : List α}


inductive Pass (h : Halo2.Hashable α) : Transcript → List α → Transcript → Prop
  | nil (t : Transcript) : Pass h t [] t
  | cons {x : α} {xs : List α} {t u v : Transcript} (one : (tmRead h).run t = .ok (x,u)) (rest : Pass h u xs v) :
      Pass h t (x::xs) v

theorem Pass.single (one : (tmRead h).run t = .ok (x,u)) : Pass h t [x] u :=
  .cons one (.nil u)

theorem Pass.append (a : Pass h t xs u) (b : Pass h u ys v) : Pass h t (xs ++ ys) v := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

theorem Pass.split (e : Pass h t (xs ++ ys) u) : ∃ v, Pass h t xs v ∧ Pass h v ys u := by
  induction xs generalizing t with
  | nil => exact ⟨t, .nil t, e⟩
  | cons x xs ih =>
    cases e with
    | cons h a =>
      obtain ⟨v,hv,hv'⟩ := ih a
      exact ⟨v, .cons h hv, hv'⟩

theorem Pass.go {n : Nat} {acc out : Array α}
    (e : Transcript.readN.go h t acc n = .ok (out,u)) :
    ∃ xs, out.toList = acc.toList ++ xs ∧ Pass h t xs u := by
  induction n generalizing acc t with
  | zero =>
    rw [Transcript.readN.go] at e
    cases e
    exact ⟨[], (List.append_nil _).symm, .nil _⟩
  | succ n ih =>
    rw [Transcript.readN.go] at e
    cases h₁ : t.read h with
    | error => rw [h₁] at e; cases e
    | ok p =>
      obtain ⟨x,v⟩ := p
      rw [h₁] at e
      obtain ⟨xs,hxs,hp⟩ := ih (t := v) (acc := acc.push x) e
      exact ⟨x::xs, by simpa using hxs, .cons ((tmRead_run_eq h _).trans h₁) hp⟩

theorem Pass.many {n : Nat} {out : Array α}
    (e : (tmReadN h n).run t = .ok (out,u)) : Pass h t out.toList u := by
  rw [tmReadN_run_eq, Transcript.readN] at e
  obtain ⟨xs,hx,p⟩ := Pass.go e
  rw [hx]
  exact p

theorem Pass.mapM {zs : List β} {f : β → TranscriptM γ} {out : List γ} (expand : γ → List α)
    (e : (zs.mapM f).run t = .ok (out,u))
    (one : ∀ z ∈ zs, ∀ y a b, (f z).run a = .ok (y,b) → Pass h a (expand y) b) :
    Pass h t (out.flatMap expand) u := by
  induction zs generalizing t out with
  | nil =>
    rw [List.mapM_nil] at e
    cases e
    exact .nil _
  | cons z zs ih =>
    rw [List.mapM_cons] at e
    obtain ⟨y, v, hy, e⟩ := run_bind_ok e
    obtain ⟨tail, _, ht, e⟩ := run_bind_ok e
    cases e
    exact (one z (by simp) y t v hy).append (ih ht (fun w hw => one w (by simp [hw])))

theorem Pass.fold {zs : List β} {f : Array γ → β → TranscriptM (Array γ)} {acc out : Array γ}
    (expand : γ → List α) (e : (zs.foldlM f acc).run t = .ok (out,u))
    (one : ∀ z ∈ zs, ∀ (acc' out' : Array γ) a b, (f acc' z).run a = .ok (out',b) →
      ∃ y, out' = acc'.push y ∧ Pass h a (expand y) b) :
    ∃ ys, out.toList = acc.toList ++ ys ∧ Pass h t (ys.flatMap expand) u := by
  induction zs generalizing acc t with
  | nil =>
    rw [List.foldlM_nil] at e
    cases e
    exact ⟨[], (List.append_nil _).symm, .nil _⟩
  | cons z zs ih =>
    rw [List.foldlM_cons] at e
    obtain ⟨ys, v, hy, e⟩ := run_bind_ok e
    obtain ⟨a, rfl, hm⟩ := one z (by simp) acc ys t v hy
    obtain ⟨tail, eq, ht⟩ := ih e (fun w hw => one w (by simp [hw]))
    exact ⟨a::tail, by simpa using eq, hm.append ht⟩

theorem Pass.foldEmpty {zs : List β} {f : Array γ → β → TranscriptM (Array γ)} {out : Array γ}
    (expand : γ → List α) (e : (zs.foldlM f #[]).run t = .ok (out,u))
    (one : ∀ z ∈ zs, ∀ (acc' out' : Array γ) a b, (f acc' z).run a = .ok (out',b) →
      ∃ y, out' = acc'.push y ∧ Pass h a (expand y) b) :
    Pass h t (out.toList.flatMap expand) u := by
  obtain ⟨ys,eq,hp⟩ := Pass.fold expand e one
  rw [eq]
  exact hp

def absorb (h : Halo2.Hashable α) (initial : Bytes) (xs : List α) : Bytes :=
  xs.foldl (fun b x => ByteArray.append b (h.toInput x)) initial

theorem Pass.absorbed (e : Pass h t xs u) :
    u.hash = t.hash ∧ u.state = absorb h t.state xs ∧
    u.buffer = t.buffer ∧ u.pos = t.pos + xs.length * h.width := by
  induction e with
  | nil => simp [absorb]
  | @cons x xs t u v he _ ih =>
    rw [tmRead_run_eq, Transcript.read] at he
    split at he
    · cases he
    split at he
    · cases he
    cases he
    refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_⟩
    rw [ih.2.2.2, List.length_cons, Nat.succ_mul]
    dsimp [Transcript.common]
    omega

theorem squeeze_facts {x : FrR} (e : (tmSqueezeChallenge (p := r)).run t = .ok (x,u)) :
    u.hash = t.hash ∧ u.state = wordToBytesBE (t.hash t.state) ∧
    x = frOfDigest (bytesToWordBE u.state) ∧ u.buffer = t.buffer ∧ u.pos = t.pos := by
  rw [tmSqueezeChallenge_run_eq, Except.ok.injEq, Prod.mk.injEq] at e
  rw [← e.1, ← e.2]
  simp only [Transcript.squeezeChallenge, Transcript.squeeze, and_self]

#assert_axioms Pass.many [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pass.mapM [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pass.foldEmpty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pass.absorbed [propext, Classical.choice, Quot.sound] native []
#assert_axioms squeeze_facts [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
