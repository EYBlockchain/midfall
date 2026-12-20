import Midfall.Compiler.Coverage.SyntaxFence
import Midfall.Compiler.Backend.Replace

/-! Local replacement certificates compose at verified boundaries. No overlap with a subsequent interpolated value is skipped. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Patch
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Backend.Text (Prefix matchHead replaceLoop replaceChars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {ds new xs ys rest tail : Chars} {n k m : Nat}


def Swap (ds new xs ys : Chars) : Prop :=
  ∀ tail out n, xs.length + tail.length ≤ n →
    (∀ k, tail.length ≤ k → replaceLoop ds new k tail = out) →
    replaceLoop ds new n (xs ++ tail) = ys ++ out

theorem Swap.nil (ds new : Chars) : Swap ds new [] [] :=
  fun _ _ n hn h => h n (by simpa only [List.length_nil,Nat.zero_add] using hn)

theorem Swap.compose {us vs : Chars} (h : Swap ds new xs ys) (k : Swap ds new us vs) :
    Swap ds new (xs ++ us) (ys ++ vs) := by
  intro tail out n hn ht
  rw [List.append_assoc,List.append_assoc]
  rw [List.length_append] at hn
  exact h _ _ _ (by rw [List.length_append];omega) (fun _ hk =>
    k _ _ _ (by simpa only [List.length_append] using hk) ht)

theorem Swap.apply (h : Swap ds new xs ys) : replaceChars ds new xs = ys := by
  simpa only [replaceChars,List.append_nil] using h [] [] xs.length (by simp) (by
    intro n _
    cases n <;> rfl)

private theorem exact_head (ds tail : Chars) : matchHead ds (ds ++ tail) = .hit tail := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append,matchHead,ite_true,ih]

theorem Swap.hit (h : ds ≠ []) : Swap ds new ds new := by
  intro tail out n hn ht
  cases ds with
  | nil => contradiction
  | cons d ds =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [List.cons_append,replaceLoop,←List.cons_append,exact_head]
      rw [List.length_cons] at hn
      change new ++ replaceLoop (d :: ds) new n tail = _
      rw [ht n (by omega)]

theorem miss_append (h : matchHead ds xs = .miss) (a b : Chars) :
    matchHead (ds ++ a) (xs ++ b) = .miss := by
  induction ds generalizing xs with
  | nil => contradiction
  | cons d ds ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [List.cons_append,matchHead] at h ⊢
      split at h <;> simp_all

theorem Swap.step {c : Char} (h : Swap ds new xs ys) (hm : matchHead ds (c::xs) = .miss) :
    Swap ds new (c::xs) (c::ys) := by
  intro tail out n hn ht
  rw [List.length_cons] at hn
  cases n with
  | zero => omega
  | succ n =>
    have hm' := miss_append hm [] tail
    rw [List.append_nil,List.cons_append] at hm'
    rw [List.cons_append,List.cons_append,replaceLoop,hm']
    rw [h _ _ _ (by omega) ht]

def Clear (ds : Chars) : Chars → Bool
  | [] => true
  | c :: xs => match matchHead ds (c :: xs) with
    | .miss => Clear ds xs
    | _ => false

theorem Swap.clear (k : Clear ds xs = true) (ext : Chars) :
    Swap (ds ++ ext) new xs xs := by
  induction xs with
  | nil => exact .nil _ _
  | cons c xs ih =>
    rw [Clear] at k
    split at k
    · rename_i h
      exact (ih k).step (by simpa only [List.append_nil] using miss_append h ext [])
    · contradiction

def Safe (ds : Chars) : Chars → Bool
  | [] => true
  | c :: xs => match matchHead ds (c :: xs) with
    | .short => false
    | _ => Safe ds xs

private theorem suffix_safe (ds xs ys : Chars) (h : Safe ds (xs ++ ys) = true) :
    Safe ds ys = true := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    rw [List.cons_append,Safe] at h
    split at h
    · contradiction
    · exact ih h

theorem Swap.segment (hd : ds ≠ []) (hs : Safe ds xs = true) :
    Swap ds new xs (replaceChars ds new xs) := by
  suffices ∃ ys, Swap ds new xs ys by
    obtain ⟨ys,h⟩ := this
    rw [h.apply]
    exact h
  generalize hk : xs.length = k
  induction k using Nat.strong_induction_on generalizing xs with
  | h k ih =>
    cases xs with
    | nil => exact ⟨[],.nil _ _⟩
    | cons c xs =>
      rw [Safe] at hs
      cases h : matchHead ds (c::xs) with
      | short => rw [h] at hs; contradiction
      | miss =>
        rw [h] at hs
        obtain ⟨ys,hk⟩ := ih xs.length (by simp [← hk]) hs rfl
        exact ⟨_,hk.step h⟩
      | hit rest =>
        have he := Text.hit h
        rw [h] at hs
        have hr := suffix_safe ds ds.tail rest (by
          have hnil := congrArg List.tail he
          rw [List.tail_append_of_ne_nil hd] at hnil
          rw [← hnil]
          exact hs)
        obtain ⟨ys,hk⟩ := ih rest.length (by
          rw [← hk,he,List.length_append];have := List.length_pos_of_ne_nil hd;omega) hr rfl
        rw [he]
        exact ⟨_,(Swap.hit hd).compose hk⟩

#assert_axioms Swap.compose [propext, Quot.sound] native []
#assert_axioms Swap.hit [propext, Quot.sound] native []
#assert_axioms Swap.clear [propext, Quot.sound] native []
#assert_axioms Swap.segment [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Patch
