import Midfall.Compiler.Backend.Split
import Init.Data.String.Lemmas.Pattern.String

/-!
The Solidity template substitutes numeric indices using String.replace.
Transfer Lean's validated forward search to a character list traversal.
-/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Backend.Text
open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model


def replaceLoop (ds new : List Char) : Nat → List Char → List Char
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, c :: cs =>
    match matchHead ds (c :: cs) with
    | .hit rest => new ++ replaceLoop ds new n rest
    | .miss => c :: replaceLoop ds new n cs
    | .short => c :: replaceLoop ds new n cs

def replaceChars (ds new xs : List Char) : List Char := replaceLoop ds new xs.length xs

private theorem exactHit (ds tail : List Char) : matchHead ds (ds ++ tail) = .hit tail := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append,matchHead,ite_true,ih]

private theorem needleFold (ds new xs : List Char) (n : Nat) (h : ds ≠ []) :
    replaceLoop ds new (n+1) (ds ++ xs) = new ++ replaceLoop ds new n xs := by
  cases ds with
  | nil => contradiction
  | cons d ds =>
    rw [List.cons_append,replaceLoop,← List.cons_append,exactHit]

private theorem skipFold (ds new cs : List Char) (c : Char) (n : Nat)
    (h : ∀ xs, c :: cs ≠ ds ++ xs) :
    replaceLoop ds new (n+1) (c :: cs) = c :: replaceLoop ds new n cs := by
  rw [replaceLoop]
  split
  · rename_i xs e
    exact False.elim (h xs (hit e))
  · rfl
  · rfl

private def after {s : Slice} (p : s.Pos) := (s.sliceFrom p).copy.toList

private theorem skip (needle : String) (new : List Char) {s : Slice}
    (p : s.Pos) (hp : p ≠ s.endPos) (h : ¬ MatchesAt needle p) (n : Nat) :
    replaceLoop needle.toList new (n+1) (after p) =
      p.get hp :: replaceLoop needle.toList new n (after (p.next hp)) := by
  have he : after p = p.get hp :: after (p.next hp) := by
    unfold after
    rw [(p.splits_next_right hp).copy_sliceFrom_eq,String.toList_append,String.toList_singleton]
    rfl
  rw [he]
  refine skipFold _ _ _ _ _ (fun xs e => h ?_)
  apply ForwardStringSearcher.matchesAt_iff_splits.mpr
  refine ⟨_,String.ofList xs,p.splits.of_eq rfl ?_⟩
  exact String.toList_inj.mp (by rw [String.toList_append,String.toList_ofList]; exact he.trans e)

private theorem skipSegment (needle : String) (new : List Char) {s : Slice}
    (p q : s.Pos) (hle : p ≤ q) (h : ∀ r, p ≤ r → r < q → ¬ MatchesAt needle r)
    (n : Nat) (hn : (after p).length ≤ n) :
    ∃ m, (after q).length ≤ m ∧
      replaceLoop needle.toList new n (after p) =
        (s.slice p q hle).copy.toList ++ replaceLoop needle.toList new m (after q) := by
  induction n generalizing p with
  | zero =>
    have he : p = s.endPos := p.splits.eq_endPos_iff.mpr (String.toList_inj.mp (by
      rw [String.toList_empty]
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)))
    subst p
    have : q = s.endPos := Std.le_antisymm (by simp) hle
    subst q
    exact ⟨0,hn,by simp⟩
  | succ n ih =>
    by_cases hlt : p < q
    · have hp := String.Slice.Pos.ne_endPos_of_lt hlt
      have hn' : (after (p.next hp)).length ≤ n := by
        unfold after at hn
        rw [(p.splits_next_right hp).copy_sliceFrom_eq,String.toList_append,
          String.toList_singleton,List.length_append,List.length_singleton] at hn
        unfold after
        omega
      obtain ⟨m,hm,e⟩ := ih (p.next hp) (String.Slice.Pos.next_le_iff_lt.mpr hlt)
        (fun r h₁ h₂ => h r (Std.le_trans String.Slice.Pos.le_next h₁) h₂) hn'
      refine ⟨m,hm,?_⟩
      rw [skip _ _ _ hp (h _ (Std.le_refl _) hlt),e,String.Slice.copy_slice_eq_append_of_lt hlt,
        String.toList_append,String.toList_singleton]
      rfl
    · obtain rfl := Std.le_antisymm hle (Std.not_lt.mp hlt)
      exact ⟨n+1,hn,by simp⟩


private def substitute {s : Slice} (new acc : String) (step : SearchStep s) : String :=
  match acc, step with
  | acc, .matched .. => acc ++ new.toSlice
  | acc, .rejected i j => acc ++ s.slice! i j

private theorem searchFold {s : Slice} {needle : String} (hd : needle ≠ "")
    (new : String) {p : s.Pos} {zs : List (SearchStep s)}
    (h : IsValidSearchFrom needle p zs) (acc : String) (n : Nat) (hn : (after p).length ≤ n) :
    (zs.foldl (substitute new) acc).toList =
      acc.toList ++ replaceLoop needle.toList new.toList n (after p) := by
  induction h generalizing acc n with
  | endPos => cases n <;> simp [after,replaceLoop]
  | @matched zs p q h _ ih =>
    obtain ⟨t,u,hp,hq⟩ := ForwardStringSearcher.isLongestMatchAt_iff_splits.mp h
    have he : after p = needle.toList ++ after q := by
      unfold after
      rw [hp.copy_sliceFrom_eq,hq.copy_sliceFrom_eq,String.toList_append]
    have hl : needle.toList ≠ [] := fun e => hd (String.toList_inj.mp (by simpa using e))
    have hlen : 0 < needle.toList.length := List.length_pos_iff.mpr hl
    rw [he,List.length_append] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [he,needleFold _ _ _ _ hl,List.foldl_cons,ih _ n (by omega)]
      simp [substitute,List.append_assoc]
  | @mismatched zs p q hlt h _ ih =>
    have hle : p ≤ q := Std.le_of_lt hlt
    obtain ⟨m,hm,e⟩ := skipSegment needle new.toList p q hle h n hn
    rw [List.foldl_cons,ih _ m hm,e]
    simp [substitute,String.Slice.slice!,hle,List.append_assoc]

theorem replace (s needle new : String) (hd : needle ≠ "") :
    (s.replace needle new).toList = replaceChars needle.toList new.toList s.toList := by
  have hz := (ForwardStringSearcher.lawfulToForwardSearcherModel hd).isValidSearchFrom_toList
    s.toSlice
  rw [String.replace,String.Slice.replace,← Std.Iter.foldl_toList]
  simpa only [after,String.Slice.sliceFrom_startPos,String.copy_toSlice,String.toList_empty,
    List.nil_append,replaceChars] using! searchFold hd new hz "" s.toList.length
      (by simp [after])

#assert_axioms replace [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Text
