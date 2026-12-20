import Midfall.Generator.SplitOnLines
import Midfall.Tools.Done

/-!
The legacy splitter works with UTF-8 byte offsets. This module simulates
its search on character lists for arbitrary separators, including empty,
overlapping and multibyte separators. A partial match at the end of the
input preserves the entire suffix.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Text

open String


inductive Prefix where
  | hit (tail : List Char)
  | miss
  | short

def matchHead : List Char → List Char → Prefix
  | [], t => .hit t
  | _ :: _, [] => .short
  | a :: as, c :: cs => if a = c then matchHead as cs else .miss

theorem hit {needle text tail : List Char} (h : matchHead needle text = .hit tail) :
    text = needle ++ tail := by
  induction needle generalizing text with
  | nil => exact Prefix.hit.inj h
  | cons a as ih =>
    cases text with
    | nil => cases h
    | cons c cs =>
      simp only [matchHead] at h
      split at h
      · rename_i e
        rw [ih h,e]
        rfl
      · cases h

/-- Each iteration consumes a character or an entire separator. -/
def splitLoop (needle : List Char) : Nat → List Char → List Char → List (List Char)
  | 0, t, rev => [rev.reverse ++ t]
  | _ + 1, [], rev => [rev.reverse]
  | n + 1, c :: cs, rev =>
    match matchHead needle (c :: cs) with
    | .hit after => rev.reverse :: splitLoop needle n after []
    | .miss => splitLoop needle n cs (c :: rev)
    | .short => [rev.reverse ++ (c :: cs)]

def splitChars (cs needle : List Char) : List (List Char) :=
  if needle.isEmpty then [cs] else splitLoop needle cs.length cs []

private def pos (l : List Char) : String.Pos.Raw := ⟨String.utf8Len l⟩

private theorem pos_nil : pos [] = 0 := by rfl

private theorem at_end (l : List Char) :
    (pos l).atEnd (String.ofList l) = true := by
  rw [String.atEnd_iff, String.rawEndPos_ofList]
  exact Nat.le_refl _

private theorem not_end (l : List Char) (c : Char) (cs : List Char) :
    (pos l).atEnd (String.ofList (l ++ c :: cs)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [String.atEnd_iff,String.rawEndPos_ofList,String.Pos.Raw.le_iff] at h
  simp only [pos,String.Pos.Raw.byteIdx_mk,String.utf8Len_append,String.utf8Len_cons] at h
  have := Char.utf8Size_pos c
  omega

private theorem read_char (l : List Char) (c : Char) (cs : List Char) :
    (pos l).get (String.ofList (l ++ c :: cs)) = c := get_of_valid _ _

private theorem advance (l : List Char) (c : Char) (cs : List Char) :
    (pos l).next (String.ofList (l ++ c :: cs)) = pos (l ++ [c]) := by
  unfold pos
  rw [next_of_valid]
  simp [String.utf8Len_append,String.utf8Len_cons]

private theorem unoffset (l m : List Char) :
    (pos (l ++ m)).unoffsetBy (pos m) = pos l := by
  apply String.Pos.Raw.ext
  simp [pos,String.Pos.Raw.unoffsetBy,String.utf8Len_append]

private theorem segment (l m r : List Char) :
    (pos l).extract (String.ofList (l ++ m ++ r)) (pos (l ++ m)) = String.ofList m := by
  unfold pos
  rw [String.utf8Len_append,extract_of_valid]

private theorem done (l m : List Char) (sep : String) (j : String.Pos.Raw) (acc : List String) :
    String.splitOnAux (String.ofList (l ++ m)) sep (pos l) (pos (l ++ m)) j acc =
      (String.ofList m :: acc).reverse := by
  rw [String.splitOnAux.eq_1,at_end,ite_eq_left rfl]
  simpa only [List.append_nil] using
    congrArg (fun s => (s :: acc).reverse) (segment l m [])

private def seek (l m p xs ds : List Char) (acc : List String) :=
  String.splitOnAux (String.ofList (l ++ m ++ p ++ xs)) (String.ofList (p ++ ds))
    (pos l) (pos (l ++ m ++ p)) (pos p) acc

private def finish (l m xs ds : List Char) (acc : List String) : Prefix → List String
  | .miss => String.splitOnAux (String.ofList (l ++ m ++ xs)) (String.ofList ds)
      (pos l) ((pos (l ++ m)).next (String.ofList (l ++ m ++ xs))) 0 acc
  | .hit _ => String.splitOnAux (String.ofList (l ++ m ++ xs)) (String.ofList ds)
      (pos (l ++ m ++ ds)) (pos (l ++ m ++ ds)) 0 (String.ofList m :: acc)
  | .short => (String.ofList (m ++ xs) :: acc).reverse

private theorem step (l m p xs ds : List Char) (acc : List String) (h : ds ≠ []) :
    seek l m p xs ds acc = finish l m (p ++ xs) (p ++ ds) acc (matchHead ds xs) := by
  induction xs generalizing p ds with
  | nil =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [seek,List.append_nil,matchHead,finish,List.append_assoc]
      exact done _ _ _ _ _
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      rw [seek,String.splitOnAux.eq_1]
      simp only [not_end,Bool.false_eq_true,ite_false,read_char,advance]
      by_cases hc : d = c
      · subst d
        simp only [beq_self_eq_true,ite_true,matchHead]
        cases ds with
        | nil =>
          rw [at_end,ite_eq_left rfl]
          simp only [matchHead,finish]
          rw [show l ++ m ++ p ++ [c] = l ++ m ++ (p ++ [c]) by simp only [List.append_assoc],
            unoffset]
          rw [show l ++ m ++ p ++ (c :: cs) = l ++ m ++ (p ++ (c :: cs))
            by simp only [List.append_assoc],segment]
        | cons d ds =>
          have he : (pos (p ++ [c])).atEnd (String.ofList (p ++ c :: d :: ds)) = false := by
            simpa only [List.append_assoc,List.cons_append,List.nil_append] using
              not_end (p ++ [c]) d ds
          rw [he,ite_eq_right (by decide : ¬ false = true)]
          simpa only [seek,List.append_assoc,List.cons_append,List.nil_append] using
            ih (p ++ [c]) (d :: ds) (by simp)
      · simp only [matchHead,hc,ite_false,beq_iff_eq,Ne.symm hc,unoffset,finish]
        rw [List.append_assoc (l ++ m)]


private theorem search (ds : List Char) (hd : ds ≠ []) (n : Nat)
    (l m xs : List Char) (acc : List String) (h : xs.length ≤ n) :
    seek l m [] xs ds acc =
      acc.reverse ++ (splitLoop ds n xs m.reverse).map String.ofList := by
  induction n generalizing l m xs acc with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    subst xs
    simp only [seek,List.append_nil,done,splitLoop,List.reverse_reverse,List.reverse_cons,
      List.map_cons,List.map_nil]
  | succ n ih =>
    cases xs with
    | nil =>
      simp only [seek,List.append_nil,done,splitLoop,List.reverse_reverse,List.reverse_cons,
        List.map_cons,List.map_nil]
    | cons c cs =>
      rw [step _ _ _ _ _ _ hd,splitLoop]
      simp only [List.nil_append]
      cases e : matchHead ds (c :: cs) with
      | short =>
        simp only [finish,List.reverse_cons,List.reverse_reverse,List.map_cons,List.map_nil]
      | miss =>
        simp only [finish,advance]
        simpa only [seek,pos_nil,List.append_nil,List.nil_append,List.append_assoc,List.cons_append,
          List.reverse_append,List.reverse_singleton] using
          ih l (m ++ [c]) cs acc (by simpa using h)
      | hit after =>
        have he := hit e
        have hp : 0 < ds.length := List.length_pos_iff.mpr hd
        rw [he,List.length_append] at h
        simp only [finish,List.map_cons,List.reverse_reverse,he]
        simpa only [seek,pos_nil,List.append_nil,List.nil_append,List.append_assoc,List.reverse_cons,
          List.reverse_nil,List.cons_append] using
          ih (l ++ m ++ ds) [] after (String.ofList m :: acc) (by omega)

theorem split_ofList (cs ds : List Char) :
    (String.ofList cs).splitOn (String.ofList ds) = (splitChars cs ds).map String.ofList := by
  by_cases h : ds = []
  · subst ds
    simp [String.splitOn,splitChars]
  · have hs : ¬(String.ofList ds == "") = true := by
      rw [beq_iff_eq,← String.ofList_nil,String.ofList_inj]
      exact h
    rw [String.splitOn,ite_eq_right hs,splitChars,ite_eq_right (by simpa using h)]
    simpa only [seek,pos_nil,List.nil_append,List.reverse_nil] using
      search ds h cs.length [] [] cs [] (Nat.le_refl _)

theorem split (s sep : String) :
    s.splitOn sep = (splitChars s.toList sep.toList).map String.ofList := by
  simpa only [String.ofList_toList] using split_ofList s.toList sep.toList

#assert_axioms split_ofList [propext, Classical.choice, Quot.sound] native []
#assert_axioms split [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Text
