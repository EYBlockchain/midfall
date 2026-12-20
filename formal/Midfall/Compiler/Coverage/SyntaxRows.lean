import Midfall.Compiler.Coverage.SyntaxWords
import Midfall.Compiler.Backend.Header

/-!
The constant inliner uses a line parser unrelated to the Solidity and
Yul tokenizers. This file proves its boundary and numeral lemmas.
-/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Rows
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Source.Key (addr store stores close ast)
open Backend.Lex (Chars)
open YulSemantics.EVM

open Midfall.LoweringV2 (constTableOf Model)
open Backend.Text (row quoted trim splitLoop splitChars matchHead introText)

def fields (cs : Chars) : Table := (Text.table cs).map quoted

variable {cs ds : Chars} {k : Char} {n : Nat}

private theorem split_1 (cs : Chars) (k : Char) :
    splitChars cs [k] = splitLoop [k] cs.length cs [] := rfl

private theorem split_one (k : Char) (cs acc : Chars) (h : k ∉ cs) :
    splitLoop [k] cs.length cs acc = [acc.reverse ++ cs] := by
  induction cs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mem_cons,not_or] at h
    rw [List.length_cons,splitLoop,matchHead,ite_eq_right h.1]
    simp only [ih _ h.2,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]

theorem single (h : k ∉ cs) : splitChars cs [k] = [cs] := split_one k cs [] h

private theorem split_mid (k : Char) (cs ds acc : Chars) :
    splitLoop [k] (cs ++ k :: ds).length (cs ++ k :: ds) acc =
      splitLoop [k] cs.length cs acc ++ splitChars ds [k] := by
  induction cs generalizing acc with
  | nil =>
    simp only [List.nil_append,List.length_cons,List.length_nil,splitLoop,matchHead,ite_true,
      split_1,List.append_nil,List.cons_append]
  | cons x xs ih =>
    rw [List.cons_append,List.length_cons,List.length_cons,splitLoop,splitLoop]
    by_cases e : k = x
    · simp only [matchHead,ite_eq_left e,ih,List.cons_append]
    · simp only [matchHead,ite_eq_right e,ih]

theorem separated (cs ds : Chars) (k : Char) :
    splitChars (cs ++ k :: ds) [k] = splitChars cs [k] ++ splitChars ds [k] :=
  split_mid k cs ds []

theorem join (cs ds : Chars) : fields (Lex.join cs ds) = fields cs ++ fields ds := by
  simp only [fields,Text.table,Lex.join,separated,Text.rows,List.filterMap_append,
    List.filter_append,List.map_append]

theorem read (m : Model) : constTableOf m = fields (renderConstants (partialCtxOfVerifier m)).toList :=
  Text.table_eq m

private theorem digit {c : Char} {v : Nat} (h : Source.hexDigit c = some v) :
    Inline.hexDigitVal c = v := by
  unfold Source.hexDigit at h
  unfold Inline.hexDigitVal
  rw [show (decide (c ≥ '0') && decide (c ≤ '9')) = c.isDigit from rfl]
  split at h
  · rename_i hd
    cases h
    rw [ite_eq_left hd]
    rfl
  · rename_i hd
    rw [ite_eq_right hd]
    split at h
    · rename_i hc
      erw [ite_eq_left hc]
      cases h
      have hb : 97 ≤ c.toNat := Nat.le_trans (by decide : 97 ≤ 'a'.toNat)
        (Char.le_def.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1))
      change c.toNat - 97 + 10 = _
      omega
    · rename_i hc
      erw [ite_eq_right hc]
      split at h
      · rename_i hu
        erw [ite_eq_left hu]
        cases h
        have hb : 65 ≤ c.toNat := Nat.le_trans (by decide : 65 ≤ 'A'.toNat)
          (Char.le_def.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hu).1))
        change c.toNat - 65 + 10 = _
        omega
      · contradiction

private theorem hex_value (xs : Chars) (z : Nat)
    (h : xs.foldlM (fun a c => do return a*16 + (← Source.hexDigit c)) z = some n) :
    xs.foldl (fun a c => a*16 + Inline.hexDigitVal c) z = n := by
  induction xs generalizing z with
  | nil => cases h; rfl
  | cons c xs ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨v,hv,hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,hd,ep⟩ := Option.bind_eq_some_iff.mp hv
    cases ep
    rw [List.foldl_cons,digit hd]
    exact ih _ hs

private theorem dec_value (xs : Chars) (z : Nat) (h : ∀ c ∈ xs, Char.isDigit c = true) :
    xs.foldl (fun a c => if c.isDigit then a*10 + (c.toNat - '0'.toNat) else a) z =
      xs.foldl (fun a c => if c = '_' then a else a*10 + (c.toNat - '0'.toNat)) z := by
  induction xs generalizing z with
  | nil => rfl
  | cons c xs ih =>
    have hd := h _ List.mem_cons_self
    have hc : c ≠ '_' := by rintro rfl; contradiction
    rw [List.foldl_cons,List.foldl_cons,ite_eq_left hd,ite_eq_right hc]
    exact ih _ (fun _ hm => h _ (List.mem_cons_of_mem _ hm))

theorem value (h : Numeral cs n) : Text.literal cs = n := by
  obtain ⟨v,hr,hv⟩ := Option.bind_eq_some_iff.mp h.parsed
  obtain rfl : v = n := by split at hv <;> first | cases hv; rfl | contradiction
  rw [Lex.read_eq] at hr
  rw [Lex.readNumber.eq_def] at hr
  split at hr
  · obtain ⟨_,_,hd⟩ := Option.bind_eq_some_iff.mp hr
    exact hex_value _ 0 hd
  · contradiction
  · contradiction
  · rename_i bad zero nil
    have ne : ['0','x'].isPrefixOf cs ≠ true := by
      intro h
      obtain ⟨xs,he⟩ := List.isPrefixOf_iff_prefix.mp h
      exact bad xs he.symm
    have all : cs.all Char.isDigit = true := by
      obtain ⟨_,hg,_⟩ := Option.bind_eq_some_iff.mp hr
      by_cases ha : (decide (cs.length ≤ 78) && cs.all Char.isDigit) = true
      · exact (Bool.and_eq_true_iff.mp ha).2
      · rw [guard,ite_eq_right ha] at hg
        contradiction
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp hr
    split at eq
    · cases eq
      rw [Text.literal,ite_eq_right ne]
      exact dec_value cs 0 (List.all_eq_true.mp all)
    · contradiction

theorem trim_plain (h : ' ' ∉ cs) : trim cs = cs := by
  have drop (xs : Chars) (hx : ' ' ∉ xs) : xs.dropWhile (· == ' ') = xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      have he : x ≠ ' ' := by rintro rfl; exact hx List.mem_cons_self
      simp only [List.dropWhile_cons,beq_eq_false_iff_ne.mpr he,Bool.false_eq_true,ite_false]
  rw [trim,drop _ h,drop _ (by simpa using h),List.reverse_reverse]

theorem trim_more (m : Nat) (cs : Chars) :
    trim (List.replicate m ' ' ++ cs) = trim cs := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih

theorem trim_last (h : ' ' ∉ cs) (p : Nat) :
    trim (cs ++ List.replicate p ' ') = cs := by
  cases cs with
  | nil => rw [List.nil_append,←List.append_nil (List.replicate p ' '),trim_more]; rfl
  | cons c cs =>
    have he : c ≠ ' ' := by rintro rfl; exact h List.mem_cons_self
    have drop (ys : Chars) : (List.replicate p ' ' ++ ys).dropWhile (· == ' ') =
        ys.dropWhile (· == ' ') := by
      induction p with
      | zero => rfl
      | succ m ih => rw [List.replicate_succ,List.cons_append]; exact ih
    rw [trim,List.cons_append,List.dropWhile_cons]
    simp only [beq_eq_false_iff_ne.mpr he,Bool.false_eq_true,ite_false]
    rw [←List.cons_append,List.reverse_append,List.reverse_replicate,drop]
    have d := trim_plain h
    rw [trim,List.dropWhile_cons] at d
    simpa only [beq_eq_false_iff_ne.mpr he,Bool.false_eq_true,ite_false] using d

def uint (name value : Chars) : Chars :=
  List.replicate 4 ' ' ++ (introText ++ (name ++ ('=' :: ' ' :: (value ++ [';']))))

structure Label (name : Chars) (x : String) : Prop where
  trim : Text.trim name = x.toList
  eq : '=' ∉ name
  lf : '\n' ∉ name
  vk : x ≠ "vk"
  success : x ≠ "success"

instance (name : Chars) (x : String) : Decidable (Label name x) :=
  decidable_of_iff (Text.trim name = x.toList ∧ '=' ∉ name ∧ '\n' ∉ name ∧
    x ≠ "vk" ∧ x ≠ "success") ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
    fun h => ⟨h.trim,h.eq,h.lf,h.vk,h.success⟩⟩

def remark (a : Bool) : Chars := if a then "   // 4 words".toList else []

def marked (a : Bool) (name value : Chars) : Chars :=
  List.replicate 4 ' ' ++ (introText ++ (name ++ ('=' :: ' ' :: (value ++ (';' :: remark a)))))

theorem marked_eq (a : Bool) (name value : Chars) :
    marked a name value = uint name value ++ remark a := by
  simp only [marked,uint,List.append_assoc,List.cons_append,List.nil_append]

theorem marked_declaration {name : Chars} {x : String} (h : Label name x)
    (hn : Numeral cs n) (a : Bool) : fields (marked a name cs) = [(x,n)] := by
  have ns' : ';' ∉ remark a := by cases a <;> decide +kernel
  have ne' : '=' ∉ remark a := by cases a <;> decide +kernel
  have nl' : '\n' ∉ remark a := by cases a <;> decide +kernel
  have ne : '=' ∉ cs := by intro m; have := (hn.digits _ m).1; contradiction
  have ns : ';' ∉ cs := by intro m; have := (hn.digits _ m).1; contradiction
  have nl : '\n' ∉ cs := by intro m; have := (hn.digits _ m).1; contradiction
  have nw : ' ' ∉ cs := by intro m; have := (hn.digits _ m).1; contradiction
  have hv : '\n' ∉ marked a name cs := by
    simp [marked,show '\n' ∉ introText from by decide +kernel,h.lf,nl,nl']
  have trim : Text.trim (marked a name cs) = introText ++
      (name ++ ('=' :: ' ' :: (cs ++ (';' :: remark a)))) := by
    rw [marked,trim_more,Text.trim]
    have drop (xs : Chars) :
        (introText ++ xs).dropWhile (· == ' ') = introText ++ xs := by rfl
    rw [drop]
    let text := introText ++ (name ++ ('=' :: ' ' :: (cs ++ (';' :: remark a))))
    have last : text.reverse.dropWhile (· == ' ') = text.reverse := by
      unfold text
      rw [List.reverse_append,List.reverse_append,List.reverse_cons,
        List.reverse_cons,List.reverse_append]
      cases a <;> rfl
    rw [last,List.reverse_reverse]
  have hv' : row (marked a name cs) = some (x.toList,n) := by
    rw [row,trim]
    have e : introText.isPrefixOf (introText ++ (name ++ ('=' :: ' ' :: (cs ++ (';' :: remark a))))) = true :=
      List.isPrefixOf_iff_prefix.mpr ⟨_,rfl⟩
    simp only [e,ite_true,List.drop_left,separated,single h.eq,
      single (show '=' ∉ ' ' :: (cs ++ (';' :: remark a)) from by simp [ne,ne']),List.cons_append,List.nil_append]
    rw [show ' ' :: (cs ++ (';' :: remark a)) = (' ' :: cs) ++ ';' :: remark a from rfl,separated,
      single (show ';' ∉ ' ' :: cs from by simp [ns]),single ns']
    simp only [h.trim,List.cons_append,List.nil_append]
    rw [show ' ' :: cs = List.replicate 1 ' ' ++ cs from rfl,trim_more,trim_plain nw,value hn]
  have keep : Text.keep (x.toList,n) = true := by
    rw [←Text.keep_eq]
    simpa only [quoted,String.ofList_toList,Bool.and_eq_true,bne_iff_ne] using And.intro h.vk h.success
  simp only [fields,Text.table,single hv,Text.rows,List.filterMap_cons,hv',List.filterMap_nil,
    List.filter_cons,keep,ite_true,List.filter_nil,List.map_cons,List.map_nil,quoted,
    String.ofList_toList]

theorem declaration {name : Chars} {x : String} (h : Label name x)
    (hn : Numeral cs n) : fields (uint name cs) = [(x,n)] := by
  exact marked_declaration h hn false

#assert_axioms marked_declaration [propext, Classical.choice, Quot.sound] native []
#assert_axioms join [propext, Classical.choice, Quot.sound] native []
#assert_axioms read [propext, Classical.choice, Quot.sound] native []
#assert_axioms value [propext, Classical.choice, Quot.sound] native []
#assert_axioms declaration [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Rows
