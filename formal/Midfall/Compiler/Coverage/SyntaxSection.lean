import Midfall.Compiler.Coverage.SyntaxValue

/-! Recovery of Solidity constant lines, with arbitrary spaces on either
side of the identifier. Prove the scanner's exact token sequence and
the result of the independent table reader at the same time. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note words)
open YulSemantics.EVM
open Midfall.LoweringV3 (cAddr)
open Midfall.LoweringV2 (Model constTableOf)


structure Section (cs : Chars) (ws : Toks) (table : Table) : Prop where
  tokens : Lex.Rich Lex.Before cs ws
  fields : Rows.fields cs = table

namespace Section

def check (cs : Chars) (ws : Toks) (table : Table) :=
  Lex.test Lex.Before cs ws && Rows.fields cs == table

variable {a b cs : Chars} {ws ts : Toks} {xs ys : Table} {x : String} {n : Nat}

theorem checked (h : check cs ts xs = true) : Section cs ts xs := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨Lex.rich hl,eq_of_beq hr⟩

theorem join (h : Section a ws xs) (k : Section b ts ys) :
    Section (Lex.join a b) (ws ++ ts) (xs ++ ys) :=
  ⟨h.tokens.before k.tokens,by rw [Rows.join,h.fields,k.fields]⟩

local instance glyphEq : DecidableEq Glyph := by
  intro a b
  cases a <;> cases b
  case symbol.symbol a b => exact decidable_of_iff (a = b) ⟨congrArg _,Glyph.symbol.inj⟩
  case quoted.quoted a b => exact decidable_of_iff (a = b) ⟨congrArg _,Glyph.quoted.inj⟩
  case annotation.annotation a b => exact decidable_of_iff (a = b) ⟨congrArg _,Glyph.annotation.inj⟩
  case identifier.identifier a b => exact decidable_of_iff (a = b) ⟨congrArg _,Glyph.identifier.inj⟩
  case number.number a x b y =>
    exact decidable_of_iff (a = b ∧ x = y)
      ⟨fun e => congrArg₂ Glyph.number e.1 e.2,Glyph.number.inj⟩
  all_goals apply isFalse; intro h; cases h

private def key (s : String) := Glyph.identifier s.toList

private def pre := [key "uint256",key "internal",key "constant"]

private theorem header : Emits (List.replicate 4 ' ' ++ Text.introText) pre :=
  emits (ts := ["uint256","internal","constant"]) (Syntax.literal (by decide +kernel)) (by decide +kernel)

private theorem assignment : Emits ['=',' '] [.symbol "="] :=
  emits (ts := ["="]) (Syntax.literal (by decide +kernel)) (by decide +kernel)

private theorem semi : Emits [';'] [.symbol ";"] :=
  emits (ts := [";"]) (Syntax.literal (by decide +kernel)) (by decide +kernel)

private theorem gap (n : Nat) : Emits (List.replicate n ' ') [] := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl,by simp⟩
  | succ n ih =>
    exact (show Emits [' '] [] from
      emits (ts := []) (Syntax.literal (by decide +kernel)) (by decide +kernel)).append ih

def paddedName (lo hi : Nat) (name : String) :=
  List.replicate lo ' ' ++ (name.toList ++ List.replicate (hi+1) ' ')

def decl (lo hi : Nat) (name : String) := Rows.uint (paddedName lo hi name)

private theorem user (hx : Scope.Grammar.Word x) (lo hi : Nat) :
    Emits (paddedName lo hi x ++ ['=',' ']) [key x,.symbol "="] := by
  have h := (gap (hi+1)).append assignment
  have d : Delimiter (List.replicate (hi+1) ' ' ++ ['=',' ']) :=
    ⟨' ',_,rfl,by decide⟩
  rw [paddedName,List.append_assoc,List.append_assoc]
  exact (gap lo).append (identifier_out hx d h)

private def literalRow (x : String) (cs : Chars) (n : Nat) : List Glyph :=
  pre ++ [key x,.symbol "=", .number cs n,.symbol ";"]

private theorem content (hx : Scope.Grammar.Word x) (hn : Printed cs n) (lo hi : Nat) :
    Emits (decl lo hi x cs) (literalRow x cs n) := by
  have h := (header.append (user hx lo hi)).append
    (hn.out (ds := [';']) (by decide +kernel) semi)
  simpa only [decl,Rows.uint,literalRow,List.append_assoc,List.nil_append,
    List.cons_append] using h

private theorem identifier (x : String) (hne : x ≠ "BUILD_ID") :
    Lex.Before [(key x).token] := by
  constructor
  · intro t ht
    cases List.mem_singleton.mp (List.mem_filter.mp ht).1
    simp only [key,Glyph.token,Parity.name,String.ofList_toList,Unambiguous]
    cases Parity.keywords.contains x <;> exact True.intro
  · intro t ht
    cases List.mem_singleton.mp (List.mem_filter.mp ht).1
    simpa only [key,Glyph.token,Parity.name,String.ofList_toList] using hne

private theorem lead (hne : x ≠ "BUILD_ID") (hn : Printed cs n) :
    Lex.Before ((literalRow x cs n).map Glyph.token) := by
  have p : Lex.Before (pre.map Glyph.token) := by decide +kernel
  have a : Lex.Before [Parity.symbol "="] := by decide +kernel
  have s : Lex.Before [Parity.symbol ";"] := by decide +kernel
  exact Lex.before_append p (Lex.before_append (identifier x hne)
    (Lex.before_append a (Lex.before_append hn.early s)))

private theorem words_eq (x : String) (cs : Chars) (n : Nat) :
    words (literalRow x cs n) = declaration (x,n) := by
  simp only [literalRow,pre,key,words,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,Glyph.words,String.ofList_toList,declaration]
  rfl

structure Key (x : String) : Prop where
  word : Scope.Grammar.Word x
  id : x ≠ "BUILD_ID"
  vk : x ≠ "vk"
  success : x ≠ "success"

instance (x : String) : Decidable (Key x) :=
  decidable_of_iff (Scope.Grammar.Word x ∧ x ≠ "BUILD_ID" ∧ x ≠ "vk" ∧ x ≠ "success")
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.word,h.id,h.vk,h.success⟩⟩

theorem Key.label (h : Key x) (lo hi : Nat) : Rows.Label (paddedName lo hi x) x := by
  have ne : '=' ∉ x.toList := by
    intro m; have := (h.word.2.2 _ m).2; cases this <;> contradiction
  have nl : '\n' ∉ x.toList := by
    intro m; have := (h.word.2.2 _ m).2; cases this <;> contradiction
  have ns : ' ' ∉ x.toList := by
    intro m; have := (h.word.2.2 _ m).2; cases this <;> contradiction
  refine ⟨?_,?_,?_,h.vk,h.success⟩
  · rw [paddedName,Rows.trim_more,Rows.trim_last ns]
  · simp [paddedName,ne]
  · simp [paddedName,nl]

theorem line (hx : Key x) (hn : Printed cs n) (lo hi : Nat) :
    Section (decl lo hi x cs) (declaration (x,n)) [(x,n)] := by
  have h := (content hx.word hn lo hi).rich (lead hx.id hn)
  rw [words_eq] at h
  exact ⟨h,Rows.declaration (hx.label lo hi) hn.toNumeral⟩


private theorem final_note (a : Bool) (acc : List Glyph) :
    scan (Rows.remark a) false [] acc = some acc.reverse := by
  cases a
  · change scan [] false [] acc = some acc.reverse
    rw [scan.eq_2]; rfl
  · change scan (List.replicate 3 ' ' ++ ['/', '/',' ','4',' ','w','o','r','d','s'])
        false [] acc = some acc.reverse
    rw [(gap 3).step]
    simp only [scan.eq_4,show flush [] acc = some acc from rfl,List.reverse_nil,
      List.nil_append,Option.bind_eq_bind,Option.bind_some]
    repeat (rw [scan.eq_3,ite_eq_right (by decide),ite_eq_left (by decide)])
    rw [scan.eq_1]
    rfl

theorem marked (hx : Key x) (hn : Printed cs n) (lo hi : Nat) (a : Bool) :
    Section (decl lo hi x cs ++ Rows.remark a) (declaration (x,n)) [(x,n)] := by
  refine ⟨?_,by rw [decl,← Rows.marked_eq]; exact Rows.marked_declaration (hx.label lo hi) hn.toNumeral a⟩
  have e := content hx.word hn lo hi
  have h : scan (decl lo hi x cs ++ Rows.remark a) false [] [] = some (literalRow x cs n) := by
    rw [e.step,List.append_nil,final_note,List.reverse_reverse]
  obtain ⟨hp,hs⟩ := Lex.Local.simulate h
  rw [words_eq] at hs
  refine ⟨_,⟨hs,hp,(Lex.Local.words_eq _).trans (words_eq ..)⟩,?_,lead hx.id hn⟩
  rw [←Lex.ordinary_iff,List.all_eq_true]
  intro t ht
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
  exact Glyph.sound (e.legal g hg)

def buildWords (n : Nat) : Toks := ["bytes32","public","constant","BUILD_ID","=",toString n,";"]
def buildText (n : Nat) : Chars :=
  "    bytes32 public constant BUILD_ID = ".toList ++ (hexPaddedFilter 64 n).toList ++ [';']

private def startBuild : List Glyph :=
  [key "bytes32",key "public",key "constant",key "BUILD_ID",.symbol "="]

private theorem build_start : Emits "    bytes32 public constant BUILD_ID = ".toList startBuild :=
  emits (ts := ["bytes32","public","constant","BUILD_ID","="])
    (Syntax.literal (by decide +kernel)) (by decide +kernel)

theorem build_fields (hn : n < 2^256) : Rows.fields (buildText n) = [] := by
  have hl : '\n' ∉ (hexPaddedFilter 64 n).toList := by
    intro e
    have := ((Printed.full hn).digits _ e).1
    exact Bool.false_ne_true this
  have h : '\n' ∉ buildText n := by
    simp only [buildText,List.mem_append,hl]
    decide +kernel
  have he : Text.row (buildText n) = none := by
    let p := "bytes32 public constant BUILD_ID = ".toList
    have f : buildText n = List.replicate 4 ' ' ++ (p ++ ((hexPaddedFilter 64 n).toList ++ [';'])) :=
      List.append_assoc _ _ _
    rw [Text.row,f,Rows.trim_more]
    have he (cs : Chars) : Text.trim (p ++ (cs ++ [';'])) = p ++ (cs ++ [';']) := by
      let xs := p ++ (cs ++ [';'])
      have d : xs.dropWhile (· == ' ') = xs := by rfl
      have r : xs.reverse.dropWhile (· == ' ') = xs.reverse := by
        unfold xs
        rw [List.reverse_append,List.reverse_append]
        rfl
      rw [Text.trim,d,r,List.reverse_reverse]
    rw [he]
    rfl
  rw [Rows.fields,Text.table,Rows.single h,Text.rows,List.filterMap_cons,he]
  rfl

private theorem token_eq {t : Parity.Token} {name : String}
    (hp : t.spelling = name) (hk : t.kind = .hex n) : t = ⟨name,.hex n⟩ := by
  cases t
  exact congrArg₂ Parity.Token.mk hp hk

private theorem after_build (hd : Header) (val : String) (len : val.length = 66) :
    Build hd (startBuild.map Glyph.token ++ [⟨val,.hex hd.buildId⟩,Parity.symbol ";"]) :=
  ⟨rfl,rfl,rfl,len,rfl⟩

theorem build {hd : Header} (hn : hd.buildId < 2^256) :
    Lex.Rich (Lex.Last hd) (buildText hd.buildId) (buildWords hd.buildId) := by
  let val := hexPaddedFilter 64 hd.buildId
  have gs := build_start.append ((Printed.full hn).out (ds := [';']) (by decide +kernel) semi)
  have kind : (Glyph.number val.toList hd.buildId).token = ⟨val,.hex hd.buildId⟩ := by
    have e := full_kind hd.buildId
    have sp : (Glyph.number val.toList hd.buildId).token.spelling = val := String.ofList_toList
    exact token_eq sp e
  have h : Lex.Last hd ((startBuild ++ [Glyph.number val.toList hd.buildId,Glyph.symbol ";"]).map
      Glyph.token) := by
    refine ⟨?_,hn,?_⟩
    · have hpre : Lex.Clear (startBuild.map Glyph.token) := by decide +kernel
      have hpost : Lex.Clear [Parity.symbol ";"] := by decide +kernel
      rw [List.map_append,List.map_cons,List.map_cons,List.map_nil]
      exact Lex.clear_append hpre (Lex.clear_append (ts := [(Glyph.number val.toList hd.buildId).token])
        (Printed.full hn).early.1 hpost)
    · have len : val.length = 66 := (String.length_toList).symm.trans (full_length hn)
      rw [List.map_append,List.map_cons,List.map_cons,List.map_nil,kind]
      exact after_build hd val len
  rw [buildText,List.append_assoc]
  have a := gs.rich (P := Lex.Last hd) h
  have e : words (startBuild ++ [Glyph.number val.toList hd.buildId,Glyph.symbol ";"]) =
      buildWords hd.buildId := by
    simp only [startBuild,key,buildWords,words,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,Glyph.words,String.ofList_toList]
    rfl
  rw [e] at a
  exact a

#assert_axioms checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms join [propext, Classical.choice, Quot.sound] native []
#assert_axioms line [propext, Classical.choice, Quot.sound] native []
#assert_axioms marked [propext, Classical.choice, Quot.sound] native []
#assert_axioms build_fields [propext, Classical.choice, Quot.sound] native []
#assert_axioms build [propext, Classical.choice, Quot.sound] native []

end Section
end Midfall.CheckedGenerator.Coverage.Syntax
