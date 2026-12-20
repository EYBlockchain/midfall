import Midfall.Compiler.Backend.Segments
import Midfall.Compiler.Backend.Format

/-!
Certified substitutions for slice-based string operations in the
lossless scanner. All recognizer signatures and source bytes are unchanged.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex

open Midfall Midfall.Generator


open Scope.Grammar
open Parity (Token)


def leading (cs initial : Chars) := initial.isPrefixOf cs
def contains (cs needle : Chars) := needle.isInfixOf_internal cs

theorem leading_eq (s t : String) : s.startsWith t = leading s.toList t.toList := by
  rw [Bool.eq_iff_iff,String.startsWith_string_iff,leading,List.isPrefixOf_iff_prefix]

theorem contains_eq (s t : String) : s.contains t = contains s.toList t.toList := by
  rw [Bool.eq_iff_iff,String.contains_string_iff,contains,List.isInfixOf_internal_iff_isInfix]

def trim (w : Chars) : String :=
  let s := String.ofList w.reverse
  if w.head?.any Char.isWhitespace then s.trimAsciiEnd.toString else s

theorem trim_eq (w : Chars) :
    (String.ofList w.reverse).trimAsciiEnd.toString = trim w := by
  simp only [trim]
  split
  · rfl
  · rename_i h
    have he : (String.ofList w.reverse).endsWith Char.isWhitespace = false := by
      rw [String.endsWith_bool_eq_getLast?,String.toList_ofList,List.getLast?_reverse]
      exact Bool.eq_false_iff.mpr h
    rw [String.Slice.toString_eq]
    change ((String.ofList w.reverse).dropEndWhile Char.isWhitespace).copy = _
    rw [String.dropEndWhile_eq_toSlice he,String.copy_toSlice]

def line (w : Chars) (ts : List Token) : List Token :=
  if decide ('@' ∈ w.reverse) || contains w.reverse ['S','P','D','X'] then
    ⟨"//" ++ trim w,.annotation⟩ :: ts
  else ts

theorem line_eq : Parity.finishLine = line := by
  funext w ts
  simp only [Parity.finishLine,line,String.contains_char_eq,contains_eq,String.toList_ofList,
    trim_eq,Text.literalChars]

def readNumber : Chars → Option Nat
  | '0' :: 'x' :: ds => Source.hexWord ds
  | '0' :: _ :: _ => none
  | [] => none
  | ds => do
    guard (ds.length ≤ 78 && ds.all Char.isDigit)
    if Text.digits ds then some (Text.value ds) else none

theorem read_eq : Source.readNumber = readNumber := by
  funext xs
  simp only [Source.readNumber.eq_def,readNumber.eq_def,Text.decimal_eq,Text.decimal,
    String.toList_ofList]
  rfl

def numeral (w : Chars) : Option Nat := do
  let n ← readNumber w
  if n < 2^256 then some n else none

theorem numeral_eq : Source.numeral = numeral := by
  funext w
  rw [Source.numeral,read_eq]
  rfl

noncomputable def normalized : {f // Source.scan = f} :=
  ⟨_,by
    delta Source.scan Source.scan._unary Source.flush
    rw [numeral_eq]⟩

noncomputable def lossless : {f // Parity.scan = f} :=
  ⟨_,by
    delta Parity.scan Parity.scan._unary Parity.flush Parity.numeric
    rw [numeral_eq,line_eq]⟩

def document (s : String) : Bool :=
  ["/// @title ","/// @notice ","/// @dev ","/// @return ","/// @param authorizedVk ",
    "/// @param proof ","/// @param instances "].any (fun t => leading s.toList t.toList) &&
    (Text.splitChars s.toList ['@']).length == 2 && !(contains s.toList ['S','P','D','X'])

theorem document_eq (s : String) : documentation s = document s := by
  simp only [documentation,document,leading_eq,contains_eq,Text.split,List.length_map,
    Text.literalChars]


def legal (t : Token) : Bool :=
  match t.kind with
  | .name | .keyword => decide (Scope.Grammar.Word t.spelling)
  | .version => t.spelling == "0.8.30"
  | .symbol =>
    ["(",")","{","}",",",".","[","]",";","=",":=","->","&&","=="].contains t.spelling
  | .quoted => t.spelling == "\"memory-safe\"" || t.spelling == "\"invalid vk\""
  | .decimal n =>
    t.spelling == toString n && (numeral t.spelling.toList == some n && decide (n < 2^256))
  | .hex n => leading t.spelling.toList ['0','x'] &&
      (decide (3 ≤ t.spelling.length) && (decide (t.spelling.length ≤ 66) &&
       (numeral t.spelling.toList == some n && decide (n < 2^256))))
  | .annotation => t.spelling == license || document t.spelling

theorem legal_iff (t : Token) : legal t = true ↔ TokenOK t := by
  obtain ⟨s,k⟩ := t
  cases k <;> simp only [legal,TokenOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.contains_iff_mem,beq_iff_eq,numeral_eq,leading_eq,document_eq,Text.literalChars]

def ordinary (t : Token) := legal t && (t.spelling != license && t.kind != .version)

theorem ordinary_iff (ts : List Token) : ts.all ordinary = true ↔ Plain ts := by
  simp only [List.all_eq_true,ordinary,Plain,Bool.and_eq_true,bne_iff_ne,legal_iff]


def start (ts : List Token) :=
  ts.all legal && decide
    (ts.head? = some ⟨license,.annotation⟩ ∧
      (ts.filter (fun t => t.spelling == license)).length = 1 ∧
      (code ts).take 4 = [Parity.name "pragma",Parity.name "solidity",Parity.version,
        Parity.symbol ";"] ∧ ((code ts).filter (fun t => t.kind == .version)).length = 1)

theorem start_iff (ts : List Token) : start ts = true ↔ Stream ts := by
  simp only [start,Scope.Grammar.Stream,Bool.and_eq_true,List.all_eq_true,legal_iff,decide_eq_true_eq]

noncomputable def source (cs : Chars) (ws : Source.Toks) : Bool :=
  normalized.val cs false [] [] == some ws

theorem source_iff (cs : Chars) (ws : Source.Toks) :
    source cs ws = true ↔ Source.scan cs false [] [] = some ws := by
  rw [source,beq_iff_eq,←normalized.property]

noncomputable def check (extra : List Token → Bool) (cs : Chars) (ws : Source.Toks) : Bool :=
  match lossless.val cs false [] [] with
  | some ts => extra ts && Parity.project ts == ws
  | none => false

theorem check_iff (extra : List Token → Bool) (cs : Chars) (ws : Source.Toks)
    (h : source cs ws = true) :
    check extra cs ws = true ↔ ∃ ts, Both cs ws ts ∧ extra ts = true := by
  rw [check,←lossless.property]
  constructor
  · split
    · rename_i ts he
      intro heq
      rw [Bool.and_eq_true,beq_iff_eq] at heq
      exact ⟨ts,⟨(source_iff _ _).mp h,he,heq.2⟩,heq.1⟩
    · intro he; contradiction
  · rintro ⟨ts,he,hx⟩
    rw [he.exact]
    simp only [hx,he.agreement,beq_self_eq_true,Bool.and_true]

variable {cs : Chars} {ws : Source.Toks}

theorem segment (hs : source cs ws = true) (hp : check (·.all ordinary) cs ws = true) :
    Segment cs ws := by
  obtain ⟨ts,h,e⟩ := (check_iff _ _ _ hs).mp hp
  exact ⟨ts,h,(ordinary_iff _).mp e⟩

theorem initial (hs : source cs ws = true) (hp : check start cs ws = true) :
    Prefix cs ws := by
  obtain ⟨ts,h,e⟩ := (check_iff _ _ _ hs).mp hp
  exact ⟨ts,h,(start_iff _).mp e⟩

def frontCheck (hd : Source.Header) (ts : List Token) :=
  start ts && decide (HeaderOK hd ts ∧ ∃ t ∈ code ts, t.spelling = "function")

theorem front {hd : Source.Header} (hs : source cs ws = true)
    (hp : check (frontCheck hd) cs ws = true) : Front hd cs ws := by
  obtain ⟨ts,h,e⟩ := (check_iff _ _ _ hs).mp hp
  simp only [frontCheck,Bool.and_eq_true,start_iff,decide_eq_true_eq] at e
  exact ⟨ts,h,e.1,e.2⟩

#assert_axioms segment [propext, Classical.choice, Quot.sound] native []
#assert_axioms initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms front [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Lex
