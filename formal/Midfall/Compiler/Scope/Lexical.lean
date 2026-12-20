import Midfall.Compiler.Scope.Grammar

/-!
The normalized parser accepts values, whereas Solidity also attaches
meaning to spelling. Check the original tokens too. The pragma must
be a single 0.8.30 version token, the bytes32 build ID a 64-digit hex
literal, and uint declarations cannot look like address literals.
Only the generated SPDX line and known documentation tags are allowed
among retained comments, excluding legacy compiler directives.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

namespace Grammar

open Parity (Token)

def license : String := "// SPDX-License-Identifier: CC0-1.0"

def documentation (s : String) : Bool :=
  ["/// @title ","/// @notice ","/// @dev ","/// @return ","/// @param authorizedVk ",
    "/// @param proof ","/// @param instances "].any (s.startsWith ·) &&
    (s.splitOn "@").length == 2 && !(s.contains "SPDX")

def Word (s : String) : Prop :=
  s ≠ "" ∧ s.front.isDigit = false ∧
  ∀ c ∈ s.toList, c.toNat < 128 ∧ (c.isAlphanum = true ∨ c = '_')

instance (s : String) : Decidable (Word s) := by unfold Word; infer_instance

def TokenOK (t : Token) : Prop :=
  match t.kind with
  | .name | .keyword => Word t.spelling
  | .version => t.spelling = "0.8.30"
  | .symbol =>
    t.spelling ∈ ["(",")","{","}",",",".","[","]",";","=",":=","->","&&","=="]
  | .quoted => t.spelling = "\"memory-safe\"" ∨ t.spelling = "\"invalid vk\""
  | .decimal n =>
      t.spelling = toString n ∧ Source.numeral t.spelling.toList = some n ∧ n < 2^256
  | .hex n =>
      t.spelling.startsWith "0x" = true ∧ 3 ≤ t.spelling.length ∧ t.spelling.length ≤ 66 ∧
      Source.numeral t.spelling.toList = some n ∧ n < 2^256
  | .annotation => t.spelling = license ∨ documentation t.spelling = true

instance (t : Token) : Decidable (TokenOK t) := by
  unfold TokenOK
  split <;> infer_instance

def code (ts : List Token) := ts.filter (fun t => t.kind != .annotation)

def Stream (ts : List Token) : Prop :=
  (∀ t ∈ ts, TokenOK t) ∧ ts.head? = some ⟨license,.annotation⟩ ∧
  (ts.filter (fun t => t.spelling == license)).length = 1 ∧
  (code ts).take 4 = [Parity.name "pragma",Parity.name "solidity",Parity.version,
      Parity.symbol ";"] ∧
  ((code ts).filter (fun t => t.kind == .version)).length = 1

instance (ts : List Token) : Decidable (Stream ts) := by unfold Stream; infer_instance

def Unambiguous (t : Token) : Prop :=
  match t.kind with
  | .hex _ => t.spelling.length < 41 ∨ 43 < t.spelling.length
  | _ => True

instance (t : Token) : Decidable (Unambiguous t) := by
  unfold Unambiguous
  split <;> infer_instance

def Build (h : Header) (ts : List Token) : Prop :=
  match (code ts).dropWhile (fun t => t.spelling != "BUILD_ID") with
  | x::a::v::s::_ => x = Parity.name "BUILD_ID" ∧ a = Parity.symbol "=" ∧
      v.kind = .hex h.buildId ∧ v.spelling.length = 66 ∧ s = Parity.symbol ";"
  | _ => False

instance (h : Header) (ts : List Token) : Decidable (Build h ts) := by
  unfold Build
  split <;> infer_instance

def HeaderOK (h : Header) (ts : List Token) : Prop :=
  h.buildId < 2^256 ∧ Build h ts ∧
  ∀ t ∈ (code ts).takeWhile (fun t => t.spelling != "function"), Unambiguous t

instance (h : Header) (ts : List Token) : Decidable (HeaderOK h ts) := by
  unfold HeaderOK
  infer_instance

variable {t : Token} {n : Nat} {ts : List Token} {h : Header}

theorem numeric (ht : TokenOK t) (hn : t.kind = .decimal n ∨ t.kind = .hex n) :
    Source.numeral t.spelling.toList = some n ∧ n < 2^256 := by
  unfold TokenOK at ht
  rcases hn with hn | hn
  · rw [hn] at ht
    exact ht.2
  · rw [hn] at ht
    exact ht.2.2.2

theorem build_spelling (hs : Stream ts) (hh : HeaderOK h ts) :
    ∃ v ∈ ts, v.kind = .hex h.buildId ∧ v.spelling.length = 66 ∧
      v.spelling.startsWith "0x" = true ∧ Source.numeral v.spelling.toList = some h.buildId := by
  have hb := hh.2.1
  unfold Build at hb
  split at hb
  · rename_i x a v s rest he
    have hm : v ∈ (code ts).dropWhile (fun t => t.spelling != "BUILD_ID") := by
      rw [he]
      simp
    have hv : v ∈ ts := by
      suffices v ∈ code ts from (List.mem_filter.mp this).1
      let p := fun t : Token => t.spelling != "BUILD_ID"
      have heq : (code ts).takeWhile p ++ (code ts).dropWhile p = code ts :=
        List.takeWhile_append_dropWhile
      rw [← heq]
      exact List.mem_append.mpr (Or.inr hm)
    have ht := hs.1 _ hv
    unfold TokenOK at ht
    rw [hb.2.2.1] at ht
    exact ⟨v,hv,hb.2.2.1,hb.2.2.2.1,ht.1,ht.2.2.2.1⟩
  · contradiction

structure Spelled (src : Bytes) (expected : Tokens) (ts : List Token) : Prop where
  scanned : Parity.Scanned src ts
  stream : Stream ts
  exact : Parity.project ts = expected

theorem Spelled.original {src : Bytes} {expected : Tokens} (h : Spelled src expected ts) :
    (∃ s, s.toUTF8 = src ∧ Parity.tokens s = some ts) ∧
    Source.lex src = some expected :=
  ⟨h.scanned.utf8,h.scanned.normalized.trans (congrArg some h.exact)⟩

#assert_axioms params [propext] native []
#assert_axioms builtin_name [] native []
#assert_axioms helper_name [propext, Classical.choice, Quot.sound] native []
#assert_axioms numeric [propext, Classical.choice, Quot.sound] native []
#assert_axioms build_spelling [propext, Classical.choice, Quot.sound] native []
#assert_axioms Spelled.original [propext, Classical.choice, Quot.sound] native []

end Grammar

end Midfall.CheckedGenerator.Scope

