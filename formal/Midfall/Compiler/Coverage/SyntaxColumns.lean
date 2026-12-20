import Midfall.Compiler.Backend.Cuts
import Midfall.Compiler.Coverage.SyntaxRender
import Midfall.Compiler.Coverage.SyntaxExtra

/-! Compose the authorized addresses, fixed position declarations, optional
carried-opening costs and trailing Direct constants. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Constants
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note words)
open YulSemantics.EVM
open Midfall.LoweringV3 (cAddr)
open Midfall.LoweringV2 (Model constTableOf)

open Decider
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def pinTable : Shell.Pin → Table
  | some p => Shell.constants p
  | none => []

def pinWords : Shell.Pin → Toks
  | some p => Shell.pinDecl p
  | none => []

def PinSize : Shell.Pin → Prop
  | some p => p.1 < 2^256
  | none => True

def costs (ctx : PartialCtx) : Table :=
  if ctx.expectedHasAccumulator then carryTable ctx else []

def positions (ctx : PartialCtx) := standardTable ctx ++ costs ctx

def front (ctx : PartialCtx) (hash : Word256) (p : Shell.Pin) : String :=
  lf (keyText ctx.vkLen hash ++ optionalText p)
    (standardText ctx ++ (if ctx.expectedHasAccumulator then "\n" ++ carryText ctx else ""))

def earlyWords (ctx : PartialCtx) (hash : Word256) (p : Shell.Pin) : Toks :=
  (keyWords ctx.vkLen hash ++ pinWords p) ++ (positions ctx).flatMap declaration

def head (ctx : PartialCtx) (hash : Word256) (p : Shell.Pin) (xs : Table) : Header :=
  ⟨ctx.vkLen,ctx.vkLen+1,hash.toNat,ctx.buildId.toNat,
    pinTable p ++ (positions ctx ++ (errorsTable ++ xs))⟩

def rest (ctx : PartialCtx) := lastText ctx.buildId.toNat ++ Text.tailText ctx

def lateWords (ctx : PartialCtx) (xs : Table) : Toks :=
  (Section.buildWords ctx.buildId.toNat ++ errorsTable.flatMap declaration) ++ xs.flatMap declaration

variable {ctx : PartialCtx} {p : Shell.Pin} {hash : Word256} {xs : Table}

theorem pin_fields : PinFields p (head ctx hash p xs) := by cases p <;> trivial

theorem standard (h : Fits ctx) :
    Section (standardText ctx).toList ((standardTable ctx).flatMap declaration)
      (standardTable ctx) := by
  simp only [standardTable,List.flatMap_append,List.append_assoc]
  exact (calldata ctx h).lf <|
    (keyMemory ctx h).lf <|
    (challenges ctx h).lf <|
    (evaluations ctx h).lf <|
    (scratch ctx h).lf <|
    (commitments ctx h).lf <|
    (gas ctx h)

theorem addresses (hash : Word256) (hk : ctx.vkLen+1 < 2^256) (hp : PinSize p) :
    Section (keyText ctx.vkLen hash ++ optionalText p).toList
      (keyWords ctx.vkLen hash ++ pinWords p) (keyTable ctx.vkLen hash ++ pinTable p) := by
  have a := key _ hash hk
  cases p with
  | none => simpa only [optionalText,pinTable,pinWords,String.append_empty,List.append_nil] using a
  | some p =>
    have e := a.lf (evaluator p hp)
    rw [lf,String.append_assoc] at e
    exact e

theorem slots (h : Fits ctx) :
    Section (standardText ctx ++
      (if ctx.expectedHasAccumulator then "\n" ++ carryText ctx else "")).toList
      ((positions ctx).flatMap declaration) (positions ctx) := by
  simp only [positions,costs,List.flatMap_append]
  cases ctx.expectedHasAccumulator
  · simpa only [Bool.false_eq_true,ite_false,String.append_empty,List.append_nil,
      List.flatMap_nil] using standard h
  · have e := (standard h).lf (carry ctx h)
    rw [lf,String.append_assoc] at e
    exact e

theorem early (h : Fits ctx) (hash : Word256) (hk : ctx.vkLen+1 < 2^256)
    (hp : PinSize p) :
    Section (front ctx hash p).toList (earlyWords ctx hash p)
      ((keyTable ctx.vkLen hash ++ pinTable p) ++ positions ctx) :=
  (addresses hash hk hp).lf (slots h)

theorem ending (hash : Word256) (p : Shell.Pin) (he : lines ctx = xs.map extraLine)
    (hc : ∀ d ∈ xs, Constant d) :
    Late (head ctx hash p xs) (rest ctx).toList (lateWords ctx xs) (errorsTable ++ xs) := by
  rw [rest,String.toList_append]
  exact (late (hd := head ctx hash p xs) ctx.buildId.isLt).direct he hc

theorem text (hk : ctx.expectedVkCodehash = some hash) (h : Linked ctx p) :
    (renderConstants ctx).toList = '\n' :: Lex.join (front ctx hash p).toList
      (rest ctx).toList := by
  rw [rendered hk h]
  have g : certification ctx hash p = "\n" ++ lf (front ctx hash p) (rest ctx) := by
    simp only [certification,front,rest,lf,String.append_assoc]
  rw [g,String.toList_append,lf_chars]
  simp only [Text.literalChars,List.cons_append,List.nil_append]

#assert_axioms standard [propext, Classical.choice, Quot.sound] native []
#assert_axioms early [propext, Classical.choice, Quot.sound] native []
#assert_axioms ending [propext, Classical.choice, Quot.sound] native []
#assert_axioms text [propext, Classical.choice, Quot.sound] native []

def fixedNames : {names : List String // ∀ c : PartialCtx, (standardTable c).map Prod.fst = names} :=
  ⟨_,by
    intro c
    simp only [standardTable,calldataTable,keyMemoryTable,challengesTable,evaluationsTable,scratchTable,commitmentsTable,gasTable,
      List.map_append,List.map_cons,List.map_nil]
    rfl⟩

theorem before (ctx : PartialCtx) : ∀ d ∈ positions ctx, beforeID d = true := by
  have g : "ERR_BAD_CALLDATA_SHAPE" ∉ (positions ctx).map Prod.fst := by
    rw [positions,List.map_append,fixedNames.property,costs]
    cases ctx.expectedHasAccumulator <;> simp only [Bool.false_eq_true,ite_false,ite_true,
      carryTable,List.map_cons,List.map_nil]
    all_goals decide +kernel
  intro d h
  exact bne_iff_ne.mpr (fun e => g (List.mem_map.mpr ⟨_,h,e⟩))

theorem split_head (ctx : PartialCtx) (xs : Table) :
    let t := positions ctx ++ (errorsTable ++ xs)
    t.takeWhile beforeID = positions ctx ∧ t.dropWhile beforeID = errorsTable ++ xs := by
  dsimp only
  rw [List.takeWhile_append_of_pos (before ctx),List.dropWhile_append_of_pos (before ctx)]
  exact ⟨List.append_nil _,rfl⟩

theorem header_words (ctx : PartialCtx) (hash : Word256) (p : Shell.Pin) (xs : Table) :
    Shell.header p (head ctx hash p xs) =
      (Lex.openingWords ++ earlyWords ctx hash p) ++ lateWords ctx xs := by
  have g := split_head ctx xs
  cases p with
  | none =>
    rw [Shell.header,Grammar.header]
    simp only [head,pinTable,List.nil_append,g.1,g.2,List.flatMap_append,
      earlyWords,lateWords,pinWords,List.append_nil,Lex.openingWords,keyWords,
      keyTable,addressDecl,List.flatMap_cons,List.flatMap_nil,List.append_assoc]
    rfl
  | some p =>
    have e : (head ctx hash (some p) xs).params.drop 2 =
        positions ctx ++ (errorsTable ++ xs) := rfl
    rw [Shell.header]
    simp only [e,g.1,g.2,List.flatMap_append,
      earlyWords,lateWords,pinWords,List.append_nil,Lex.openingWords,keyWords,
      keyTable,addressDecl,List.flatMap_cons,List.flatMap_nil,List.append_assoc]
    rfl

theorem table (ctx : PartialCtx) (hash : Word256) (p : Shell.Pin) (xs : Table) :
    (head ctx hash p xs).constants =
    ((keyTable ctx.vkLen hash ++ pinTable p) ++ positions ctx) ++ (errorsTable ++ xs) := by
  simp only [head,Header.constants,keyTable,List.append_assoc]

structure Readable (ctx : PartialCtx) (hash : Word256) (p : Shell.Pin) (xs : Table)
    : Prop extends Fits ctx where
  authorized : ctx.expectedVkCodehash = some hash
  payload : ctx.vkLen+1 < 2^256
  link : Linked ctx p
  evaluatorSize : PinSize p
  extras : lines ctx = xs.map extraLine
  valid : ∀ d ∈ xs, Constant d

theorem initial_lf (cs : Chars) : Rows.fields ('\n' :: cs) = Rows.fields cs := Rows.join [] cs

theorem Readable.fields (a : Readable ctx hash p xs) :
    Rows.fields (renderConstants ctx).toList = (head ctx hash p xs).constants := by
  rw [text a.authorized a.link]
  rw [initial_lf,Rows.join,table,(early a.toFits hash a.payload a.evaluatorSize).fields,
    (ending hash p a.extras a.valid).fields]

private theorem front_eq (xs ys : Chars) :
    Lex.lead.val ++ '\n' :: Lex.join xs ys = Lex.join (Lex.join Lex.lead.val xs) ys :=
  (Lex.join_assoc Lex.lead.val xs ys).symm

theorem Readable.prefix (a : Readable ctx hash p xs) {chars : Chars} {words : Toks}
    (fn : Lex.Rich Lex.First chars words) :
    Lex.Front (head ctx hash p xs)
      (Lex.join ((vhPrologue ++ renderConstants ctx).toList) chars)
      (Shell.header p (head ctx hash p xs) ++ words) := by
  rw [String.toList_append,Lex.lead.property,text a.authorized a.link,header_words]
  rw [front_eq]
  exact Lex.finish_header (early a.toFits hash a.payload a.evaluatorSize).tokens
    (ending hash p a.extras a.valid).tokens fn

theorem Readable.inlining {m : Model} (a : Readable (partialCtxOfVerifier m) hash p xs) :
    constTableOf m = (head (partialCtxOfVerifier m) hash p xs).constants :=
  (Rows.read m).trans a.fields

#assert_axioms pin_fields [propext] native []
#assert_axioms before [propext, Quot.sound] native []
#assert_axioms header_words [propext, Quot.sound] native []
#assert_axioms Readable.prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Readable.inlining [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Constants
