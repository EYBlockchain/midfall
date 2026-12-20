import Midfall.Compiler.Coverage.SyntaxSection

/-! Compose declarations at the exact string level. The simplifier
only combines closed runs of characters and emits kernel-checked
equalities for them. -/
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

def lf (x y : String) : String := x ++ "\n" ++ y

theorem lf_chars (x y : String) : (lf x y).toList = Lex.join x.toList y.toList := by
  simp only [lf,String.toList_append,List.append_assoc,Text.literalChars]
  rfl

theorem Section.lf {x y : String} {ts us : Toks} {xs ys : Table}
    (h : Section x.toList ts xs) (k : Section y.toList us ys) :
    Section (Syntax.lf x y).toList (ts ++ us) (xs ++ ys) :=
  by rw [lf_chars]; exact h.join k

private theorem concat {x y z : String} (e : x ++ y = z) (tail : String) :
    x ++ (y ++ tail) = z ++ tail := by rw [←String.append_assoc,e]

open Lean Meta in
simproc_decl combine ((_:String) ++ (_:String)) := fun e => do
  let .lit (.strVal x) := e.appFn!.appArg! | return .continue
  let rest := e.appArg!
  if let .lit (.strVal y) := rest then
    return .done { expr := mkStrLit (x ++ y), proof? := some (← mkEqRefl e) }
  unless rest.isAppOfArity ``HAppend.hAppend 6 do return .continue
  let .lit (.strVal y) := rest.appFn!.appArg! | return .continue
  let front := mkApp e.appFn! (mkStrLit y)
  let total := mkStrLit (x ++ y)
  let rhs := mkApp2 e.appFn!.appFn! total rest.appArg!
  let eq := mkApp5 (mkConst ``concat) (mkStrLit x) (mkStrLit y) total
    (← mkEqRefl front) rest.appArg!
  return .visit { expr := rhs, proof? := some eq }

def lead (x : String) (lo hi : Nat) :=
  "    uint256 internal constant " ++ String.ofList (List.replicate lo ' ') ++ x ++
    String.ofList (List.replicate (hi+1) ' ') ++ "= "

open Lean Meta in
simproc_decl formatLead (lead _ _ _) := fun e => do
  let .lit (.strVal x) := e.appFn!.appFn!.appArg! | return .continue
  let some lo ← getNatValue? e.appFn!.appArg! | return .continue
  let some hi ← getNatValue? e.appArg! | return .continue
  let v := "    uint256 internal constant " ++ String.ofList (List.replicate lo ' ') ++ x ++
    String.ofList (List.replicate (hi + 1) ' ') ++ "= "
  return .done {expr := mkStrLit v, proof? := some (← mkEqRefl e)}

def endWord (a : Bool) : String := if a then ";   // 4 words" else ";"

theorem Section.print {x v head : String} {n lo hi : Nat}
    (hx : Key x) (hn : Printed v.toList n) (a : Bool) (h : head = lead x lo hi) :
    Section (head ++ v ++ endWord a).toList (declaration (x,n)) [(x,n)] := by
  have e : (endWord a).toList = ';' :: Rows.remark a := by cases a <;> decide +kernel
  have p := marked hx hn lo hi a
  rw [h]
  simp only [lead,String.toList_append,String.toList_ofList,e,List.append_assoc,
    decl,Rows.uint,Text.introText,paddedName,Text.literalChars,List.cons_append,List.nil_append] at p ⊢
  exact p

def row (x : String) (lo hi : Nat) (v : String) (mark : Bool := false) :=
  lead x lo hi ++ v ++ endWord mark

theorem Section.row {x v : String} {n : Nat} (lo hi : Nat)
    (hx : Key x) (hn : Printed v.toList n) (a : Bool := false) :
    Section (Syntax.row x lo hi v a).toList (declaration (x,n)) [(x,n)] :=
  Section.print (hi := hi) (lo := lo) hx hn a rfl

#assert_axioms Section.row [propext, Classical.choice, Quot.sound] native []
#assert_axioms Section.lf [propext, Classical.choice, Quot.sound] native []
#assert_axioms Section.print [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
