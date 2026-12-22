import Midfall.Gen.SolText

/-!
# Midfall.Gen.Names: every constant named in the assembly has the declared value

## Purpose
The printed assembly writes many numbers as the name of a Solidity constant (`FR_MODULUS`,
`VK_MPTR`). The code the theorems speak of has the number; the printed text has the name, and what
the name stands for is said elsewhere, in the contract's constants section. A builder that put a
wrong value behind a name would give the right text and a theorem about other code. This file is the
test that finds such a name. The generator refuses such a contract by a stronger test, `textOk` of
`Midfall.Gen.Printable`; the list here goes into its error message, and the tests use it to say
which constant is wrong. Layer 3 (`Gen`) of SPEC §5.3.

## Main definitions
* `namesE`, `namesL`: the names an expression and a list of statements use, each with its value.
* `namesAgree`: every name in a contract's assembly is declared once, with that value.

## Main statements
None (a program).

## Proof strategy
Not applicable.

## Assumptions
None. `true` is not a constant but Yul's own name for 1.

## References
`Midfall.Ir.NumFmt.name`; `Midfall.Gen.constTable`; SPEC §9 ("Text to tree").
-/
set_option autoImplicit false

namespace Midfall.Gen
open Midfall.Ir

/-- The name a number is written as, if any. -/
def fmtName : NumFmt → Option String
  | .name s => some s
  | .pad _ f => fmtName f
  | _ => none

mutual
/-- The constants an expression names, with the values its literals have. -/
def namesE : CExpr → List (String × Nat)
  | .lit c f => ((fmtName f).map fun s => (s, c)).toList
  | .var _ => []
  | .builtin _ as | .call _ as => namesEs as
  | .brk e | .pad _ e | .note _ e => namesE e
/-- The constants a list of expressions names. -/
def namesEs : List CExpr → List (String × Nat)
  | [] => []
  | e :: es => namesE e ++ namesEs es
end

mutual
/-- The constants a statement names. -/
def namesC : Cst → List (String × Nat)
  | .letDecl _ (some e) | .assign _ e | .expr e => namesE e
  | .letDecl _ none | .leave | .trivia _ => []
  | .block b | .funDef _ _ _ b => namesL b
  | .cond c b _ => namesE c ++ namesL b
  | .forLoop i c p b _ => namesL i ++ namesE c ++ namesL p ++ namesL b
  | .switch e n _ arm _ => namesE e ++ (List.range (n + 1)).flatMap fun j => namesL (arm j)
  | .post _ _ c | .flush c => namesC c
/-- The constants a list of statements names. -/
def namesL : List Cst → List (String × Nat)
  | [] => []
  | c :: cs => namesC c ++ namesL cs
end

/-- The names the assembly of a contract uses, each with its value. -/
def asmNames (ls : List SolLine) : List (String × Nat) :=
  ls.flatMap fun
    | .asm _ body => namesL body
    | _ => []

/-- **The names a contract uses and does not declare with that value**, without repetition. -/
def badNames (ls : List SolLine) : List (String × Nat) :=
  let declared := ("true", 1) :: constTable ls
  (asmNames ls).eraseDups.filter fun p => declared.lookup p.1 ≠ some p.2

/-- **Every name in the assembly has the value the contract declares for it**, and no name is
    declared twice. -/
def namesAgree (ls : List SolLine) : Bool :=
  (badNames ls).isEmpty && decide ((constTable ls).map (·.1)).Nodup

end Midfall.Gen
