import Midfall.Compiler.Scope.Execution

/-!
Parse the evaluator as a separate source file. Both lexical agreement
and the expected lowered body are checked against the emitted bytes.
Fallback and contract names cannot also be assembly binders.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl FScope VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun selectSwitch bindZeros restore)
open YulSemantics.EVM

open Midfall.CheckedGenerator.Source (Table Body)

structure Parsed where
  constants : Table
  raw : Body

def contractName := "Halo2QuotientEvaluator"
def introTokens := ["fallback","(",")","external","{"] ++ Source.asmIntro

def parse (src : Bytes) : Option Parsed := do
  let ts ← Source.eat (Source.start contractName) (← Source.lex src)
  let (cs,ts) ← Source.uints ts
  let (raw,ts) ← Source.readBlock (← Source.eat introTokens ts)
  guard (ts == ["}","}"])
  return ⟨cs,raw⟩

def Parsed.body (p : Parsed) : Body :=
  Midfall.Lowering.Inline.inlineContractConstants p.constants p.raw

def Parsed.members (p : Parsed) : List String :=
  p.constants.flatMap Scope.Grammar.declaration ++ introTokens ++
    Scope.Grammar.braces (Scope.Grammar.body p.raw) ++ ["}","}"]

def Parsed.tokens (p : Parsed) : List String :=
  Source.start contractName ++ p.members

def Parsed.Unambiguous (p : Parsed) (ts : List Parity.Token) : Prop :=
  contractName ∉ p.members ∧ "fallback" ∉ Scope.Grammar.body p.raw ∧
  ∀ t ∈ (Scope.Grammar.code ts).takeWhile (fun t => t.spelling != "fallback"),
    Scope.Grammar.Unambiguous t

instance (p : Parsed) (ts : List Parity.Token) : Decidable (p.Unambiguous ts) := by
  unfold Parsed.Unambiguous
  infer_instance

def checkSource (src : Bytes) (expected : Body) : Bool :=
  match parse src,Parity.lex src with
  | some p,some ts =>
    Scope.clean p.constants p.raw &&
    decide (Scope.Grammar.Stream ts ∧ p.Unambiguous ts) &&
    Parity.project ts == p.tokens &&
    YulSemantics.SyntaxEq.stmtsBeq p.body expected
  | _,_ => false

def Bound (src : Bytes) (expected : Body) : Prop :=
  ∃ p ts, parse src = some p ∧ Scope.Grammar.Spelled src p.tokens ts ∧
    p.Unambiguous ts ∧ Scope.Inlined p.constants [] p.raw ∧ p.body = expected

variable {src other : Bytes} {p : Parsed} {expected : Body}

theorem checkSource_sound (ok : checkSource src expected = true) : Bound src expected := by
  unfold checkSource at ok
  split at ok
  · rename_i p ts hp ht
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    exact ⟨p,ts,hp,⟨Parity.lex_iff.mp ht,ok.1.1.2.1,ok.1.2⟩,
      ok.1.1.2.2,Scope.clean_sound ok.1.1.1,YulSemantics.SyntaxEq.stmtsBeq_eq _ _ ok.2⟩
  · contradiction

theorem Bound.parsed (h : Bound src expected) (hp : parse src = some p) :
    Scope.Inlined p.constants [] p.raw ∧ p.body = expected := by
  obtain ⟨_,_,he,_,_,hc,hb⟩ := h
  cases Option.some.inj (he.symm.trans hp)
  exact ⟨hc,hb⟩

def Named (c : ExternalCalls) (g : ExternalGas) (src : Bytes) (s : EvmState)
    (W : VEnv (Dialect c g)) (t : EvmState) (o : Outcome) : Prop :=
  ∃ p, parse src = some p ∧ Scope.Lookup.statements c g p.constants [] s p.raw W t o

theorem Bound.named (h : Bound src expected) {c : ExternalCalls} {g : ExternalGas}
    {s t : EvmState} {W : VEnv (Dialect c g)} {o : Outcome} :
    Named c g src s W t o ↔
    ExecStmts (Dialect c g) [hoist (Dialect c g) expected] [] s expected W t o := by
  obtain ⟨p,_,hp,_,_,hc,rfl⟩ := h
  simp only [Named,hp,Option.some.injEq,exists_eq_left',hc.statements]
  rfl

theorem parse_eq {ts : List Parity.Token}
    (ha : Parity.Scanned src ts) (hb : Parity.Scanned other ts) : parse src = parse other := by
  rw [parse,parse,ha.normalized,hb.normalized]

theorem Bound.transfer {ts : List Parity.Token} (h : Bound src expected)
    (ha : Parity.Scanned src ts) (hb : Parity.Scanned other ts) : Bound other expected := by
  obtain ⟨p,us,hp,hs,hu,hc,he⟩ := h
  obtain rfl : us = ts := Option.some.inj ((Parity.lex_iff.mpr hs.scanned).symm.trans
    (Parity.lex_iff.mpr ha))
  exact ⟨p,_,(parse_eq ha hb).symm.trans hp,⟨hb,hs.stream,hs.exact⟩,hu,hc,he⟩

#assert_axioms checkSource_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bound.parsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bound.named [propext, Classical.choice, Quot.sound] native []
#assert_axioms parse_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bound.transfer [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

