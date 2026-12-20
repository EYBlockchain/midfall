import Midfall.Compiler.Scope.Proof
import Midfall.Compiler.Parity.Lexer

/-!
Independent full-token reconstruction for the emitted fragment. It
retains every binder, call, empty delimiter, case, local and operator.
`Parity.Scanned` checks the UTF-8 input and original token spellings
before projection to the split `:=`, `->` and decimal parser tokens.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

namespace Grammar

abbrev Tokens := List String

def literal : Literal → String
  | .number n => toString n
  | .bool true => "true"
  | .bool false => "false"
  | .string s => s

mutual
def expression : E → Tokens
  | .lit l => [literal l]
  | .var x => [x]
  | .call f es => [f,"("] ++ arguments es ++ [")"]
  | .builtin op es => [opName op,"("] ++ arguments es ++ [")"]

def arguments : List E → Tokens
  | [] => []
  | e::es => expression e ++ if es.isEmpty then [] else "," :: arguments es
end

def braces (tokens : Tokens) := "{" :: tokens ++ ["}"]
def names (xs : Names) := xs.intersperse ","
def assign (xs : Names) (e : E) := names xs ++ [":","="] ++ expression e

mutual
def statement : S → Tokens
  | .block b => braces (body b)
  | .funDef f ps rs b =>
      ["function",f,"("] ++ names ps ++ [")"] ++
      (if rs.isEmpty then [] else ["-",">"] ++ names rs) ++ braces (body b)
  | .letDecl xs none => "let" :: names xs
  | .letDecl xs (some e) => "let" :: assign xs e
  | .assign xs e => assign xs e
  | .cond e b => "if" :: expression e ++ braces (body b)
  | .switch e cs d => "switch" :: expression e ++ cases cs ++ otherwise d
  | .forLoop i e p b =>
      "for" :: braces (body i) ++ expression e ++ braces (body p) ++ braces (body b)
  | .exprStmt e => expression e
  | .break => ["break"]
  | .continue => ["continue"]
  | .leave => ["leave"]

def body : Body → Tokens
  | [] => []
  | s::ss => statement s ++ body ss

def cases : Cases → Tokens
  | [] => []
  | (l,b)::cs => ["case",literal l] ++ braces (body b) ++ cases cs

def otherwise : Option Body → Tokens
  | none => []
  | some b => "default" :: braces (body b)
end

def declaration (d : String × Nat) : Tokens :=
  ["uint256","internal","constant",d.1,"=",toString d.2,";"]

def beforeID (d : String × Nat) : Bool := d.1 != "ERR_BAD_CALLDATA_SHAPE"

def header (h : Header) : Tokens :=
  Source.start "Halo2Verifier" ++ Source.failures ++
  ["address","public","immutable","AUTHORIZED_VK",";"] ++
  declaration ("EXPECTED_VK_PAYLOAD_LENGTH",h.payload) ++
  declaration ("EXPECTED_VK_LENGTH",h.runtime) ++
  declaration ("EXPECTED_VK_CODEHASH_WORD",h.codehash) ++
  ["bytes32","internal","constant","EXPECTED_VK_CODEHASH","=",
   "bytes32","(","EXPECTED_VK_CODEHASH_WORD",")",";"] ++
  (h.params.takeWhile beforeID).flatMap declaration ++
  ["bytes32","public","constant","BUILD_ID","=",toString h.buildId,";"] ++
  (h.params.dropWhile beforeID).flatMap declaration

def verifier (v : Verifier) : Tokens :=
  header v.head ++ Source.probeOpen ++ braces (body v.probe) ++ ["}"] ++
  Source.deploy ++ Source.entry ++ braces (body v.first) ++
  Source.localVk ++ braces (body v.second) ++ ["}","}"]

def key (b : Body) : Tokens :=
  Source.start "Halo2VerifyingKey" ++ ["constructor","(",")","{","assembly"] ++
    braces (body b) ++ ["}","}"]

theorem params (h : Header) :
    h.params.takeWhile beforeID ++ h.params.dropWhile beforeID = h.params :=
  List.takeWhile_append_dropWhile ..

theorem builtin_name (op : Op) (args : List E) :
    YulSemantics.EVM.mkCall (opName op) args = .builtin op args ∧
    expression (.builtin op args) = [opName op,"("] ++ arguments args ++ [")"] :=
  ⟨builtin_call _ _,by rw [expression]⟩

theorem helper_name {f : String} (safe : SafeName f) (args : List E) :
    YulSemantics.EVM.mkCall f args = .call f args ∧
    expression (.call f args) = [f,"("] ++ arguments args ++ [")"] :=
  ⟨no_builtin safe _,by rw [expression]⟩

end Grammar

end Midfall.CheckedGenerator.Scope

