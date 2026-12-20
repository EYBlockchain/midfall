import Midfall.Compiler.Decider.Lex
import Midfall.Compiler.Decider.Outline

/-! Recover the verifier, including the two constructor checks and immutable addresses of the pinned profile. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Generator Midfall.Lowering
open Midfall.Yul YulSemantics.EVM
open Source (Body Table Header Verifier Toks)
namespace Shell
open Scope.Grammar (braces body declaration beforeID HeaderOK)
open Source (eat uint uints readBlock)
open Parity (project Token)

abbrev Pin := Option Evaluator.Pin

def publicNames : Scope.Names :=
  ["BUILD_ID","EXPECTED_VK_CODEHASH","AUTHORIZED_VK","vk","success",
   "EXPECTED_QUOTIENT_CODEHASH","AUTHORIZED_QUOTIENT","quotientEvaluator"]

def locals : Pin → Scope.Names
  | none => ["vk"]
  | some _ => ["quotientEvaluator","vk"]

def constants (p : Evaluator.Pin) : Table :=
  [("EXPECTED_QUOTIENT_LENGTH",p.1),("EXPECTED_QUOTIENT_CODEHASH_WORD",p.2.toNat)]

def pinDecl (p : Evaluator.Pin) : Toks :=
  ["address","public","immutable","AUTHORIZED_QUOTIENT",";"] ++
  (constants p).flatMap declaration ++
  ["bytes32","internal","constant","EXPECTED_QUOTIENT_CODEHASH","=",
   "bytes32","(","EXPECTED_QUOTIENT_CODEHASH_WORD",")",";"]

def start : Toks :=
  Source.start "Halo2Verifier" ++ Source.failures ++
  ["address","public","immutable","AUTHORIZED_VK",";"]

def hashDecl : Toks := ["bytes32","internal","constant","EXPECTED_VK_CODEHASH","=",
    "bytes32","(","EXPECTED_VK_CODEHASH_WORD",")",";"]

def header : Pin → Header → Toks
  | none, h => Scope.Grammar.header h
  | some p, h =>
    let params := h.params.drop 2
    start ++ declaration ("EXPECTED_VK_PAYLOAD_LENGTH",h.payload) ++
      declaration ("EXPECTED_VK_LENGTH",h.runtime) ++
      declaration ("EXPECTED_VK_CODEHASH_WORD",h.codehash) ++ hashDecl ++ pinDecl p ++
      (params.takeWhile beforeID).flatMap declaration ++
      ["bytes32","public","constant","BUILD_ID","=",toString h.buildId,";"] ++
      (params.dropWhile beforeID).flatMap declaration

def readHeader : Pin → Toks → Option (Header × Toks)
  | none, ts => Source.header ts
  | some p, ts => do
    let ts ← eat start ts
    let (n,ts) ← uint "EXPECTED_VK_PAYLOAD_LENGTH" ts
    let (k,ts) ← uint "EXPECTED_VK_LENGTH" ts
    let (hash,ts) ← uint "EXPECTED_VK_CODEHASH_WORD" ts
    let ts ← eat (hashDecl ++ pinDecl p) ts
    let (front,ts) ← uints ts
    let id :: ";" :: ts ← eat ["bytes32","public","constant","BUILD_ID","="] ts | none
    let (back,ts) ← uints ts
    let h : Header := ⟨n,k,hash,← id.toNat?,constants p ++ front ++ back⟩
    guard (decide ((publicNames ++ h.constants.map Prod.fst).Nodup))
    return (h,ts)

def deploy : Pin → Toks
  | none => Source.deploy
  | some _ =>
    ["constructor","(","address","authorizedVk",",","address","authorizedQuotient",")","{",
     "require_eip2537_precompiles","(",")",";","require","(",
     "authorizedVk",".","code",".","length","==","EXPECTED_VK_LENGTH","&&",
     "authorizedVk",".","codehash","==","EXPECTED_VK_CODEHASH",",","\"invalid vk\"",")",";",
     "require","(","authorizedQuotient",".","code",".","length","==","EXPECTED_QUOTIENT_LENGTH","&&",
     "authorizedQuotient",".","codehash","==","EXPECTED_QUOTIENT_CODEHASH",",",
     "\"invalid quotient\"",")",";",
     "AUTHORIZED_VK","=","authorizedVk",";","AUTHORIZED_QUOTIENT","=","authorizedQuotient",";","}"]

def addresses : Pin → Toks
  | none => Source.localVk
  | some _ => ["address","vk","=","AUTHORIZED_VK",";",
      "address","quotientEvaluator","=","AUTHORIZED_QUOTIENT",";"] ++ Source.asmIntro

def spell (p : Pin) (v : Verifier) : Toks :=
  header p v.head ++ Source.probeOpen ++ braces (body v.probe) ++ ["}"] ++
  deploy p ++ Source.entry ++ braces (body v.first) ++
  addresses p ++ braces (body v.second) ++ ["}","}"]

def read (p : Pin) (ts : Toks) : Option Verifier := do
  let (h,ts) ← readHeader p ts
  let (probe,ts) ← readBlock (← eat Source.probeOpen ts)
  let (g,ts) ← readBlock (← eat (["}"] ++ deploy p ++ Source.entry) ts)
  let (b,ts) ← readBlock (← eat (addresses p) ts)
  guard (ts == ["}","}"])
  return ⟨h,probe,g,b⟩

def verifier (p : Pin) (src : Bytes) : Option Verifier := do
  let ts ← scan src
  read p (project ts)

def wellScoped (p : Pin) (v : Verifier) : Bool :=
  Scope.clean v.head.constants v.probe && Scope.clean v.head.constants v.first &&
    Scope.checkedInline v.head.constants (locals p) v.second

def check (p : Pin) (src : Bytes) : Bool :=
  match scan src with
  | none => false
  | some ts =>
    let xs := project ts
    match read p xs with
    | none => false
    | some v =>
      decide (Stream ts ∧ HeaderOK v.head ts) && xs == spell p v && wellScoped p v

/-- The two Solidity locals are supplied by the wrapper, in declaration
order, with the most recently introduced name at the head of the stack. -/
structure Valid (p : Pin) (v : Verifier) : Prop where
  probe : Scope.Inlined v.head.constants [] v.probe
  first : Scope.Inlined v.head.constants [] v.first
  second : Scope.Inlined v.head.constants (locals p) v.second

structure Checked (p : Pin) (src : Bytes) (v : Verifier) : Prop extends Valid p v where
  parsed : verifier p src = some v
  spelling : ∃ ts, scan src = some ts ∧ Stream ts ∧ HeaderOK v.head ts ∧
    project ts = spell p v

variable {p : Pin} {v : Verifier} {src : Bytes}

theorem valid (ok : wellScoped p v = true) : Valid p v := by
  simp only [wellScoped,Bool.and_eq_true] at ok
  exact ⟨Scope.clean_sound ok.1.1,Scope.clean_sound ok.1.2,Scope.checkedInline_sound ok.2⟩

theorem checked (ok : check p src = true) : ∃ v, Checked p src v := by
  unfold check at ok
  split at ok
  · contradiction
  · rename_i ts hs
    dsimp only at ok
    split at ok
    · contradiction
    · rename_i v hv
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
      exact ⟨v,valid ok.2,by rw [verifier,hs]; exact hv,ts,hs,ok.1.1.1,ok.1.1.2,ok.1.2⟩

theorem Checked.tokens (h : Checked p src v) : ∃ s : String, ∃ ts, s.toUTF8 = src ∧
    readTokens s.toList false [] [] = some ts ∧ project ts = spell p v := by
  obtain ⟨ts,hs,_,_,he⟩ := h.spelling
  obtain ⟨s,hu,hb⟩ := original hs
  exact ⟨s,ts,hu,hb,he⟩

theorem unpinned (v : Verifier) : spell none v = Scope.Grammar.verifier v := rfl

end Shell

#assert_axioms Shell.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.Checked.tokens [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.unpinned [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
