import Midfall.Compiler.Shell

/-!
Names and signatures for the emitted Solidity 0.8.30 / inline Yul subset.
No dots, escapes, user-defined operators, type names or object syntax
are needed. The sole Solidity local visible to the prover block is
`vk`, which cannot be written, shadowed, or captured from a helper.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

abbrev E := Expr Op
abbrev S := Stmt Op
abbrev Names := List String
abbrev Signature := Nat × Nat
abbrev Prototypes := List (String × Signature)

/-- Reserved wrapper declarations, source parameters, and tokens of
the closed grammar. The numeric and identifier alphabets are disjoint. -/
def forbidden : Names :=
  ["Halo2Verifier","Halo2VerifyingKey","AUTHORIZED_VK","EXPECTED_VK_CODEHASH","BUILD_ID",
   "AUTHORIZED_QUOTIENT","EXPECTED_QUOTIENT_CODEHASH","authorizedQuotient","quotientEvaluator",
   "verifyProof","require_eip2537_precompiles","authorizedVk","proof","instances","vk",
   "BadCalldataShape","VkMismatch","NonCanonicalScalar","BadPointEncoding",
   "PrecompileFailed","ProofRejected","QuotientProgramInvalid","MemoryLayoutViolated",
   "object","code","data","hex","unicode","verbatim","linkersymbol",
   "pragma","solidity","contract","error","public","immutable","uint256","internal",
   "constant","bytes32","private","view","assembly","constructor","bytes","calldata",
   "external","returns","bool","if","switch","case","default","break","continue",
   "for","leave","function","let","true","false","else","memory","storage",
   "require","address","self","super","this","block","msg","tx","now","_",
   "abi","assert","type","sha3","suicide","ecrecover","gasleft","ripemd160","sha256",
   "pc","difficulty","jump","jumpi","jumpdest"] ++
  (List.range 33).map (fun i => "push" ++ toString i) ++
  (List.range 16).map (fun i => "dup" ++ toString (i+1)) ++
  (List.range 16).map (fun i => "swap" ++ toString (i+1))

def SafeName (x : String) : Prop :=
  YulParse.isIdentTok x = true ∧
  (∀ a ∈ x.toList, a.toNat < 128 ∧ (a.isAlphanum = true ∨ a = '_')) ∧
  x ∉ forbidden ∧ YulSemantics.EVM.parse x = none

instance (x : String) : Decidable (SafeName x) := by
  unfold SafeName
  infer_instance

/-- Constant identifiers in this profile are upper case. This also
excludes Solidity keywords, type names and future reserved keywords. -/
def Constant (p : String × Nat) : Prop :=
  SafeName p.1 ∧ p.1.front.isUpper = true ∧
  (∀ c ∈ p.1.toList, c.isLower = false) ∧ p.2 < 2^256

instance (p : String × Nat) : Decidable (Constant p) := by
  unfold Constant
  infer_instance

def Constants (cs : Table) : Prop :=
  (cs.map Prod.fst).Nodup ∧ ∀ p ∈ cs, Constant p

instance (cs : Table) : Decidable (Constants cs) := by
  unfold Constants
  infer_instance

theorem no_builtin {x : String} (h : SafeName x) (args : List E) :
    mkCall x args = .call x args := by
  rw [mkCall,h.2.2.2]

set_option maxHeartbeats 1200000 in
theorem builtin_parse (op : Op) : YulSemantics.EVM.parse (opName op) = some op := by
  cases op <;> rfl

theorem builtin_call (op : Op) (args : List E) :
    mkCall (opName op) args = .builtin op args := by
  rw [mkCall,builtin_parse]

theorem distinct_builtin {x : String} (h : SafeName x) (op : Op) : x ≠ opName op := by
  intro he
  have hx := h.2.2.2
  rw [he,builtin_parse] at hx
  cases hx

/-- Inputs and stack results for the emitted operations. An unsupported
instruction is rejected even when the surrounding code is unreachable. -/
def builtin : Op → Option Signature
  | .calldatasize | .returndatasize | .gas => some (0,1)
  | .iszero | .mload | .calldataload | .extcodesize | .extcodehash | .not => some (1,1)
  | .pop => some (1,0)
  | .add | .sub | .mul | .div | .mod | .lt | .gt | .eq | .and | .or | .xor | .byte
  | .shl | .shr | .keccak256 => some (2,1)
  | .mstore | .mstore8 | .revert | .ret => some (2,0)
  | .addmod | .mulmod => some (3,1)
  | .mcopy | .calldatacopy => some (3,0)
  | .extcodecopy => some (4,0)
  | .staticcall => some (6,1)
  | _ => none

def LiteralOK : Literal → Prop
  | .number n => n < 2^256
  | .bool _ => True
  | .string _ => False

instance (l : Literal) : Decidable (LiteralOK l) := by
  cases l <;> unfold LiteralOK <;> infer_instance

theorem literal_ok {l : Literal} (h : LiteralOK l) : litWF l := by
  cases l with
  | number _ | bool _ => exact h
  | string _ => exact False.elim h

def prototypes (b : Body) : Prototypes :=
  b.filterMap fun s => match s with
    | .funDef f ps rs _ => some (f,(ps.length,rs.length))
    | _ => none

structure Ctx where
  constants : Table
  functions : Prototypes
  vars : Names
  hidden : Names
  /-- Whether `leave` has an enclosing function and a supported control path. -/
  inFun : Bool
  inLoop : Bool
  inInit : Bool
  deriving Repr

namespace Ctx

def root (cs : Table) (vars : Names) : Ctx := ⟨cs,[],vars,[],false,false,false⟩

def used (γ : Ctx) :=
  γ.vars ++ γ.hidden ++ γ.functions.map Prod.fst ++ γ.constants.map Prod.fst

def Fresh (γ : Ctx) (xs : Names) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, SafeName x ∧ x ∉ γ.used

instance (γ : Ctx) (xs : Names) : Decidable (γ.Fresh xs) := by
  unfold Fresh
  infer_instance

def Targets (γ : Ctx) (xs : Names) : Prop :=
  xs ≠ [] ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∈ γ.vars ∧ x ≠ "vk" ∧ x ≠ "quotientEvaluator"

instance (γ : Ctx) (xs : Names) : Decidable (γ.Targets xs) := by
  unfold Targets
  infer_instance

def enter (γ : Ctx) (b : Body) : Ctx :=
  {γ with functions := prototypes b ++ γ.functions}

def after (γ : Ctx) : S → Ctx
  | .letDecl xs _ => {γ with vars := xs ++ γ.vars}
  | _ => γ

def afterAll (γ : Ctx) (b : Body) : Ctx := b.foldl after γ

def fn (γ : Ctx) (ps rs : Names) : Ctx :=
  { γ with vars := ps ++ rs, hidden := γ.vars ++ γ.hidden, inFun := true, inLoop := false, inInit := false }

/-- The vendored iteration rules propagate `leave` only from the body.
Init and post allow no direct exits to the enclosing function.
An init forbids function declarations even in its nested blocks. -/
def loop (γ : Ctx) (inside : Bool) (initializing : Bool := false) : Ctx :=
  {γ with inFun := γ.inFun && inside, inLoop := inside, inInit := initializing}

end Ctx

#assert_axioms no_builtin [propext, Classical.choice, Quot.sound] native []
#assert_axioms builtin_parse [] native []
#assert_axioms builtin_call [] native []
#assert_axioms distinct_builtin [propext, Classical.choice, Quot.sound] native []
#assert_axioms literal_ok [] native []

end Midfall.CheckedGenerator.Scope

