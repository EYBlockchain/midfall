import Midfall.Compiler.Transcript.Expression

/-! Resolve the four actual helper declarations before executing a parser.
The check binds each parameter, return variable and inlined body. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV3.VkWindow (wordFrom_cdWord)
open Direct (num word number_eval)
open Vm.Execution (Opcode Expr Stmt Block Code)

open YulSemantics (lookupFun hoist)
open Midfall.LoweringV3 (preBlock_of_facts pfxHead pfxTail)
variable {c : ExternalCalls} {gas : ExternalGas} {cd : Bytes} {s t u : EvmState}
  {V : VEnv (Dialect c gas)} {funs : FunEnv (Dialect c gas)}
  {σ τ : Vars} {mem : Ram} {x : String} {a : Atom}

def hi : Nat := pBase / 2^256
def lo : Nat := (pBase - 1) % 2^256
def encodingErr : Nat := 0xf27905ec
def scalarErr : Nat := 0x77530042
def pointBody := commonG1Inline encodingErr hi lo

def helpers (tm : Nat) : Block :=
  [ .funDef "transcript_init" [] ["buf_len"] (transcriptInitBody tm)
  , .funDef "common_word" ["buf_len","word"] ["ret"] commonWordBody
  , .funDef "common_uncompressed_g1" ["buf_len","cptr"] ["ret"] pointBody
  , .funDef "squeeze_to" ["buf_len","mptr"] ["ret"] (squeezeToBody tm r) ]

def helperCheck (tm : Nat) (fs : Block) : Bool :=
  YulSemantics.SyntaxEq.stmtsBeq ((fs.drop 2).take 4) (helpers tm)

structure Routines (tm : Nat) (f : FunEnv (Dialect c gas)) : Prop where
  fail : HasFail f
  init : ∃ inner, lookupFun f "transcript_init" =
    some (⟨[],["buf_len"],transcriptInitBody tm⟩, inner)
  common : ∃ inner, lookupFun f "common_word" =
    some (⟨["buf_len","word"],["ret"],commonWordBody⟩, inner)
  point : ∃ inner, lookupFun f "common_uncompressed_g1" =
    some (⟨["buf_len","cptr"],["ret"],pointBody⟩, inner)
  squeeze : ∃ inner, lookupFun f "squeeze_to" =
    some (⟨["buf_len","mptr"],["ret"],squeezeToBody tm r⟩, inner)

theorem Routines.extend {tm : Nat} {body : Block} (h : Routines tm funs)
    (hb : hoist (Dialect c gas) body = []) :
    Routines tm (hoist (Dialect c gas) body :: funs) := by
  rw [hb]
  exact ⟨h.fail,h.init,h.common,h.point,h.squeeze⟩

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
  {b : Bundle} {cd : Bytes} {ms : List (Msg FrR G₁)} {iw : Array Word256} {inst : Array FrR}
set_option maxRecDepth 16384 in
theorem routines (hp : PfxFacts R) (addr : U256) (rest : Block) {tm : Nat}
    (h : helperCheck tm R.helpers = true) :
    Routines tm (Solidity.top c gas (R.preBlock addr ++ rest)) := by
  have fail := has_fail (c := c) (g := gas) hp addr rest
  have hh : (R.helpers.drop 2).take 4 = helpers tm := YulSemantics.SyntaxEq.stmtsBeq_eq _ _ h
  have he : ∃ a b : Block, R.helpers = .funDef "fail" ["sel"] [] a ::
      .funDef "scalar_inv" ["x"] ["inv"] b :: R.helpers.drop 2 := ⟨_,_,rfl⟩
  obtain ⟨a,b,he⟩ := he
  have hs := (List.take_append_drop 4 (R.helpers.drop 2)).symm
  rw [hh] at hs
  refine ⟨fail, ?_, ?_, ?_, ?_⟩ <;>
    rw [preBlock_of_facts hp,he,hs] <;>
    exact ⟨_,rfl⟩

#assert_axioms Routines.extend [propext, Classical.choice, Quot.sound] native []
#assert_axioms routines [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
