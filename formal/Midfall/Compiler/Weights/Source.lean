import Midfall.Compiler.SharedSlices

/-! The checked compiler preserves the native zero convention for domain
points. The original denominator loop stores x^n−1 at its last address.
When this is zero, skip the inversion and keep the second pass intact.
Its common multiplier is zero, as in EvaluationDomain.lIRange. The
compiler still parses and checks the entire emitted Solidity source. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Source (Body Table Verifier bindVk)
open Solidity (Artifact target viewOf DisjointNames initial routines)
open Midfall.Lowering.GenAst (emitHelpers emitAccumulatorHelpers emitVkLoading
  emitTranscriptParser emitLagrange)

/-- Exact patch to the Lagrange fragment of the checked compiler. The
    parser compares the patched file with the AST below on every build. -/
def repair (src : String) : String :=
  let call := "success, lagrange_precompile_failed := batch_invert(success, " ++
    "LAGRANGE_DENOMS_MPTR, add(mptr_end, 0x20), BATCH_INV_SCRATCH_MPTR, r)"
  let src := src.replace call ("if x_n_minus_1 { " ++ call ++ " }")
  let src := src.replace
    ("// MF-4: hoisted so the section boundary below can tell a failed\n" ++
     "            // modexp (chain fault) from a rejected denominator (x landed on a\n" ++
     "            // domain point) instead of reporting both as PrecompileFailed.")
    "// Keep the helper status for the section boundary."
  src.replace
    ("// A zero or non-canonical denominator is a rejected input,\n" ++
     "                // not a broken chain: the only way to reach it is a squeezed\n" ++
     "                // x that coincides with a domain point (probability ~n/r).")
    "// Domain points skip inversion and use the native zero weights."

def patch (raw : Body) : Body :=
  match raw with
  | pro :: .block inner :: tail =>
    pro :: .block (inner.take 10 ++ [.cond (.var "x_n_minus_1") ((inner.drop 10).take 1)] ++
      inner.drop 11) :: tail
  | _ => raw

/-- At least one nonnegative node is needed for L₀, including when the
    public dot product has no terms. The existing allocator already uses
    this bound. Only the denominator sweeps use the padded count. -/
def nodeCount (n m : Nat) := max n 1 + m

def endLine (count : Nat) := "let mptr_end := add(mptr, " ++ hexFilter (count*32) ++ ")"

def repairFor (n m : Nat) (src : String) : String :=
  if n = 0 then
    (repair (unbumped n src)).replace (endLine (n+m)) (endLine (nodeCount n m))
  else repair src

theorem repairFor_pos {n : Nat} (h : 0 < n) (m : Nat) (src : String) :
    repairFor n m src = repair src := by rw [repairFor,ite_eq_right h.ne']

/-- The seventh inner statement defines the shared end of both sweeps.
    The public input loop retains the original instance count. -/
def window (count : Nat) (raw : Body) : Body :=
  match raw with
  | pro :: .block inner :: tail =>
    let bound := GenAst.ylet "mptr_end"
      (GenAst.yop Op.add [GenAst.yvar "mptr",GenAst.ylit (count*32)])
    pro :: .block (inner.take 6 ++ [bound] ++ inner.drop 7) :: tail
  | _ => raw

def emit (pv : PlanView) :=
  patch (window (nodeCount pv.numInstances pv.numNegLagranges) (emitLagrange pv))

theorem emit_pos (pv : PlanView) (h : 0 < pv.numInstances) :
    emit pv = patch (emitLagrange pv) := by
  rw [emit,nodeCount,max_eq_left h]
  kernel_rfl

def closed (cs : Table) (pv : PlanView) := Inline.inlineContractConstants cs (emit pv)

def before (pv : PlanView) : Body :=
  mainGuardBlock ++ emitHelpers pv ++ emitAccumulatorHelpers ++ mainLocals ++
    emitVkLoading pv ++ emitTranscriptParser pv ++ emit pv

theorem binders (pv : PlanView) : topBinders (emit pv) = topBinders (emitLagrange pv) := by
  kernel_rfl

theorem hoist_closed (c : ExternalCalls) (g : ExternalGas) (cs : Table) (pv : PlanView) :
    YulSemantics.hoist (Midfall.Yul.Bridge.Dialect c g) (closed cs pv) =
    YulSemantics.hoist (Midfall.Yul.Bridge.Dialect c g)
      (Inline.inlineContractConstants cs (emitLagrange pv)) := by
  kernel_rfl

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {a : Artifact} {v : Verifier}

def pre (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) (addr : U256) :=
  abiGuardBlock a.output.out.model ++ bindVk addr ++ before (viewOf gi a)

theorem regroup (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) (addr : U256) :
    pre gi a addr = initial a.output addr ++ routines (viewOf gi a) ++ mainLocals ++
      emitVkLoading (viewOf gi a) ++ emitTranscriptParser (viewOf gi a) ++ emit (viewOf gi a) := by
  simp only [pre, before, initial, routines, List.append_assoc]

theorem pre_safe (h : Source.Linked a.output (target gi a) v) (addr : U256) :
    DisjointNames (constTableOf a.output.out.model) (pre gi a addr) := by
  have hs := Solidity.pre_safe h addr
  rw [Solidity.regroup, Solidity.disjoint_append] at hs
  rw [regroup, Solidity.disjoint_append]
  exact ⟨hs.1, by unfold DisjointNames; rw [binders]; exact hs.2⟩

theorem pre_parts (h : Source.Linked a.output (target gi a) v) (addr : U256) :
    let R := renderOf gi a.output
    Solidity.closed a (pre gi a addr) = R.preBlock addr ++ R.slice .vkLoading ++
      R.slice .transcriptParser ++ closed R.consts R.pv := by
  have hs := pre_safe h addr
  rw [regroup] at hs
  have h₁ := (Solidity.disjoint_append.mp hs).1
  have h₂ := (Solidity.disjoint_append.mp h₁).1
  have h₃ := (Solidity.disjoint_append.mp h₂).1
  have h₄ := (Solidity.disjoint_append.mp h₃).1
  have h₅ := (Solidity.disjoint_append.mp h₄).1
  have ini : initial a.output addr = abiGuardBlock a.output.out.model ++
      wrapperLocals a.output.out.model addr 0 ++ mainGuardBlock := by
    rw [initial, h.wrapper]
  dsimp only
  unfold Solidity.closed
  rw [regroup, Solidity.cut h₁, Solidity.cut h₂, Solidity.cut h₃, Solidity.cut h₄,
    Solidity.cut h₅, ini]
  rfl

#assert_axioms repairFor_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms emit_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms binders [propext, Classical.choice, Quot.sound] native []
#assert_axioms hoist_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms pre_safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms pre_parts [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights
