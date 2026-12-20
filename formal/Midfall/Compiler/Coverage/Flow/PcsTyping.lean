import Midfall.Compiler.Coverage.Flow.PcsTypePairing
import Midfall.Compiler.Coverage.Flow.PcsReady
import Midfall.Compiler.Coverage.SyntaxPcsRegion

/-! Scope coverage of all opening computations emitted by an advertised compiler plan. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace PcsProof

open PlanNew (pn)
open Vm.Execution (selectorSlot resultSlot)
open Direct.Structured (Bindings load)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {δ : Fr r} {o : CertOut}
  {z : Site} {e : Weights.Openings (Fr r)} {i p : Nat}


attribute [local instance] Pcs.ecTest Pcs.ecLaw Allocation.columns_lawful
open Pcs (ref go consume)
open Midfall.LoweringV3 (adviceQueryFn fixedQueryFn instanceQueryFn)
variable {src : PcsQuerySource} {d : Data} {q : Column × Rotation} {j : Nat}


open Pcs (firsts pos keys rows row rot onKey)
open Midfall.LoweringV3 (findIdx?_congr listAt_eq_getElem listReplaceAt_eq_take_append_drop)
open constructIntermediateSets (pass1 pass2 pass3)
open Opening (slotEq)
variable {qs pre : List Generator.Query} {u : Generator.Query} {c c' : EcPoint}
    {rs : List Pcs.Row} {b : Pcs.Row}
noncomputable section



open PcsText (Readable)
open Allocation (ZResult LookupResult)
variable {bs bs' : List (List CommitmentEntry)} {es : List CommitmentEntry}
  {srcSets out : Generator.IntermediateSets} {e₀ : CommitmentEntry}
  {f : Nat → Allocation.Cell} {w : Allocation.Cell} {R : Allocation.Cell → Prop}

theorem Frame.positive (h : Frame v n a cs k cfg l) : 0 < linearizationTermCount l.meta_ := by
  have hx : l.meta_.numQuotients = v.csDegree - 1 := by rw [h.origin.metadata]; rfl
  have hd := h.initial.dimensions.degree.1
  unfold linearizationTermCount
  omega

theorem Specs.pcsTyped (h : Specs v n a cs k cfg l) (hp : Pcs.Planned l.meta_ l.data out bs)
    (tr : Bool) :
    ∀ b ∈ PcsCode.blocks l.meta_ l.data l.memory out bs tr,
      Syntax.Typing.region 62 Syntax.Typing.common Syntax.Typing.main b = true :=
  PcsTyping.checked (h.ready hp) h.positive tr

theorem Specs.pcsScope (h : Specs v n a cs k cfg l) (hp : Pcs.Planned l.meta_ l.data out bs)
    (tr : Bool) :
    Syntax.Typing.seq 63 Syntax.Typing.common Syntax.Typing.main
      [.block ((PcsCode.blocks l.meta_ l.data l.memory out bs tr).map YulSemantics.Stmt.block)] = true :=
  Syntax.Typing.pcs (h.pcsTyped hp tr)

#assert_axioms Specs.pcsScope [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
