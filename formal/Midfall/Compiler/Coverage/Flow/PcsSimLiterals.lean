import Midfall.Compiler.Coverage.Flow.PcsSimReach
import Midfall.Compiler.Coverage.Flow.Table

/-! All PCS constant substitutions are exact projections of the output plan. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


open Typing (mapRaw mapExpr mapStmt Supply atom)
open PcsCode (numbered)
variable {cs : Source.Table} {D : Nat}

open PlanNew (pn)
open Opening (header wordAt)
variable {l : Vm.Plan}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

open Midfall.LoweringV2 (Model constTableOf)

structure Literals (cs : Source.Table) (l : Vm.Plan) : Prop where
  supply : Supply Typing.common cs
  x : cs.lookup "X_MPTR" = some (pn l.memory.xMptr)
  x1 : cs.lookup "X1_MPTR" = some (pn l.memory.x1Mptr)
  x2 : cs.lookup "X2_MPTR" = some (pn l.memory.x2Mptr)
  x3 : cs.lookup "X3_MPTR" = some (pn l.memory.x3Mptr)
  x4 : cs.lookup "X4_MPTR" = some (pn l.memory.x4Mptr)
  fCom : cs.lookup "F_COM_MPTR" = some (pn l.memory.fComMptr)
  pi : cs.lookup "PI_MPTR" = some (pn l.memory.piMptr)
  quotientEval : cs.lookup "QUOTIENT_EVAL_MPTR" = some (pn l.memory.quotientEvalMptr)
  quotient : cs.lookup "QUOTIENT_MPTR" = some (pn l.memory.quotientMptr)
  fEval : cs.lookup "F_EVAL_MPTR" = some (pn l.memory.fEvalMptr)
  v : cs.lookup "V_MPTR" = some (pn l.memory.vMptr)
  finalCom : cs.lookup "FINAL_COM_MPTR" = some (pn l.memory.finalComMptr)
  lhs : cs.lookup "PAIRING_LHS_MPTR" = some (pn l.memory.pairingLhsMptr)
  rhs : cs.lookup "PAIRING_RHS_MPTR" = some (pn l.memory.pairingRhsMptr)
  rot : cs.lookup "ROT_POINTS_MPTR" = some (pn l.memory.rotPointsMptr)
  powers : cs.lookup "X1_POWERS_MPTR" = some (pn l.memory.x1PowersMptr)
  evalSet : cs.lookup "Q_EVAL_SET_MPTR" = some (pn l.memory.qEvalSetMptr)
  qPtr : cs.lookup "Q_EVAL_CPTR_MPTR" = some (pn l.memory.qEvalCptrMptr)
  selector : cs.lookup "SELECTOR_ACC_MPTR" = some (l.memory.selectorAccMptr)
  limbs : cs.lookup "QUOTIENT_LIMB_COMMS_MPTR_BASE" = some (pn l.memory.quotientLimbCommsMptrBase)
  omega : cs.lookup "OMEGA_MPTR" = some (header l .omega)
  omegaInv : cs.lookup "OMEGA_INV_MPTR" = some (header l .omegaInv)
  g1Base : cs.lookup "G1_BASE_MPTR" = some (header l .g1Base)

set_option maxHeartbeats 2100000 in
theorem literals {pv : PlanView} {model : Model} {extra : Source.Table}
    (hm : pv.memory = l.memory) (hv : l.memory.vkMptr = Layout.atOffset j)
    (hk : model.vkHeader = vkHeaderTemplateSlotsDefault)
    (hc : Solidity.Parameters pv model extra) (hs : Supply Typing.common (constTableOf model)) :
    Literals (constTableOf model) l := by
  constructor
  · exact hs
  · exact (show (constTableOf model).lookup "X_MPTR" = some (pn pv.memory.xMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "X1_MPTR" = some (pn pv.memory.x1Mptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "X2_MPTR" = some (pn pv.memory.x2Mptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "X3_MPTR" = some (pn pv.memory.x3Mptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "X4_MPTR" = some (pn pv.memory.x4Mptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "F_COM_MPTR" = some (pn pv.memory.fComMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "PI_MPTR" = some (pn pv.memory.piMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "QUOTIENT_EVAL_MPTR" = some (pn pv.memory.quotientEvalMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "QUOTIENT_MPTR" = some (pn pv.memory.quotientMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "F_EVAL_MPTR" = some (pn pv.memory.fEvalMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "V_MPTR" = some (pn pv.memory.vMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "FINAL_COM_MPTR" = some (pn pv.memory.finalComMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "PAIRING_LHS_MPTR" = some (pn pv.memory.pairingLhsMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "PAIRING_RHS_MPTR" = some (pn pv.memory.pairingRhsMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "ROT_POINTS_MPTR" = some (pn pv.memory.rotPointsMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "X1_POWERS_MPTR" = some (pn pv.memory.x1PowersMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "Q_EVAL_SET_MPTR" = some (pn pv.memory.qEvalSetMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "Q_EVAL_CPTR_MPTR" = some (pn pv.memory.qEvalCptrMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "SELECTOR_ACC_MPTR" = some (pv.memory.selectorAccMptr)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · exact (show (constTableOf model).lookup "QUOTIENT_LIMB_COMMS_MPTR_BASE" = some (pn pv.memory.quotientLimbCommsMptrBase)
      from get_shared hc (by decide +kernel) (by kernel_rfl)).trans (by rw [hm])
  · have he : (constTableOf model).lookup "OMEGA_MPTR" =
        some (pn (pv.memory.vkMptr.add model.vkHeader.omega)) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [he,hm,hk,Opening.header,hv,offset_add,pn_offset,pn_offset]
    rfl
  · have he : (constTableOf model).lookup "OMEGA_INV_MPTR" =
        some (pn (pv.memory.vkMptr.add model.vkHeader.omegaInv)) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [he,hm,hk,Opening.header,hv,offset_add,pn_offset,pn_offset]
    rfl
  · have he : (constTableOf model).lookup "G1_BASE_MPTR" =
        some (pn (pv.memory.vkMptr.add model.vkHeader.g1Base)) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [he,hm,hk,Opening.header,hv,offset_add,pn_offset,pn_offset]
    rfl

#assert_axioms literals [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
