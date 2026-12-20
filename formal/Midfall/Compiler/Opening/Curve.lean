import Midfall.Compiler.Opening.Calls
import Midfall.Instances.G1PointCount

/-!
Turn EIP-2537's public singleton multiplication and addition agreements
into a fold theorem for arbitrary, nonempty G1MSM records. All intermediate
coordinates are canonical. This also covers the identity and scalar zero.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (Value Locals bindings modulus restore get update)
open Midfall.CheckedGenerator.Vm.Execution (Opcode Expr Stmt Block Code arguments)
open Midfall.LoweringV2 (callsOf)
open Midfall.Yul.Bridge (hits honestOf ofOutcome toYulReq)


open Midfall.Yul (g1AddFrame g1AddOutput g1AddValidInput g1PointBytes g1PointMsmValid
  g1PointAddValid g1Of? g1MsmFrame g1MsmOutput g1MsmValidInput g1MsmPairs?
  fpOps affineSmul affineAdd blsP)
open Midfall.Instances (g1Of?_some_determines g1Of?_some_canonical
  g1Of?_g1PointBytes g1AddOutput_g1PointBytes g1MsmOutput_singleton
  affineAdd_canonic smulFrame_val smulFrame_canonic FpFrame CanonicalFrame)

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]


structure Curve (codec : G1Codec G) : Prop where
  width : ∀ Q, (codec.toEip Q).size = 128
  one : codec.toEip 1 = natToBytesBE 0 128
  valid : ∀ Q, ∃ pt, g1Of? (codec.toEip Q) = some pt ∧ g1PointMsmValid pt = true
  add : ∀ P Q, g1AddOutput (g1AddFrame (codec.toEip P) (codec.toEip Q)) =
    some (codec.toEip (P * Q))
  mul : ∀ Q (s : Fr r),
    g1MsmOutput (g1MsmFrame [(codec.toEip Q,frToInputBE s)]) = some (codec.toEip (gsmul s Q))

variable {codec : G1Codec G}

theorem Curve.of_holds {G₂ Gₜ : Type} [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
    [Module (ZMod r) (Additive G₂)] [Module (ZMod r) (Additive Gₜ)]
    [P : AdmissiblePairing G G₂ Gₜ] {c₂ : G2Enc G₂} {product : PairingProduct}
    (hc : G1CodecLaws codec) (h : Eip2537.Holds (P := P) codec c₂ product) :
    Curve codec :=
  ⟨hc.eipWidth,hc.toEip_one,h.g1Valid,h.g1Add,h.g1Msm1⟩

def coords (codec : G1Codec G) (Q : G) : Nat × Nat :=
  (g1Of? (codec.toEip Q)).getD (0,0)

theorem Curve.decode (c : Curve codec) (Q : G) :
    g1Of? (codec.toEip Q) = some (coords codec Q) := by
  obtain ⟨q,hq,_⟩ := c.valid Q
  rw [coords,hq,Option.getD_some]

theorem Curve.valid_coords (c : Curve codec) (Q : G) :
    g1PointMsmValid (coords codec Q) = true := by
  obtain ⟨q,hq,hv⟩ := c.valid Q
  rw [coords,hq,Option.getD_some]
  exact hv

theorem Curve.on_curve (c : Curve codec) (Q : G) :
    g1PointAddValid (coords codec Q) = true :=
  (Bool.and_eq_true_iff.mp (c.valid_coords Q)).1

theorem Curve.bounded (c : Curve codec) (Q : G) :
    (coords codec Q).1 < blsP ∧ (coords codec Q).2 < blsP :=
  g1Of?_some_canonical (c.decode Q)

theorem Curve.encode (c : Curve codec) (Q : G) :
    codec.toEip Q = g1PointBytes (coords codec Q) :=
  g1Of?_some_determines (c.width Q) (c.decode Q)

theorem Curve.unique (c : Curve codec) {Q : G} {q : Nat × Nat}
    (h : codec.toEip Q = g1PointBytes q) (hb : q.1 < blsP ∧ q.2 < blsP) :
    coords codec Q = q := by
  have he := c.decode Q
  rw [h,g1Of?_g1PointBytes _ hb.1 hb.2] at he
  exact (Option.some.inj he).symm

theorem Curve.origin (c : Curve codec) : coords codec 1 = (0,0) := by
  apply c.unique _ (by decide)
  rw [c.one,natToBytesBE_zero_128,g1PointBytes_eq_natToBytesBE_frame]

theorem Curve.add_coords (c : Curve codec) (P Q : G) :
    affineAdd fpOps (coords codec P) (coords codec Q) = coords codec (P*Q) := by
  have hp := c.bounded P
  have hq := c.bounded Q
  have h := c.add P Q
  rw [c.encode P,c.encode Q,g1AddOutput_g1PointBytes _ _ hp.1 hp.2 hq.1 hq.2
    (c.on_curve P) (c.on_curve Q)] at h
  exact (c.unique (Option.some.inj h.symm) (affineAdd_canonic _ _ hp hq)).symm

theorem Curve.smul_coords (c : Curve codec) (Q : G) (a : Fr r) :
    affineSmul fpOps a.val (coords codec Q) = coords codec (gsmul a Q) := by
  have hq := c.bounded Q
  have h := c.mul Q a
  rw [c.encode Q] at h
  have hs := g1MsmOutput_singleton _ a hq.1 hq.2 (c.valid_coords Q)
  have he := Option.some.inj (h.symm.trans hs)
  let u : FpFrame := ⟨coords codec Q,c.on_curve Q⟩
  have hb := smulFrame_canonic a.val u hq
  rw [CanonicalFrame,smulFrame_val] at hb
  exact (c.unique he hb).symm


abbrev Record (G : Type) := G × Fr r

def encodeRecord (codec : G1Codec G) (v : Record G) : (Nat × Nat) × Nat :=
  (coords codec v.1,v.2.val)

def weighted : List (Record G) → G
  | [] => 1
  | (Q,a) :: vs => gsmul a Q * weighted vs

def addRecord (P : Nat × Nat) (v : (Nat × Nat) × Nat) : Nat × Nat :=
  affineAdd fpOps P (affineSmul fpOps v.2 v.1)

theorem Curve.fold_records (c : Curve codec) (vs : List (Record G)) (P : G) :
    (vs.map (encodeRecord codec)).foldl addRecord (coords codec P) =
      coords codec (P * weighted vs) := by
  induction vs generalizing P with
  | nil => rw [weighted, mul_one]; rfl
  | cons v vs ih =>
    obtain ⟨Q,a⟩ := v
    rw [weighted,List.map_cons,List.foldl_cons,encodeRecord,addRecord]
    dsimp only
    rw [c.smul_coords,c.add_coords,ih,mul_assoc]

theorem Curve.msm (c : Curve codec) {b : Bytes} {vs : List (Record G)}
    (h : g1MsmPairs? b = some (vs.map (encodeRecord codec))) :
    Yul.g1MsmRelation.validInput b = true ∧
      Yul.g1MsmRelation.output b = some (codec.toEip (weighted vs)) := by
  have ha : (vs.map (encodeRecord codec)).all (fun pr => g1PointMsmValid pr.1) = true := by
    rw [List.all_map,List.all_eq_true]
    intro v _
    exact c.valid_coords v.1
  refine ⟨?_,?_⟩
  · change g1MsmValidInput b = true
    rw [g1MsmValidInput,h]
    exact ha
  · change g1MsmOutput b = _
    have hf := c.fold_records vs 1
    rw [c.origin,one_mul] at hf
    rw [Instances.g1MsmOutput_some h ha,c.encode]
    exact congrArg (fun q => some (g1PointBytes q)) hf

theorem accepted_add {b out : Bytes} (h : g1AddOutput b = some out) :
    Yul.g1AddRelation.validInput b = true ∧ Yul.g1AddRelation.output b = some out := by
  refine ⟨?_,h⟩
  change g1AddValidInput b = true
  unfold g1AddOutput at h
  split at h
  · split at h
    · assumption
    · contradiction
  · contradiction

#assert_axioms Curve.of_holds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Curve.msm [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
