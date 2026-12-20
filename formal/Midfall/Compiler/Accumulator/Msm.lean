import Midfall.Compiler.Accumulator.Native
import Midfall.Compiler.Transcript.Buffer

/-! A one-pair G1MSM is both the subgroup check and the collapse step
for each accumulator side. Failure is observable even when the
carried scalar is zero. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Accumulator

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop lookupFun hoist)
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul (PairingProduct)
open Direct (word number_eval)
open Source (Table Body)

variable {G G₂ Gₜ : Type}
  [Group G] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G G₂ Gₜ]
variable {codec : G1Codec G} {c₂ : G2Enc G₂} {product : PairingProduct} {gas : ExternalGas}
  {f : FunEnv (Dialect (callsOf product) gas)} {V : VEnv (Dialect (callsOf product) gas)}
  {s t u : EvmState} {dst sp : Nat} {q : Point} {w : U256}

open Midfall.Yul (g1MsmRelation g1MsmFrame g1MsmValidInput)
open Midfall.Yul.Bridge (failResp)
open Opening (Outside returned)

theorem scalar_bytes (hw : canonical w = true) :
    wordToBytesBE w = frToInputBE (scalar w) := by
  have hv : frWord (scalar w) = w :=
    LoweringV3.LagrangeRows.frWord_ofNat_toNat (by decide : r < 2^256) (canonical_iff.mp hw)
  rw [← Parser.fr_input,hv]

theorem frame_bytes (q : Point) (hw : canonical w = true) :
    q.bytes ++ wordToBytesBE w = g1MsmFrame [(q.bytes,frToInputBE (scalar w))] := by
  rw [scalar_bytes hw,g1MsmFrame,List.foldl_cons,List.foldl_nil,
    PointCheck.append_eq,PointCheck.append_eq,bytesEmpty_append]

theorem valid_iff (hc : G1CodecLaws codec)
    (he : Eip2537.Holds (P := P) codec c₂ product) (q : Point) (w : U256) :
    g1MsmValidInput (q.bytes ++ wordToBytesBE w) = true ↔
      ∃ Q, codec.ofEip? q.bytes = some Q := by
  rw [← PointCheck.append_eq,
    PointCheck.singleton_valid _ _ q.width (LoweringV2.wordToBytesBE_size _)]
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨Q,hQ,_⟩ := he.g1Decodes q.bytes (by rw [q.width]; decide) h
    exact ⟨Q,hQ⟩
  · rintro ⟨Q,hQ⟩
    rw [← hc.eipRoundtrip _ _ hQ]
    exact he.g1Valid Q

structure Reply (codec : G1Codec G) (q : Point) (w : U256) (dst : Nat)
    (s t : EvmState) (ok : Bool) : Prop extends Opening.Frame s t where
  outside : Outside s t dst 128
  status : ok = (codec.ofEip? q.bytes).isSome
  count : ok = true → t.returndata.length = 128
  output : ∀ Q, codec.ofEip? q.bytes = some Q →
    bytesAt t dst 128 = codec.toEip (gsmul (scalar w) Q)

def Issued (product : PairingProduct) (gas : ExternalGas) (sp dst : Nat)
    (s t : EvmState) (ok : Bool) : Prop :=
  (Dialect (callsOf product) gas).Builtin .staticcall
    [word 12000,word 12,word sp,word 160,word dst,word 128] s (.ok [b2w ok] t)

theorem issue (hc : G1CodecLaws codec) (he : Eip2537.Holds (P := P) codec c₂ product)
    (gas : ExternalGas) (hs : sp < 2^256) (hd : dst < 2^256)
    (hw : canonical w = true) (hm : bytesAt s sp 160 = q.bytes ++ wordToBytesBE w) :
    ∃ t ok, Issued product gas sp dst s t ok ∧ Reply codec q w dst s t ok := by
  have hs' := word_nat hs
  have hd' := word_nat hd
  have input : bytesAt s (word sp).toNat (160 : U256).toNat = q.bytes ++ wordToBytesBE w := by
    rw [hs']
    exact hm
  have hval := valid_iff hc he q w
  rw [show g1MsmValidInput = g1MsmRelation.validInput from rfl,←input] at hval
  cases hq : codec.ofEip? q.bytes with
  | none =>
    have hv : g1MsmRelation.validInput (bytesAt s (word sp).toNat (160 : U256).toNat) =
        false := by
      exact Bool.eq_false_iff.mpr (fun h => by
        obtain ⟨Q,hQ⟩ := hval.mp h
        rw [hq] at hQ
        contradiction)
    have hr := PointCheck.failure_staticcall (product := product) (gas := gas)
      (word 12000) (word sp) 160 (word dst) 128 hv
    rw [hs',hd'] at hr
    refine ⟨finishCall .staticcall s (failResp s) sp 160 dst 128,false,hr,?_,?_,?_,?_,?_⟩
    · exact ⟨Yul.Bridge.finishCall_staticcall_worldEq ..,
        LoweringV3.ModexpGeneral.finishCall_staticcall_env ..,
        Yul.Bridge.finishCall_staticcall_halted ..⟩
    · exact fun i hi => LoweringV3.ScalarInvSummary.finishCall_memory_outside sp 160 dst 128 i hi
    · rw [hq]; rfl
    · intro hf; contradiction
    · intro Q hQ
      rw [hq] at hQ
      contradiction
  | some Q =>
    let out := codec.toEip (gsmul (scalar w) Q)
    have hv : g1MsmRelation.validInput (bytesAt s (word sp).toNat (160 : U256).toNat) =
        true := hval.mpr ⟨Q,hq⟩
    have ho : g1MsmRelation.output (bytesAt s (word sp).toNat (160 : U256).toNat) =
        some out := by
      rw [show g1MsmRelation.output = Midfall.Yul.g1MsmOutput from rfl,
        input,frame_bytes q hw,←hc.eipRoundtrip _ _ hq]
      exact he.g1Msm1 Q (scalar w)
    have hr := Opening.staticcall (gas := gas) (Opening.picks_msm product)
      (word 12000) (word sp) 160 (word dst) 128 hv ho
    rw [hs',hd'] at hr
    refine ⟨returned s sp 160 dst 128 out,true,hr,Opening.returned_frame ..,
      Opening.returned_outside s sp 160 dst 128 out,?_,?_,?_⟩
    · rw [hq]; rfl
    · intro _
      rw [Opening.returned_buffer,Array.length_toList,ByteArray.size_data]
      exact hc.eipWidth _
    · intro Q' hQ'
      have hQQ := Option.some.inj (hq.symm.trans hQ')
      subst Q'
      exact Opening.returned_bytes _ _ _ _ out (hc.eipWidth _)

#assert_axioms scalar_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms frame_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms valid_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms issue [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

