import Midfall.Compiler.Accumulator.Raw
import Midfall.Compiler.Accumulator.Carry

/-! Factor the reference decoder into the two possible carried terms.
The relationship is independent of the generated code and holds on
arbitrary raw words, before validating the rest of the public inputs. -/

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

variable {G G₂ Gₜ : Type} {offset : Nat} {iw : Array Word256}

def scalar (w : U256) : FrR := (w.toNat : FrR)
def canonical (w : U256) : Bool := w.ult (word r)

theorem canonical_iff {w : U256} : canonical w = true ↔ w.toNat < r := by
  rw [canonical,BitVec.ult,decide_eq_true_eq,show (word r).toNat = r by decide]

def carried (codec : G1Codec G) (q : Point) (w : U256) : Option G :=
  if q.ok && canonical w then codec.ofEip? q.bytes else none

def single (z : G) (w : U256) : AccMsm FrR G :=
  ⟨#[z],#[scalar w],#[]⟩

def pair (u v : G) (wl wr : U256) : KzgAcc FrR G G₂ Gₜ :=
  ⟨single u wl,single v wr⟩

def combine (codec : G1Codec G) (a b : Point) (wl wr : U256) :
    Option (KzgAcc FrR G G₂ Gₜ) := do
  let u ← carried codec a wl
  let v ← carried codec b wr
  return pair u v wl wr

theorem components (codec : G1Codec G) (a b : Point) (wl wr : U256) :
    (if !(canonical wl) || !(canonical wr) then none else do
       let (al,_) ← a.decode
       let (br,_) ← b.decode
       let u ← codec.ofEip? al
       let v ← codec.ofEip? br
       return pair (G₂ := G₂) (Gₜ := Gₜ) u v wl wr) =
      combine codec a b wl wr := by
  unfold combine carried Point.decode
  cases canonical wl <;> cases canonical wr <;> cases a.ok <;> cases b.ok <;>
    simp [bind,Option.bind] <;> cases codec.ofEip? a.bytes <;> rfl

theorem shape (offset : Nat) : (encoding offset).limbShapeOk = true := rfl

theorem fixed (h : iw.size = offset+12) : (encoding offset).fixedScalarCount iw.size = some 0 := by
  have hp : (encoding offset).fixedPayloadWords = 12 := by
    simp only [AccumulatorEncoding.fixedPayloadWords,AccumulatorEncoding.pointPairWords,
      AccumulatorEncoding.pointWords,wordCount]
    rfl
  rw [h,← hp]
  exact AccumulatorEncoding.fixedScalarCount_exact (encoding offset) 0 (shape offset) rfl

theorem pointWords (offset : Nat) : (encoding offset).pointWords = 5 := by
  rw [AccumulatorEncoding.pointWords,wordCount]
  rfl

theorem canonical_value (w : U256) : canonical w = decide (w.toNat < r) := by
  rw [canonical,BitVec.ult,show (word r).toNat = r by decide]

def decoder (offset : Nat) (codec : G1Codec G) (iw : Array Word256) :
    Option (KzgAcc FrR G G₂ Gₜ) :=
  decodeAcc (encoding offset) codec #[] iw

theorem decode_eq (codec : G1Codec G) (h : iw.size = offset+12) :
    decoder (G₂ := G₂) (Gₜ := Gₜ) offset codec iw =
      combine codec (readPoint iw offset) (readPoint iw (offset+6))
        (iw.getD (offset+5) 0) (iw.getD (offset+11) 0) := by
  rw [decoder,decodeAcc,fixed h,pointWords]
  rw [← components,canonical_value,canonical_value]
  simp only [show (encoding offset).hasCarriedScalars = true from rfl,
    show (encoding offset).offset = offset from rfl,bind,Option.bind,Array.size_empty,
    bne_self_eq_false,Bool.false_eq_true,ite_false,Bool.true_and,ite_true,List.range_zero,
    List.map_nil,List.any_nil,Bool.or_false,List.zip_nil_left,List.foldl_nil,point_eq]
  rfl

variable [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]

theorem single_eval (z : G) (w : U256) :
    (single z w).eval #[] = gsmul (scalar w) z := by
  by_cases h : scalar w = 0 <;> simp [single,AccMsm.eval,msmSpecific,h,gsmul_zero]

theorem collapse_pair (u v : G) (wl wr : U256) :
    (pair (G₂ := G₂) (Gₜ := Gₜ) u v wl wr).fullyCollapse #[] =
      (gsmul (scalar wl) u,gsmul (scalar wr) v) := by
  rw [KzgAcc.fullyCollapse,pair]
  exact Prod.ext (single_eval _ _) (single_eval _ _)

structure Stored (l : Vm.Plan) (codec : G1Codec G) (a : KzgAcc FrR G G₂ Gₜ) (s : EvmState) :
    Prop where
  left : bytesAt s (lhs l) 128 = codec.toEip (a.fullyCollapse #[]).1
  right : bytesAt s (rhs l) 128 = codec.toEip (a.fullyCollapse #[]).2

structure Persistent (l : Vm.Plan) (codec : G1Codec G) (a : KzgAcc FrR G G₂ Gₜ)
    (digestWord : U256) (s : EvmState) : Prop extends Stored l codec a s where
  digest : loadWord s.memory (pn l.memory.vkMptr) = digestWord

variable {s t : EvmState} {l : Vm.Plan} {codec : G1Codec G} {a : KzgAcc FrR G G₂ Gₜ}
  {d : U256}

theorem Stored.preserve (h : Stored l codec a s) (hf : Carry l s t) : Stored l codec a t :=
  ⟨hf.left.trans h.left,hf.right.trans h.right⟩

theorem Persistent.preserve (h : Persistent l codec a d s) (hf : Carry l s t) :
    Persistent l codec a d t :=
  ⟨h.toStored.preserve hf,hf.digest.trans h.digest⟩

#assert_axioms components [propext, Classical.choice, Quot.sound] native []
#assert_axioms fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms decode_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms single_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms collapse_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Persistent.preserve [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

