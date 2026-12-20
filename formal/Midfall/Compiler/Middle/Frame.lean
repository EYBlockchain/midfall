import Midfall.Compiler.Middle.Helper

/-! Use equality of preserved words to transport complete byte intervals,
including the last byte directly next to a quotient scratch write. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Middle

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Lowering.Stage
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Direct (word heap)
open Opening (g1Stored g1Advice tailOf)
open Solidity (Bundle Stamped Protected viewOf Mode)
open Midfall.LoweringV3 (payloadWord PayloadAgrees)

variable {G : Type} {codec : G1Codec G} {vk : VerifyingKey FrR G} {o : CertOut} {l : Vm.Plan}
    {x : SnapXcript r G} {s t u : EvmState} {p q n i : Nat}


open Midfall.Yul.Word (qFoldBytes_succ loadWord_top)
open Vm.Execution (resultSlot mainSlot)
open Solidity (Preserved beforeWrites outsideLinear)

theorem byte_of_word (h : heap t p = heap s p) (hi : i < 32) :
    t.memory (p+i) = s.memory (p+i) := by
  have cut (s : EvmState) :
      ((heap s p >>> (8 * (32 - (i+1)))).setWidth 8).toNat = (s.memory (p+i)).toNat := by
    rw [heap,loadWord_top _ _ _ (by omega) (by omega),qFoldBytes_succ,
      BitVec.setWidth_or,BitVec.setWidth_shiftLeft_of_le (by decide),
      BitVec.shiftLeft_eq_zero (by decide),BitVec.zero_or,BitVec.setWidth_ofNat_of_le (by decide),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (UInt8.toNat_lt _)]
  exact UInt8.toNat_inj.mp (by rw [← cut t,← cut s,h])

/-- The external evaluator's compact result occupies a scratch interval
strictly before the live transcript and verifying key. -/
def returnEnd (o : CertOut) : Nat :=
  match o.out.model.quotientExternal with
  | none => 0
  | some ext => o.out.plan.memory.quotientReturnMptr + ext.outputLen

/-- Half-open intervals left untouched by the quotient and the weights.
    Empty ranges impose no alias condition. -/
def Safe (o : CertOut) (w : Weights.Config) (p n : Nat) : Prop :=
  let l := o.out.plan
  n = 0 ∨ (w.free p n ∧ (p+n ≤ resultSlot l ∨ resultSlot l+32 ≤ p) ∧
    p+n ≤ l.memory.selectorAccMptr ∧ p+n ≤ mainSlot l ∧ p+n ≤ l.memory.quotientStackMptr ∧
    (p+n ≤ Source.quotientSlot o ∨ Source.quotientSlot o+64 ≤ p) ∧ returnEnd o ≤ p)

instance (o : CertOut) (w : Weights.Config) (p n : Nat) : Decidable (Safe o w p n) := by
  unfold Safe; dsimp only; infer_instance

variable {w : Weights.Config} {a : Weights.Algebra G} {y : FrR} {es : Direct.Terms r}

theorem Safe.sub {m : Nat} (h : Safe o w p n) (hl : p ≤ q) (hh : q+m ≤ p+n) :
    Safe o w q m := by
  unfold Safe at *
  rcases h with h|⟨hw,h⟩
  · left; omega
  · exact .inr ⟨hw.sub hl hh,by omega⟩

theorem Safe.free (h : Safe o w p 32) : w.free p 32 := (h.resolve_left (by decide)).1

theorem Safe.atWord (h : Safe o w p 32) : Preserved o p := by
  obtain ⟨_,h1,h2,h3,h4,h5,_⟩ := h.resolve_left (by decide)
  exact ⟨⟨h1,h2,h3,h4⟩,h5⟩

theorem Safe.above (h : Safe o w p 32) : returnEnd o ≤ p :=
  (h.resolve_left (by decide)).2.2.2.2.2.2

structure Preserves (o : CertOut) (w : Weights.Config) (s t : EvmState) : Prop
    extends Opening.Frame s t where
  word : ∀ p, Safe o w p 32 → heap t p = heap s p

theorem preserves_of_words (hw : Weights.Changed w s u) (hf : Opening.Frame u t)
    (hp : ∀ p, returnEnd o ≤ p → Preserved o p → heap t p = heap u p) :
    Preserves o w s t :=
  ⟨hw.toFrame.trans hf,fun _ hs => (hp _ hs.above hs.atWord).trans (hw.word hs.free)⟩

theorem preserves (hw : Weights.Changed w s u) (hq : Solidity.Quotient o u t a y es) :
    Preserves o w s t := by
  have ht : Opening.Frame u t := by
    rw [hq.state]
    exact ⟨by exact Midfall.Yul.Bridge.WorldEq.refl u,rfl,rfl⟩
  exact preserves_of_words hw ht fun p _ => hq.frame p

theorem Preserves.bytes (h : Preserves o w s t) (hs : Safe o w p n) (hn : 32 ≤ n) :
    bytesAt t p n = bytesAt s p n := by
  unfold bytesAt readBytes
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  let j := min i (n-32)
  have hj : j ≤ i ∧ j ≤ n-32 ∧ i-j < 32 := by unfold j; omega
  have hp := h.word (p+j) (hs.sub (by omega) (by omega))
  have hb := byte_of_word hp hj.2.2
  rwa [show p+j+(i-j) = p+i by omega] at hb

theorem Preserves.points (h : Preserves o w s t) {xs : List G} (hh : Safe o w p (128*xs.length))
    (hs : g1Stored codec s p xs) : g1Stored codec t p xs := by
  intro i Q hi
  obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.mp hi
  exact (h.bytes (hh.sub (by omega) (by omega)) (by decide)).trans (hs _ _ hi)

theorem Preserves.evals (h : Preserves o w s t) {xs : List FrR} (hh : Safe o w p (32*xs.length))
    (hs : Weights.stored s p xs) : Weights.stored t p xs := by
  intro i z hi
  obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.mp hi
  exact (h.word _ (hh.sub (by omega) (by omega))).trans (hs _ _ hi)

#assert_axioms byte_of_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms preserves_of_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms preserves [propext, Classical.choice, Quot.sound] native []
#assert_axioms Preserves.bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Preserves.points [propext, Classical.choice, Quot.sound] native []
#assert_axioms Preserves.evals [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Middle

