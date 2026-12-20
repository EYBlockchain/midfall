import Midfall.Compiler.Ceremony.Oracle

/-! The reported response is data. Byte comparisons can reject evidence or
leave obligations for the named mathematical operation. A successful
comparison alone cannot discharge a pairing or G2 image obligation. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Production

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2
open Midfall.Yul

/-- Distinguish a test vector using public-point encoding from a
ceremony report, even when the external operation has the same name. -/
inductive Origin where
  | publicTest
  | ceremony
  deriving DecidableEq, Repr

structure Report where
  origin : Origin
  endpoint : String
  query : Bytes
  reply : Option Bytes
  deriving DecidableEq

/-- The second G2 input, the *positive* point [s]₂, in the two-pair query. -/
def Report.point (a : Report) := bytesSlice a.query 512 256

/-- Check every byte of both the exported query and its recorded reply.
Only the public-point branch has a query. An absent report, absent reply
or absent query fails closed. -/
def matchesReply (origin : Origin) (name : String) : Option Bytes → Option Report → Bool
  | some f, some a => decide (a.origin = origin ∧ a.endpoint = name ∧ name ≠ "" ∧
      a.query = f ∧ f.size = 768 ∧ a.reply = some Ceremony.success)
  | _, _ => false

inductive Assessment where
  | rejected
  | conditional
  deriving DecidableEq, Repr

/-- The conditional result still requires `Law`, `Observed` and
`Represented`. A verifier deployment must also meet the source model
conditions for its constructor, key and external evaluator, if present. -/
def assess (origin : Origin) (name : String) (f : Option Bytes) (a : Option Report) : Assessment :=
  if matchesReply origin name f a then .conditional else .rejected

/-- Correct operation on canonical pairs, for the *same* function used
by the installed verifier and its pairing precompile. -/
abbrev Law (p : PairingProduct) : Prop := Pairing2 (P := pairingC) g1CodecC g2CodecFold p

/-- The equality identifies which operation really produced this reply.
An endpoint string by itself gives no such evidence. -/
def Observed (p : PairingProduct) (e : Option Report) : Prop :=
  ∀ a, e = some a → a.reply = pairingOutput p a.query

/-- This is a mathematical image membership premise, separate from the
executable point decoder. No representative appears in report bytes. -/
def Represented (e : Option Report) : Prop :=
  ∀ a, e = some a → ∃ s : G2fold, a.point = g2foldToEip s

variable {p : PairingProduct} {origin : Origin} {name : String}
  {entry : Option Report} {f : Option Bytes} {query : Bytes}

theorem conditional_iff :
    assess origin name f entry = .conditional ↔ matchesReply origin name f entry = true := by
  simp [assess]

theorem matches_iff :
    matchesReply origin name f entry = true ↔
      ∃ q, f = some q ∧ q.size = 768 ∧ name ≠ "" ∧
        entry = some ⟨origin, name, q, some Ceremony.success⟩ := by
  cases f with
  | none => simp [matchesReply]
  | some q =>
    cases entry with
    | none => simp [matchesReply]
    | some a =>
      rcases a with ⟨r,n,u,x⟩
      simp only [matchesReply, decide_eq_true_eq, Option.some.injEq, Report.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl,hn,rfl,hs,rfl⟩
        exact ⟨_,rfl,hs,hn,rfl,rfl,rfl,rfl⟩
      · rintro ⟨_,rfl,hs,hn,rfl,rfl,rfl,rfl⟩
        exact ⟨rfl,rfl,hn,rfl,hs,rfl⟩

theorem exact_reply (h : matchesReply origin name f entry = true)
    (ho : Observed p entry) (hr : Represented entry) :
    ∃ q, f = some q ∧ q.size = 768 ∧
      pairingOutput p q = some Ceremony.success ∧
      Ceremony.success.size = 32 ∧
      ∃! s : G2fold, bytesSlice q 512 256 = g2foldToEip s := by
  obtain ⟨q,hq,hs,_,he⟩ := matches_iff.mp h
  obtain ⟨s,hp⟩ := hr _ he
  exact ⟨q,hq,hs,(ho _ he).symm,wordToBytesBE_size _,s,hp,
    fun _ ht => g2foldToEip_injective (ht.symm.trans hp)⟩

theorem Law.holds (law : Law p) :
    Eip2537.Holds (P := pairingC) g1CodecC g2CodecFold p :=
  ⟨Backend.holds.g1Valid,Backend.holds.g2Valid,law,Backend.holds.g1Add,
    Backend.holds.g1Msm1,Backend.holds.g1Decodes⟩

theorem concrete : Law Backend.product := Backend.holds.pairing2

theorem substitution {q r : Bytes} (hq : q ≠ r) :
    matchesReply origin name (some q)
      (some ⟨origin,name,r,some Ceremony.success⟩) = false := by
  simp [matchesReply,Ne.symm hq]

theorem changed_origin {other : Origin} (hd : origin ≠ other) (a : Report)
    (ha : a.origin = other) : matchesReply origin name f (some a) = false := by
  cases f <;> simp [matchesReply,ha,Ne.symm hd]

theorem missing (origin : Origin) (name : String) (f : Option Bytes) :
    matchesReply origin name f none = false := by cases f <;> rfl

theorem bad_reply (a : Report) (bad : a.reply ≠ some Ceremony.success) :
    matchesReply origin name f (some a) = false := by
  cases f <;> simp [matchesReply,bad]

#assert_axioms conditional_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms matches_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms exact_reply [propext, Classical.choice, Quot.sound] native []
#assert_axioms Law.holds [propext, Classical.choice, Quot.sound] native []
#assert_axioms concrete [propext, Classical.choice, Quot.sound] native []
#assert_axioms substitution [propext, Classical.choice, Quot.sound] native []
#assert_axioms changed_origin [propext, Classical.choice, Quot.sound] native []
#assert_axioms missing [propext, Classical.choice, Quot.sound] native []
#assert_axioms bad_reply [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Production

