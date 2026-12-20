import Midfall.Compiler.Decider.Native
import Midfall.Compiler.Shared

/-! Decider profile with a collapsed accumulator and optional external pin. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {R : Render r G₁ G₂ Gₜ}
  {π cd : Bytes} {u : Array (Fr r)} {d : DualMSM (Fr r) G₁ G₂ Gₜ}


abbrev Encoding := Midfall.Generator.AccumulatorEncoding

/-- To reuse the old check for the *unchanged* clauses, project only
the two newly supported axes out. Payload, schedules and commitments
are always checked on the original input and its actual output. -/
def core (gi : GenInput r G₁ G₂ Gₜ) : GenInput r G₁ G₂ Gₜ :=
  { gi with cfg := { gi.cfg with accumulator := none }
            flags := { gi.flags with externalQuotient := false, expectedQuotient := none } }

def buildFeatures : String := "default,evm,in-circuit-fewer-point-sets,truncated-challenges"

/-- Both build profiles use the same outer verifier. The option for the
recursive circuit affects the supplied circuit. It does not enable the
outer PCS reduction or the outer single commitment feature. -/
def features (s : String) : Bool :=
  decide (s = "truncated-challenges" ∨ s = buildFeatures)

def metadata (gi : GenInput r G₁ G₂ Gₜ) : Bool :=
  features gi.features && decide (gi.E.fewerPointSetsRuntime = false) &&
  decide (gi.frDelta = hashHex gi.E.delta.val) &&
  decide (gi.E.delta.val = Inline.natOfLiteral gi.frDelta)

structure Metadata (gi : GenInput r G₁ G₂ Gₜ) : Prop where
  tag : gi.features = "truncated-challenges" ∨ gi.features = buildFeatures
  outer : gi.E.fewerPointSetsRuntime = false
  formatted : gi.frDelta = hashHex gi.E.delta.val
  delta : gi.E.delta.val = Inline.natOfLiteral gi.frDelta

theorem metadata_iff : metadata gi = true ↔ Metadata gi := by
  simp only [metadata,features,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨f,g⟩,h⟩,i⟩
    exact ⟨f,g,h,i⟩
  · exact fun h => ⟨⟨⟨h.tag,h.outer⟩,h.formatted⟩,h.delta⟩

def encoding (a : Option Encoding) (n : Nat) : Bool :=
  match a with
  | none => false
  | some e =>
    match e.kind with
    | .pointPair => false
    | .pointAndScalar =>
      decide (e.numLimbs = 7 ∧ e.numLimbBits = 56 ∧ e.offset + 12 = n ∧
        (toExec e).fixedScalarCount n = some 0)

theorem encoding_ok {a : Option Encoding} {n : Nat} (h : encoding a n = true) :
    ∃ i, a = some (Generator.AccumulatorEncoding.new i 7 56) ∧ i + 12 = n ∧
      (toExec (Generator.AccumulatorEncoding.new i 7 56)).fixedScalarCount n = some 0 := by
  cases a with
  | none => contradiction
  | some e =>
    obtain ⟨i,l,b,k⟩ := e
    cases k with
    | pointPair => contradiction
    | pointAndScalar =>
      simp only [encoding,decide_eq_true_eq] at h
      obtain ⟨rfl,rfl,hn,h0⟩ := h
      exact ⟨i,rfl,hn,h0⟩

def placement (f : RenderFlags) : Bool :=
  match f.externalQuotient, f.expectedQuotient with
  | false, none => true
  | true, some (len,hash) => decide (0 < len ∧ len < 2^64 ∧ hash ≠ 0)
  | _,_ => false

def Placed (f : RenderFlags) : Prop :=
  (f.externalQuotient = false ∧ f.expectedQuotient = none) ∨
  (f.externalQuotient = true ∧ ∃ len hash, f.expectedQuotient = some (len,hash) ∧
    0 < len ∧ len < 2^64 ∧ hash ≠ 0)

theorem placement_iff {f : RenderFlags} : placement f = true ↔ Placed f := by
  unfold placement Placed
  cases f.externalQuotient <;> cases f.expectedQuotient <;> simp
  rename_i q
  exact ⟨fun h => ⟨q.1,q.2,rfl,h⟩,fun ⟨_,_,e,h⟩ => by cases e; exact h⟩

def profile (gi : GenInput r G₁ G₂ Gₜ) : Bool :=
  profileCheck (core gi) && metadata gi && encoding gi.cfg.accumulator gi.cfg.numInstances &&
    placement gi.flags

structure Profile (gi : GenInput r G₁ G₂ Gₜ) : Prop where
  common : Shape (core gi)
  build : Metadata gi
  acc : ∃ i, gi.cfg.accumulator = some (Generator.AccumulatorEncoding.new i 7 56) ∧
    i + 12 = gi.cfg.numInstances ∧
    (toExec (Generator.AccumulatorEncoding.new i 7 56)).fixedScalarCount gi.cfg.numInstances = some 0
  placed : Placed gi.flags

theorem profile_ok (h : profile gi = true) : Profile gi := by
  simp only [profile,Bool.and_eq_true,profileCheck_iff,metadata_iff,placement_iff] at h
  exact ⟨h.1.1.1,h.1.1.2,encoding_ok h.1.2,h.2⟩

theorem Profile.supported (h : Profile gi) (hl : layoutCheck (renderOf gi out) = true)
    (hn : out.out.model.accFixedBases = []) : SupportedW (renderOf gi out) := by
  have b := h.common
  obtain ⟨i,he,_,h0⟩ := h.acc
  refine ⟨⟨b.advice,b.instShape,b.wf.instanceRotZero,b.wf.singlePhase,
    b.wf.domainConsistent.2,b.points,(Bool.and_eq_true _ _).mp hl,b.production,b.wf,b.separate⟩,
    Or.inr ⟨_,he,h0,hn⟩,?_,?_⟩
  · intro e he'
    cases Option.some.inj (he'.symm.trans he)
    rfl
  · rcases h.placed with a | ⟨hx,n,k,hq,_⟩
    · exact Or.inl a
    · exact Or.inr ⟨hx,n,k,hq⟩


#assert_axioms metadata_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms encoding_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms placement_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms profile_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Profile.supported [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
