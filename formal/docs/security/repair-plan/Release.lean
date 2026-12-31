import Midfall.Proofs.Main
import Midfall.Proofs.Text.Unique

/-!
# Proposed deployment and memory obligations

The backend below is a specification interface. It is not an EVM implementation.
Its relations must come from the selected compiler and machine semantics.
A finite list of observed runs cannot discharge the universal obligations.
-/

set_option autoImplicit false
namespace Midfall.RepairPlan.Release
open YulSemantics YulSemantics.EVM
open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Spec
open Midfall.Ir (Precompiles)

/-- One byte range accessed by an assembly instruction, before word wrapping.
    Copies and external calls contribute separate input and output accesses. -/
structure Access where
  addr : ℕ
  len : ℕ
  write : Bool

/-- Conservative policy for the generated main assembly block. Permit
    scratch, a read of the free pointer and unallocated temporary space at
    or above both the entry pointer and the planned base. No zero-slot write. -/
def Allowed (base entry : ℕ) (a : Access) : Prop :=
  a.len = 0 ∨
    (a.addr + a.len ≤ 2^256 ∧
     (a.addr + a.len ≤ 0x40 ∨
      (a.write = false ∧ a.addr = 0x40 ∧ a.len = 32) ∨
      max entry base ≤ a.addr))

/-- A final restored byte cannot hide an earlier access to the reserved area. -/
theorem disjoint {base entry : ℕ} {a : Access} (h : Allowed base entry a)
    (x : ℕ) (hlo : 0x80 ≤ x) (hhi : x < max entry base) :
    ¬ (a.addr ≤ x ∧ x < a.addr + a.len) := by
  unfold Allowed at h
  omega

/-- Two controls for the same store under different compiler reservations. -/
theorem pin_at_entry : Allowed 0x80 0x80 ⟨0x80,32,true⟩ := by
  unfold Allowed
  decide
theorem pin_below_entry : ¬ Allowed 0x80 0x8e0 ⟨0x80,32,true⟩ := by
  unfold Allowed
  decide

/-- Compare the exact key and verifier files for one Rust implementation
    and one lowering. The pin covers VM. Direct mode needs the other build.
    A successful result of the adapter is the unmodified pair of UTF-8 files. -/
def SameSources (H : Hash) (mode : QuotientLowering)
    (emit : GenInput → Option (Bytes × Bytes)) : Prop :=
  (∃ I, Supported I ∧ I.render.layout = .pin ∧ I.render.quotientLowering = mode) ∧
  ∀ I, Supported I → I.render.layout = .pin → I.render.quotientLowering = mode →
    ∀ A, Midfall.gen H I = .ok A → emit I = some (A.vkSol.toUTF8, A.verifierSol.toUTF8)

/-- Use the existing coverage theorem for existence. Source comparison is
    a separate obligation on the real Rust generator and its input adapter. -/
theorem paired_sources (H : Hash) (mode : QuotientLowering)
    (emit : GenInput → Option (Bytes × Bytes)) (same : SameSources H mode emit)
    (I : GenInput) (hi : Supported I) (hp : I.render.layout = .pin)
    (hm : I.render.quotientLowering = mode) :
    ∃ A, Midfall.gen H I = .ok A ∧ Text.Printed A ∧
      emit I = some (A.vkSol.toUTF8, A.verifierSol.toUTF8) := by
  obtain ⟨A, hg⟩ := Midfall.Proofs.Coverage.gen_coverage H I hi
  exact ⟨A, hg, Midfall.Proofs.Text.gen_printedText H I A hg, same.2 I hi hp hm A hg⟩

/-- Exact build inputs. Use the canonical settings bytes, including the target
    EVM, optimizer and metadata settings. The fork specifies the execution rules. -/
structure Target where
  compilerDigest : Bytes
  settings : Bytes
  fork : String

structure Creation where
  key : List UInt8
  verifier : List UInt8

structure Installed where
  key : List UInt8
  verifier : List UInt8
  atKey : U256
  atVerifier : U256

inductive Exit where
  | returned (buf : List UInt8)
  | reverted (buf : List UInt8)
  | fault

/-- The concrete world and gas limit are explicit. The last relation must cover
    all finite prefixes of source-level main-block executions, even on failure.
    A separate proof must justify the mapping of source accesses to compiled code. -/
structure Backend where
  compile : Target → String → String → Option Creation
  deploy : Target → Creation → Option Installed
  run : Target → Installed → ExecEnv → ℕ → Call → Exit → Prop
  mainPrefix : Artifacts → U256 → ExecEnv → Precompiles → Hash → Call → List Access → Prop

/-- The source-side memory target is independent of successful return. -/
def AllAccesses (B : Backend) (I : GenInput) (A : Artifacts) (fmp : U256)
    (W : ExecEnv) (Pc : Precompiles) (H : Hash) : Prop :=
  ∀ call tr, B.mainPrefix A fmp W Pc H call tr →
    ∀ a ∈ tr, Allowed I.layoutBase fmp.toNat a

/-- A separate proposition for a particular release. Compilation and deployment
    must succeed. This does not follow from the generator's coverage theorem. -/
structure ReleaseEvidence (B : Backend) (T : Target) (I : GenInput) (A : Artifacts)
    (init : Creation) (images : Installed) (fmp : U256) (W : ExecEnv)
    (Pc : Precompiles) (H : Hash) : Prop where
  generated : Midfall.gen H I = .ok A
  compiled : B.compile T A.vkSol A.verifierSol = some init
  deployed : B.deploy T init = some images
  separate : images.atKey ≠ images.atVerifier
  keyImage : W.extCodeOf images.atKey = images.key
  verifierImage : W.extCodeOf images.atVerifier = images.verifier
  immutable : W.immutable vkImmutableWord = images.atKey
  payload : images.key = 0xfe :: A.payload
  address : images.atKey.toNat % 2^160 ≠ 1
  memory : AllAccesses B I A fmp W Pc H
  sourceRefinement : ∀ gas call,
    B.run T images W gas call (.returned abiTrue) →
    Contract.AcceptsDespiteFailures A fmp W Pc H call
  acceptedExample : ∃ gas call tr a,
    B.run T images W gas call (.returned abiTrue) ∧
    B.mainPrefix A fmp W Pc H call tr ∧ a ∈ tr ∧
    a.write = true ∧ 0 < a.len ∧ 0x80 ≤ a.addr

variable {B : Backend} {T : Target} {I : GenInput} {A : Artifacts}
    {init : Creation} {images : Installed} {fmp : U256} {W : ExecEnv}
    {Pc : Precompiles} {H : Hash}

/-- Construct the shell linkage needed by the existing generator proof. -/
theorem linked (e : ReleaseEvidence B T I A init images fmp W Pc H) : Linked A W := by
  constructor
  · rw [e.immutable, e.keyImage, e.payload]
  · rw [e.immutable]
    exact e.address

/-- One-way transport. Even on successful compiled runs, the cancellation
    exception and the zero-safe comparator must remain visible. -/
theorem deployed_verdict (e : ReleaseEvidence B T I A init images fmp W Pc H)
    (S : Setting) (hf : S.Faithful I Pc) (gas : ℕ) (call : Call)
    (h : B.run T images W gas call (.returned abiTrue)) :
    call.value = 0 ∧
      (S.ZeroSafeAccPairingCancels H I call.calldata ∨ S.ZeroSafeAccepts H I call.calldata) := by
  have ha := e.sourceRefinement gas call h
  have hl := linked e
  have ho := Midfall.Proofs.gen_failureMonotone H I A fmp W Pc call e.generated hl ha
  refine ⟨((Midfall.Proofs.gen_lowering H I A fmp W Pc call e.generated hl).mp ho).1, ?_⟩
  by_cases hc : S.ZeroSafeAccPairingCancels H I call.calldata
  · exact Or.inl hc
  exact Or.inr (Midfall.Proofs.gen_soundDespiteFailuresZeroSafe S H I A fmp W Pc call
    e.generated hl hf hc ha)

#print axioms disjoint
#print axioms pin_at_entry
#print axioms pin_below_entry
#print axioms paired_sources
#print axioms linked
#print axioms deployed_verdict

end Midfall.RepairPlan.Release
