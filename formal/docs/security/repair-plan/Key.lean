import Midfall.Proofs.Coverage.Main
import Midfall.Proofs.Algebra.Stages.Glue.OfGen
import Midfall.Proofs.Algebra.Stages.TranscriptVKey
import MidfallSecurity.Code.KeyCheck
import Midfall.Reference.Exec.Kzg.GSMul
import ArkLib.Commitments.Functional.KZG.Basic

/-!
# T9 and a public commitment certificate
This checks a sufficient condition on the supplied input, with the original feature
and delta conventions. It makes the remaining semantic data explicit. It does not
produce missing tables, prove their provenance or manufacture an honest setup.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000

noncomputable section
namespace Midfall.RepairPlan.Key
open Midfall Midfall.Halo2 Midfall.Reference Midfall.Spec Midfall.Assumptions
open Midfall.Security Midfall.Security.Assembly
open Midfall.Proofs.Algebra.Stages
open Midfall.Proofs.Coverage

def skeleton (I : GenInput) (t : ℕ → ℕ → Fr r) (σ : ℕ × ℕ → ℕ × ℕ) : Circuit (Fr r) :=
  ⟨I.vk.cs, I.vk.domain.k, I.vk.domain.omega, frDelta, t, σ⟩

def supportedTest (I : GenInput) : Bool := (supportedChecks I).all Prod.snd

def extraTest (I : GenInput) : Bool :=
  let C := skeleton I (fun _ _ => 0) id
  let F := Features.of I.render
  (I.vk.cs.blindingFactors.toOption.any (fun b => decide (b + 1 < I.vk.n))) &&
    decide (keyCircDeg C ≤ (keyMaxExprDeg C + 2) * (keyQuotientLimbs C F + 1)) &&
    I.vk.cs.lookups.toList.all (fun L =>
      L.inputExpressions.toList.all (fun a => decide (a.size = L.tableExpressions.size))) &&
    decide (C.usable * maxLookupInputs C < r)

theorem supported_test (I : GenInput) : supportedTest I = true ↔ Supported I := by
  rw [supported_iff, supportedTest, List.all_eq_true]

theorem recordedDomain (I : GenInput) (hi : Supported I) :
    DomainOk I.vk.domain I.vk.domain.k I.vk.domain.omega := by
  obtain ⟨h, hω, hb⟩ := hi.domain
  exact ⟨hi.keyShape.rows, rfl, rfl,
    ⟨h.pow_eq_one, fun _ he => h.dvd_of_pow_eq_one he⟩,
    eq_inv_of_mul_eq_one_right hω, eq_inv_of_mul_eq_one_left hb⟩

/-- Convert the generator's raw key shape to the exact typed verification-key shape
    required by the security theorem. -/
theorem shape_from_supported (S : Setting) (I : GenInput) (hi : Supported I)
    (hvk : I.vk = S.vk.mapG S.E.g1.toEip)
    (hb : I.vk.cs.blindingFactors.toOption.any (fun b => decide (b + 1 < I.vk.n)) = true) :
    Midfall.Security.KeyShape S.vk (Features.of I.render) := by
  obtain ⟨plan, hp, _⟩ := plan_of_supported hi ⟨0, 0, 0, 0, 0⟩
  have ht := traceKey_of hp hvk
  refine ⟨?_, (pointSetsFixed_mapG S.vk _ _).mp (hvk ▸ hi.pointSetsFixed), ?_⟩
  · rw [← ht.plan]
    exact ht
  · rw [hvk] at hb
    change S.vk.cs.blindingFactors.toOption.any (fun b => decide (b + 1 < S.vk.n)) = true at hb
    cases he : S.vk.cs.blindingFactors with
    | error e => simp [he, Except.toOption] at hb
    | ok b => exact ⟨b, rfl, by simpa [he, Except.toOption] using hb⟩

/-- For any supplied tables that pass T9, after checking the generator's class
    and four additional tests, these are exactly the remaining KeyOf obligations.
    The equality to the decoded key is still an explicit assumption. -/
theorem keyOf_iff (S : Setting) (I : GenInput)
    (hvk : I.vk = S.vk.mapG S.E.g1.toEip)
    (τ : Fr r) (N : ℕ) (t : ℕ → ℕ → Fr r) (σ : ℕ × ℕ → ℕ × ℕ)
    (hI : supportedTest I = true) (he : extraTest I = true)
    (hcheck : keyCheck (skeleton I t σ) = true) :
    let C := skeleton I t σ
    KeyOf (P := S.pairing) C (Features.of I.render) τ N S.vk ↔
      C.n ≤ N ∧
      (∀ c < C.cs.numFixedColumns,
        S.vk.fixedCommitments[c]? = some (commit (P := S.pairing) τ (C.fixedPoly c))) ∧
      (∀ j < C.cs.permutation.columns.size,
        S.vk.permutation.commitments[j]? = some (commit (P := S.pairing) τ (C.sigmaPoly j))) := by
  intro C
  have hi := (supported_test I).mp hI
  simp only [extraTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.mem_toList_iff] at he
  obtain ⟨⟨⟨hb, hdeg⟩, hw⟩, hchar⟩ := he
  obtain ⟨hsel, hq, hbool, hperm⟩ := keyCheck_sound _ hcheck
  have hcs : S.vk.cs = I.vk.cs := (congrArg (·.cs) hvk).symm
  have hdom : S.vk.domain = I.vk.domain := (congrArg (·.domain) hvk).symm
  have hd : S.vk.csDegree = I.vk.csDegree := (congrArg (·.csDegree) hvk).symm
  constructor
  · exact fun h => ⟨h.fits, h.fixed, h.sigma⟩
  rintro ⟨hn, hf, hs⟩
  refine ⟨hcs, ?_, ?_, ?_, ?_, ?_, hf, ?_, hdeg, hs, hn,
    shape_from_supported S I hi hvk hb, hsel, hq, hbool, hw, hperm, hchar⟩
  · rw [hdom]
    exact recordedDomain I hi
  · rw [hcs, hd]
    have hh := hi.degree
    cases h : I.vk.cs.degree with
    | error e => simp [h, Except.toOption] at hh
    | ok d =>
      have : d = I.vk.csDegree := by simpa [h, Except.toOption] using hh
      rw [this]
  · rw [hcs]
    simpa only [Array.mem_toList_iff] using hi.keyShape.adviceQueries
  · rw [hcs]
    simpa only [Array.mem_toList_iff] using hi.keyShape.fixedQueries
  · rw [hcs]
    exact permQueried_iff.mpr hi.permutation
  · have hsize : S.vk.fixedCommitments.size = I.vk.fixedCommitments.size := by
      rw [hvk]
      exact (Array.size_map ..).symm
    exact hsize.trans hi.keyShape.fixed


variable (S : Setting) {n : ℕ}

/-- A condition on the supplied public powers. A release needs the origin
    and encoding of those powers, and a circuit-to-table correspondence. -/
def Columns (powers : Vector S.G₁ (n+1)) (points : Array S.G₁)
    (count : ℕ) (poly : ℕ → Polynomial (Fr r)) : Prop :=
  ∀ j < count, ∃ f : Polynomial.degreeLT (Fr r) (n+1),
    f.1 = poly j ∧ points[j]? = some (KZG.commit powers (Polynomial.degreeLTEquiv _ _ f))

theorem columns_sound (τ : Fr r) (a : Array S.G₁) (k : ℕ) (f : ℕ → Polynomial (Fr r))
    (hc : Columns S (Groups.PowerSrs.tower S.pairing.g₁ τ n) a k f) :
    ∀ j < k, a[j]? = some (commit (P := S.pairing) τ (f j)) := by
  intro j hj
  obtain ⟨g, hg, hv⟩ := hc j hj
  have power (s : Fr r) (Q : S.G₁) : gsmul s Q = Q ^ s.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val s]
    exact gsmul_nat _ _
  rw [hv, KZG.commit_eq, ← hg, commit, power]

/-- Proposed certificate against supplied circuit data. The digest algorithm
    must use the canonical key encoding, excluding the claimed digest itself. -/
structure Evidence (I : GenInput) (t : ℕ → ℕ → Fr r) (σ : ℕ × ℕ → ℕ × ℕ)
    (powers : Vector S.G₁ (n+1)) (digest : GenInput → Fr r) : Prop where
  key : I.vk = S.vk.mapG S.E.g1.toEip
  supported : supportedTest I = true
  extra : extraTest I = true
  tables : keyCheck (skeleton I t σ) = true
  transcript : S.vk.transcriptRepr = digest I
  size : (skeleton I t σ).n ≤ n+1
  arity : I.ni ≤ (skeleton I t σ).n
  fixed : Columns S powers S.vk.fixedCommitments
    (skeleton I t σ).cs.numFixedColumns (skeleton I t σ).fixedPoly
  permutation : Columns S powers S.vk.permutation.commitments
    (skeleton I t σ).cs.permutation.columns.size (skeleton I t σ).sigmaPoly

/-- A certificate over the same setup suffices for the key premise of T3.
    The verifier environment and the G2 parameters are separate premises. -/
theorem certificate (I : GenInput) (t : ℕ → ℕ → Fr r) (σ : ℕ × ℕ → ℕ × ℕ)
    (powers : Vector S.G₁ (n+1)) (digest : GenInput → Fr r) (τ : Fr r)
    (hu : powers = Groups.PowerSrs.tower S.pairing.g₁ τ n)
    (e : Evidence S I t σ powers digest) :
    KeyOf (P := S.pairing) (skeleton I t σ) (Features.of I.render) τ (n+1) S.vk ∧
    S.vk.transcriptRepr = digest I ∧ I.ni ≤ (skeleton I t σ).n ∧ I.ni < 2^31 := by
  subst powers
  refine ⟨(keyOf_iff S I e.key τ (n+1) t σ e.supported e.extra e.tables).mpr
    ⟨e.size, columns_sound S τ _ _ _ e.fixed, columns_sound S τ _ _ _ e.permutation⟩,
    e.transcript, e.arity, ?_⟩
  obtain ⟨b, _, hb⟩ := ((supported_test I).mp e.supported).lagrange
  unfold lagrangeTableRoom at hb
  omega

#print axioms supported_test
#print axioms recordedDomain
#print axioms shape_from_supported
#print axioms keyOf_iff
#print axioms columns_sound
#print axioms certificate
end Midfall.RepairPlan.Key
end
