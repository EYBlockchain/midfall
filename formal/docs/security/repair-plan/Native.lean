import MidfallSecurity.Assembly.KnowledgeSound
import MidfallSecurity.Abstract.RefinementZeroSafe
import MidfallSecurity.Abstract.Refinement

/-!
# Candidate T4 and T4′ for native proof bytes

These declarations specify an experiment. The only theorems here are the
round bound, budget arithmetic, and transfer to a challenge-free relation.
The quantitative experiment theorem and any concrete profile remain goals.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Midfall.RepairPlan.Native
open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Assembly Midfall.Security.Abstract Midfall.Security.Game
open Classical

structure SRS (G₁ G₂ : Type) (N : ℕ) where
  powers : Fin N → G₁
  params : ParamsVerifierKZG G₁ G₂

abbrev Issuer (p : ℕ) [Fact (Nat.Prime p)] (G₁ G₂ : Type) (N : ℕ) :=
  SRS G₁ G₂ N → VerifyingKey (Fr p) G₁

abbrev Agent (p : ℕ) [Fact (Nat.Prime p)] (G₁ G₂ : Type) (N : ℕ) (O : Type) :=
  SRS G₁ G₂ N → VerifyingKey (Fr p) G₁ → Strat (Bytes × (ℕ → RefCoeffs p)) O

abbrev Final (p : ℕ) [Fact (Nat.Prime p)] (G₁ : Type) :=
  Array (Fr p) × List (RefBundle p G₁) × List (RefCoeffs p)

/-- A preimage matters only at an eligible round, prefix length and message shape. -/
def ScheduledQValid {K : Type} [Field K] (R : ChainProtocol K)
    (τ : K) (b : Bytes) (qx : ℕ → R.X) : Prop :=
  ∀ j, j < R.k → ∀ pre s m,
    (if j = 0 then pre = ByteArray.empty else pre.size = 32) →
    R.slots m = R.shape j → b = R.query j pre s m → R.valid τ m (qx j)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  (C : Circuit (Fr p)) (N Q : ℕ) (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
  (issue : Issuer p G₁ G₂ N)

def publish (τ : Fr p) : SRS G₁ G₂ N :=
  ⟨fun i => gsmul (τ ^ i.val) P.g₁, .ofParams P.g₂ (gsmul τ P.g₂)⟩

local notation "pub" => publish (P := P) N
local notation "tapes" => Fin (Q + roundsC C) → H256

def FamilyOK : Prop :=
  EnvOk E F ∧ DeltaOf E C ∧ ∀ τ, KeyOf (P := P) C F τ N (issue (pub τ))

def degreeMax (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (N : ℕ) : ℕ :=
  (Finset.range (roundsC C)).sup (roundDegree E C F N)

theorem degree_bound (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (N j : ℕ) : roundDegree E C F N j ≤ degreeMax E C F N := by
  by_cases hj : j < roundsC C
  · exact Finset.le_sup (f := roundDegree E C F N) (Finset.mem_range.mpr hj)
  · unfold roundsC at hj
    unfold roundDegree
    split_ifs <;> omega

/-- The degree used here must cover every round for this exact feature profile. -/
def numerator : ℕ :=
  let T := Q + roundsC C
  T * degreeMax E C F N * digestMult p + T^2

def Budget (bits : ℕ) : Prop :=
  0 < bits ∧ numerator C N Q E F * 2^bits ≤ 2^256

theorem budget_iff (n bits k : ℕ) :
    (n : ENNReal) / 2^k ≤ 1 / 2^bits ↔ n * 2^bits ≤ 2^k := by
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), ENNReal.div_eq_inv_mul, mul_assoc,
      ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff (by simp) (by simp), one_mul]
  norm_cast

theorem statistical_bound (bits : ℕ) (hb : Budget C N Q E F bits) :
    (numerator C N Q E F : ENNReal) / 2^256 ≤ 1 / 2^bits :=
  (budget_iff _ _ _).mpr hb.2

def mass {T : ℕ} (W : Fr p → (Fin T → H256) → Prop) : ENNReal :=
  let count : ℕ := ∑ τ : Fr p, (Finset.univ.filter (W τ)).card
  (count : ENNReal) / ((Fintype.card (Fr p) : ENNReal) * (2 : ENNReal) ^ (256 * T))

def cut (vk : VerifyingKey (Fr p) G₁) (f : Features) : ℕ → ℕ
  | 0 => 0
  | j+1 => squeezeMsgPrefixLen vk f j

/-- Include the final opening, after the last squeeze. -/
def splitAtRounds (vk : VerifyingKey (Fr p) G₁) (f : Features) {α : Type} (xs : List α) :=
  (List.range (squeezeCount vk f + 1)).map fun i =>
    (xs.take (cut vk f (i+1))).drop (cut vk f i)

def coefficients {n : ℕ} {τ : Fr p} {ms : RefBundle p G₁}
    (ρ : Reps (P := P) τ n ms) : RefCoeffs p :=
  (List.range ms.length).map ρ.poly

def consistent {K : Type} [Field K] (R : ChainProtocol K) (H : Hash) (st : LazyState R) : Prop :=
  ∀ b h, st.cache.lookup b = some h → H b = h

structure Packet (p : ℕ) [Fact (Nat.Prime p)] where
  inst : Array (Fr p)
  proof : Bytes
  coeff : RefCoeffs p

variable (A : Agent p G₁ G₂ N (Packet p)) (ni : ℕ) (zs : Bool)

def Reads (vk : VerifyingKey (Fr p) G₁) (z : Packet p) (ms : RefBundle p G₁) : Prop :=
  ms.map Msg.slot = schedule vk F ∧ z.proof = msgsWire E ms

def unpack (vk : VerifyingKey (Fr p) G₁) (z : Packet p) : Final p G₁ :=
  if h : ∃ ms, Reads E F vk z ms then
    (z.inst, splitAtRounds vk F h.choose, splitAtRounds vk F z.coeff)
  else (z.inst, [], [])

def mapLeaf {X Y Z : Type} (f : Y → Z) : Strat X Y → Strat X Z
  | .done z => .done (f z)
  | .query q k => .query q (fun h => mapLeaf f (k h))

def liftBytes : Agent p G₁ G₂ N (Final p G₁) :=
  fun u vk => mapLeaf (unpack E F vk) (A u vk)

def NativeLegal : Prop :=
  ∀ (τ : Fr p), let u := pub τ
    let vk := issue u
    let R := refGameProtocol (P := P) E F vk C N τ
    (A u vk).Bounded Q ∧ ∀ a : tapes,
      let r := runStrat R refToF (ext a) (A u vk) {}
      (∀ e ∈ r.2.log, ScheduledQValid R τ e.1 e.2) ∧
      ∀ ms, Reads E F vk r.1 ms →
        ∃ ρ : Reps (P := P) τ N ms, r.1.coeff = coefficients ρ

def accepted (u : SRS G₁ G₂ N) (H : Hash) (z : Packet p) : Prop :=
  z.inst.size = ni ∧
    (if zs then verifyVia (Gₜ := Gₜ) zeroSafePartials E H F u.params (issue u) z.inst z.proof
     else verify (Gₜ := Gₜ) E H F u.params (issue u) z.inst z.proof) = .ok ()

def extracted (plain : Bool) (τ : Fr p) (vk : VerifyingKey (Fr p) G₁)
    (z : Packet p) (H : Hash) : Prop :=
  ∃ (ms : RefBundle p G₁) (ρ : Reps (P := P) τ N ms),
    Reads E F vk z ms ∧ z.coeff = coefficients ρ ∧
    C.Satisfied (if plain then #[] else (Abs.challenges H E F vk z.inst ms).user)
      z.inst (extract (P := P) C τ N ms ρ)

/-- T4′ must remove the challenge input from the witness relation. -/
theorem extracted_plain (hc : C.ChallengeFree) :
    extracted (P := P) C N E F true = extracted (P := P) C N E F false := by
  funext τ vk z H
  apply propext
  constructor <;> rintro ⟨ms, ρ, hm, he, hw⟩ <;> refine ⟨ms, ρ, hm, he, ?_⟩
  · exact (Circuit.satisfied_iff_of_challengeFree C hc #[] _ _ _).mp hw
  · exact (Circuit.satisfied_iff_of_challengeFree C hc _ #[] _ _).mp hw

/-- Acceptance and the side condition share one lazy cache. The producer
    never receives τ. The event is joint, without conditioning on acceptance. -/
def event (test : Fr p → VerifyingKey (Fr p) G₁ → Packet p → Hash → Prop)
    (τ : Fr p) (a : tapes) : Prop :=
  let u := pub τ
  let vk := issue u
  let R := refGameProtocol (P := P) E F vk C N τ
  let r := runStrat R refToF (ext a) (A u vk) {}
  let z := r.1
  let b := unpack E F vk z
  let st := (chainLazy R refToF (ext a) z.inst 0 ByteArray.empty
    ((b.2.1.zip b.2.2).take R.k) r.2).2
  ∃ H : Hash, consistent R H st ∧ accepted N E F issue ni zs u H z ∧ test τ vk z H

/-- The candidate depends on the published data and tape. The protocol
    parameter used only for acceptance is fixed to zero, on every tape. -/
def reducePublic {T : ℕ} (u : SRS G₁ G₂ N) (a : Fin T → H256) : Polynomial (Fr p) :=
  let R := refGameProtocol (P := P) E F (issue u) C N 0
  let B := liftBytes N E F A
  Game.candidate R (outcome R refToF (B u (issue u)) a)

def rootRisk : ENNReal :=
  mass (T := Q + roundsC C) (rootWins pub N (reducePublic (P := P) C N E F issue A))

def loss (plain : Bool) : ENNReal :=
  mass (event (P := P) C N Q E F issue A ni zs
    (fun τ vk z H => ¬ extracted (P := P) C N E F plain τ vk z H))

/-- Quantify over legal producers at a fixed profile. This inequality
    leaves the probability of the named root event explicit. -/
def T4 (plain : Bool) : Prop :=
  ∀ producer : Agent p G₁ G₂ N (Packet p),
    NativeLegal (P := P) C N Q E F issue producer →
    loss (P := P) C N Q E F issue producer ni zs plain ≤
      (numerator C N Q E F : ENNReal) / 2^256 + rootRisk (P := P) C N Q E F issue producer

theorem t4_plain (hc : C.ChallengeFree) (h : T4 (P := P) C N Q E F issue ni zs false) :
    T4 (P := P) C N Q E F issue ni zs true := by
  intro producer hp
  unfold loss
  rw [extracted_plain (P := P) C N E F hc]
  exact h producer hp

/-- Require evidence, including a legal accepting example, for the same
    parameters as the bound. This is a goal for a profile, not a hypothesis
    that can be discharged by ruling out all producers. -/
structure Profile (bits : ℕ) : Prop where
  family : FamilyOK (P := P) C N E F issue
  fits : ni ≤ C.n
  encoded : ni < 2^31
  powers : 0 < N
  budget : Budget C N Q E F bits
  exampleRun : ∃ producer : Agent p G₁ G₂ N (Packet p),
    NativeLegal (P := P) C N Q E F issue producer ∧
    ∃ τ a, event (P := P) C N Q E F issue producer ni zs (fun _ _ _ _ => True) τ a
  quantitative : T4 (P := P) C N Q E F issue ni zs false

theorem profile_bound (bits : ℕ) (hp : Profile (P := P) C N Q E F issue ni zs bits)
    (ha : NativeLegal (P := P) C N Q E F issue A) :
    loss (P := P) C N Q E F issue A ni zs false ≤
      1 / (2 : ENNReal)^bits + rootRisk (P := P) C N Q E F issue A :=
  (hp.quantitative A ha).trans (add_le_add (statistical_bound C N Q E F bits hp.budget) le_rfl)

/-- The substitution of the whole field cannot pass a positive target once
    the statistical numerator reaches the size of the sample space. -/
theorem reject_unit_bound {bits : ℕ} (h : 2^256 ≤ numerator C N Q E F) :
    ¬ Budget C N Q E F bits := by
  rintro ⟨hb, hpass⟩
  have hi : 2 ≤ (2 : ℕ)^bits :=
    Nat.le_trans (by decide : 2 ≤ (2 : ℕ)^1) (Nat.pow_le_pow_right (by decide) hb)
  have := Nat.mul_le_mul_left (numerator C N Q E F) hi
  omega

/-- To claim a *total* target every term has to fit. A bound on the
    reduction belongs to a specified class of producers and a cost model. -/
theorem total_bound (bits target : ℕ)
    (hp : Profile (P := P) C N Q E F issue ni zs bits)
    (ha : NativeLegal (P := P) C N Q E F issue A)
    (ε : ENNReal) (hroot : rootRisk (P := P) C N Q E F issue A ≤ ε)
    (hfit : 1 / (2 : ENNReal)^bits + ε ≤ 1 / 2^target) :
    loss (P := P) C N Q E F issue A ni zs false ≤ 1 / (2 : ENNReal)^target :=
  (profile_bound C N Q E F issue A ni zs bits hp ha).trans
    ((add_le_add le_rfl hroot).trans hfit)

#print axioms reject_unit_bound
#print axioms total_bound
#print axioms degree_bound
#print axioms budget_iff
#print axioms statistical_bound
#print axioms extracted_plain
#print axioms t4_plain
#print axioms profile_bound

end Midfall.RepairPlan.Native
end
