import MidfallSecurity.Abstract.Refinement
import MidfallSecurity.Abstract.RowIdentitiesZeroSafe

/-!
# W7.S6 S1: zero-safe refinement to `Abs.AcceptsZS`

This file adapts `verify_refines_abs` to the zero-safe verifier (`verifyVia zeroSafePartials`).
The statement starts from scheduled messages `ms` and an accepted wire proof on `msgsWire E ms` and
constructs the abstract values `V` satisfying `Abs.AcceptsZS`.
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs.Algebra.Stages (traceOf algebraOf Reads)
open Midfall.Proofs.ZeroSafe (linearizeAtVia)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **S1.** If the zero-safe verifier accepts the wire form of scheduled messages, the abstract
    verifier accepts their parse under the chain's challenges. -/
theorem verifyVia_zeroSafe_refines_abs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p)
    (hE : EnvOk E F) (hk : KeyShape vk F) (hs : SrsOf (G₁ := G₁) τ params)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hni : inst.size < 2 ^ 31) (hms : ms.map Msg.slot = schedule vk F)
    (hv : verifyVia (Gₜ := Gₜ) zeroSafePartials E H F params vk inst (msgsWire E ms) = .ok ()) :
    ∃ V : Abs.Values (Fr p) G₁,
      Abs.AcceptsZS E F vk τ (Abs.challenges H E F vk inst ms) inst
        (Abs.parse vk F ms) V := by
  obtain ⟨tr, alg, qs, a, b, c, hR⟩ := runOk_of_verifyZS E H F params vk inst ms hv
  obtain ⟨t₁, hrun, t₂, t₃, t₄, hA, hB, hC, -⟩ := hR.runs
  obtain ⟨hu, hθ, hβ, hγ, htr, hy, hx⟩ :=
    challenge_eq E H F vk inst ms hE hk hms hni tr alg t₁ hrun
  obtain ⟨hx1, hx2, hx3, hx4, hf, hq, hpi⟩ :=
    challenge_eq_open_via E H F params vk inst ms hE hk hms hni tr alg qs
      (zeroSafePartials (p := p)) a b c hR
  obtain ⟨ids, hids⟩ := ids_of_linearizeVia zeroSafePartials E F vk inst tr alg qs hR.lin
  have hlast := fun hxn hsf => linLast_row_via E F vk inst (zeroSafePartials (p := p)) tr alg qs ids
    hxn hsf hids hR.lin
  obtain ⟨rd, rfl, rfl, hpts, hev, hevp, hlimbs, hcomPre⟩ :=
    run_reads_strong E H F vk inst ms hE hk hms hni tr alg t₁ hrun
  have hlast := hlast rfl rfl
  have hqs := queries_row_via E F vk inst (zeroSafePartials (p := p)) hE hk rd hpts hev qs hR.lin
  obtain ⟨hfx, ⟨ie, hie1, hie2⟩, hae, hpc, hpe, hle, hte⟩ := algebraOf_named vk F inst hk rd hev
  obtain ⟨bf, hbf, -⟩ := hk.blinding
  have hx' : rd.x = (Abs.challenges H E F vk inst ms).x := hx
  have huser : (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).challenges =
      (Abs.challenges H E F vk inst ms).user := Array.toList_inj.1 hu
  have ht := rowLin_traceShape vk F rd
  have ha := rowLin_algebraShape vk F inst rd hk.trace
  have hc : (if F.committedInstances then (solCommitted : Array (Array G₁))
      else arrayReplicate (solInstances inst).size (#[] : Array G₁)).size = 1 := by
    rw [hk.trace.committed]; rfl
  obtain ⟨hadvq, hfixq⟩ :=
    rowLin_queryBounds_via E F vk inst (zeroSafePartials (p := p)) hk rd qs hR.lin
  have hlast' : (Abs.claimsOf qs).getLast? = some ((Abs.challenges H E F vk inst ms).x,
      Abs.linComOf vk (Abs.challenges H E F vk inst ms).x
        (Abs.challenges H E F vk inst ms).y (Abs.parse vk F ms).limbs ids,
      Abs.linEvalOf (Abs.challenges H E F vk inst ms).y ids) := by
    have hY : rd.y = (Abs.challenges H E F vk inst ms).y := by
      simpa [traceOf] using hy
    have hlimbsList : (List.map (fun i => rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F)
        (.limb i)) (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).limbs)) =
        (Abs.parse vk F ms).limbs := by
      simpa [algebraOf] using hlimbs
    simpa [traceOf, algebraOf, hx', hY, hlimbsList] using hlast
  have hclaims : Formulas.claimsOf vk F (Abs.challenges H E F vk inst ms).x
      (Abs.parse vk F ms)
      (Abs.linComOf vk (Abs.challenges H E F vk inst ms).x
        (Abs.challenges H E F vk inst ms).y (Abs.parse vk F ms).limbs ids)
      (Abs.linEvalOf (Abs.challenges H E F vk inst ms).y ids) = some (Abs.claimsOf qs) := by
    exact rowLin_claimsOf_eq_via E F vk inst (zeroSafePartials (p := p)) hk rd (Abs.parse vk F ms) qs
      (Abs.challenges H E F vk inst ms).x
      (Abs.linComOf vk (Abs.challenges H E F vk inst ms).x
        (Abs.challenges H E F vk inst ms).y (Abs.parse vk F ms).limbs ids)
      (Abs.linEvalOf (Abs.challenges H E F vk inst ms).y ids)
      (Abs.linComOf vk (Abs.challenges H E F vk inst ms).x
        (Abs.challenges H E F vk inst ms).y (Abs.parse vk F ms).limbs ids)
      hx'.symm hcomPre hev hevp.symm hadvq hfixq hR.lin hlast' rfl
  have hslots : qs.toList.map (fun q => slotOf q.commitment) =
      (queryShape vk F).map (·.1) := by
    have hseen := (linearizeVia_queries (chunkPartials := zeroSafePartials (p := p)) (F := F)
      (tr := traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (rowLin_traceShape vk F rd)
      (rowLin_algebraShape vk F inst rd hk.trace) hc hR.lin).1
    have h := congrArg (List.map Prod.fst) hseen
    simpa [List.map_map, Function.comp_def, seen, shapeAt] using h
  obtain ⟨hseen_qs, frontLin, linLin, hqsLin, hfrontLin⟩ :=
    linearizeVia_queries (chunkPartials := zeroSafePartials (p := p)) (F := F) ht ha hc hR.lin
  have hlin_unique : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      slotOf q1.commitment = none → slotOf q2.commitment = none → q1 = q2 := by
    intro q1 hq1 q2 hq2 h1 h2
    have hlast_of : ∀ q ∈ qs.toList, slotOf q.commitment = none → q = linLin := by
      intro q hq hnone
      rw [hqsLin] at hq
      rcases List.mem_append.mp hq with hq | hq
      · have hs := hfrontLin q hq
        rw [hnone] at hs
        simp at hs
      · exact List.mem_singleton.mp hq
    rw [hlast_of q1 hq1 h1, hlast_of q2 hq2 h2]
  have hbeq : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) q1.commitment q2.commitment =
        decide (slotOf q1.commitment = slotOf q2.commitment) := by
    intro q1 hq1 q2 hq2
    apply kzgCommitBeq_slot
    intro h1 h2
    rw [hlin_unique q1 hq1 q2 hq2 h1 h2]
  have hcom : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      slotOf q1.commitment = slotOf q2.commitment →
      Opening.refVal q1.commitment = Opening.refVal q2.commitment := by
    intro q1 hq1 q2 hq2 hsame
    cases hs : slotOf q1.commitment with
    | none =>
        have h1none : slotOf q1.commitment = none := hs
        have h2none : slotOf q2.commitment = none := by rw [← hsame]; exact hs
        rw [hlin_unique q1 hq1 q2 hq2 h1none h2none]
    | some slot =>
        have h1s : slotOf q1.commitment = some slot := hs
        have h2s : slotOf q2.commitment = some slot := by rw [← hsame]; exact hs
        rw [rowLin_refVal_of_slot_via E F vk inst (zeroSafePartials (p := p)) hk rd qs hadvq hfixq
            hR.lin q1 hq1 slot h1s,
          rowLin_refVal_of_slot_via E F vk inst (zeroSafePartials (p := p)) hk rd qs hadvq hfixq
            hR.lin q2 hq2 slot h2s]
  have hlab' : ∀ q ∈ qs.toList, Opening.LabelsCover q.commitment := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have hk' : k < qs.size := by simpa using hk
    exact linearize_labelsCover_via E F vk inst (zeroSafePartials (p := p))
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) qs ht ha hc hR.lin ⟨k, hk'⟩
  obtain ⟨sets, hsets, hlen, hfresh, hfe, hfc, hvv, hwf⟩ :=
    opening_rows E F hE vk (Abs.challenges H E F vk inst ms).x (Abs.parse vk F ms)
      (Abs.linComOf vk (Abs.challenges H E F vk inst ms).x
        (Abs.challenges H E F vk inst ms).y (Abs.parse vk F ms).limbs ids)
      (Abs.linEvalOf (Abs.challenges H E F vk inst ms).y ids)
      qs a b c t₁ t₂ t₃ t₄ hA hB hC hclaims hslots hbeq hcom hlab'
  have hpair := pairing_row E F τ a b c t₃ t₄ hC hwf
    ((pairing_iff τ params hs c.dual).1 hR.check)
  have hids' := hids
  rw [hie1, hae, hpe, hle, hte, huser] at hids'
  rw [hevp] at hfx hie2 hpc
  rw [hx'] at hie2
  have hI := identities_eq_zeroSafe (δ := E.delta) (vk := vk) (F := F) (inst := inst)
    (ch := Abs.challenges H E F vk inst ms) (evals := (Abs.parse vk F ms).evals) (hk := hk)
    (fx := _) (ie := ie) (pc := _)
    (ae := (Formulas.splitEvals vk F (Abs.parse vk F ms).evals).advice.toArray)
    (pe := (permSetsOf (Formulas.splitEvals vk F (Abs.parse vk F ms).evals).perm
      (permSets vk)).toArray)
    (le := ((Formulas.splitEvals vk F (Abs.parse vk F ms).evals).lookups.map fun ev =>
      (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p))).toArray)
    (te := ((Formulas.splitEvals vk F (Abs.parse vk F ms).evals).trash.map fun t =>
      (⟨t⟩ : Trash.Eval (Fr p))).toArray)
    (hfx := hfx) (hie := hie2) (hae := by simp) (hpc := hpc) (hpe := by simp) (hle := by simp)
    (hte := by simp) (ids := ids)
    (h := by rw [← hevp, ← hx', ← hβ, ← hγ, ← hθ, ← htr]; exact hids')
  refine ⟨{ tri := Formulas.lagrangeOf vk.domain bf (Abs.challenges H E F vk inst ms).x
            ids := ids
            linCom := Abs.linComOf vk (Abs.challenges H E F vk inst ms).x
              (Abs.challenges H E F vk inst ms).y (Abs.parse vk F ms).limbs ids
            linEval := Abs.linEvalOf (Abs.challenges H E F vk inst ms).y ids
            queries := Abs.claimsOf qs
            sets := sets
            fEval := b.fEval
            finalCom := c.finalCom.eval
            v := c.v }, ?_⟩
  exact
    { lagrange := ⟨bf, hbf, rfl⟩
      identities := hI
      linEval := rfl
      linCom := rfl
      queries := by simpa using hclaims
      grouped := by simpa using hsets
      x3Fresh := by rw [← hx3]; exact hfresh
      fEval := by rw [← hx1, ← hx2, ← hx3, ← hq]; exact hfe
      finalCom := by rw [← hx4, ← hx1, ← hf]; exact hfc
      v := by rw [← hx4, ← hq]; exact hvv
      pairing := by rw [← hpi, ← hx3]; exact hpair }


/-- **S1 on a proof read to the end.**  If the zero-safe verifier accepts the bytes `π` and its
    log reads them as `ms`, then `Abs.AcceptsZS` holds on `Abs.parse vk F ms`.  This is the
    form used by T7, where `ms` comes from `readMsgsVia`. -/
theorem verifyVia_zeroSafe_refines_abs_readMsgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p)
    (hE : EnvOk E F) (hk : KeyShape vk F) (hs : SrsOf (G₁ := G₁) τ params)
    (inst : Array (Fr p)) (π : Bytes) (ms : List (Msg (Fr p) G₁))
    (hni : inst.size < 2 ^ 31)
    (hread : readMsgsVia (Gₜ := Gₜ) zeroSafePartials E H F vk inst π = some ms)
    (hv : verifyVia (Gₜ := Gₜ) zeroSafePartials E H F params vk inst π = .ok ()) :
    ∃ V : Abs.Values (Fr p) G₁,
      Abs.AcceptsZS E F vk τ (Abs.challenges H E F vk inst ms) inst
        (Abs.parse vk F ms) V := by
  obtain ⟨hms, hπ⟩ := readMsgsVia_scheduled hE.dummy hk.pointSets hE.codec.compressedRoundtrip
    hread
  rw [← hπ] at hv
  exact verifyVia_zeroSafe_refines_abs E H F params vk τ hE hk hs inst ms hni hms hv

end Midfall.Security.Abstract
