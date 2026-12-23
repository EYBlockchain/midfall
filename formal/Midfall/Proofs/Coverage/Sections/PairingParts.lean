import Midfall.Ir.Blocks.Pairing
import Midfall.Proofs.Coverage.Sections.Steps

/-!
# Midfall.Proofs.Coverage.Sections.PairingParts: `ec_pairing` is accepted

## Purpose
The helper that makes the pairing check: it copies two points of `data` and two points of the key
into a frame below the payload and calls the precompile. The check accepts its body and its call,
for any two points of `data`. The final pairing (`Midfall.Proofs.Coverage.Sections.Pairing`) uses
the call and the slot bound `lowD`. Layer: coverage (SPEC §3, §11).

## Main definitions
* `lowD L r i w`: the slots of `persD`, and `w` words of a scratch region below the payload.
* `epNames`, `epK`, `epV`: scope, known arguments and exit bound of `ec_pairing`.
* Tactic `scopy`: one `mcopy`; `slot` is extended to `lowD`.

## Main statements
* `lowZone`, `lowD_data`, `lowD_vk`, `lowD_low`, `persD_lowD`: reading `lowD`.
* `lowD_write`, `lowD_write_data`: what a write keeps.
* `ecPairing_ok`: **the body**: every exit is clean.
* `ecPairing_call`: **the call**: from a clean bound to a clean one.

## Proof strategy
`lowD` is `persD` with one range written, so each fact is the closed form of a write and linear
arithmetic: the scratch ends before the payload starts. The body is one tactic per statement. Its
normal end is clean because the helper tests its own result and reverts; the `leave` happens before
the precompile call, in the clean state of the caller.

## Assumptions
The frame is at word 20 of the region and has 24 words; the points are in `data`; the payload has
the 32 header words (the two G2 points are its last 16).

## References
`Midfall/Ir/Blocks/Pairing.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

/-! ### A written range of the low scratch -/

section
variable {L : Layout} {m : MainMap} {r : RegionName}

/-- **The slots of `persD`, and `w` words of a scratch region below the payload**, `r[i … i+w-1]`.
    -/
def lowD (L : Layout) (r : RegionName) (i w : Nat) : DSet := (persD L false).write L r i w

/-- A low scratch region ends before the payload starts. -/
theorem lowZone (h : IsMain L m) (hm : m.ok = true) (hr : r ∈ lowNames) :
    (L.region r).base + 32 * (L.region r).words ≤ (L.region .vk).base := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hm
  simp only [h.low r hr, h.vk]
  omega

/-- A word of `data` is meaningful in `lowD`. -/
theorem lowD_data (h : IsMain L m) (hm : m.ok = true) (hr : r ∈ lowNames) {i w j : Nat}
    (hw : i + w ≤ (L.region r).words) (hj : j < (L.region .data).words) :
    (lowD L r i w).has L .data j = true := by
  have h1 := lowZone h hm hr
  have h2 := h.zone hm
  rw [lowD, DSet.has_write_iff]
  exact Or.inr ⟨persD_data h hm false hj, by omega⟩

/-- A word of the payload is meaningful in `lowD`. -/
theorem lowD_vk (h : IsMain L m) (hm : m.ok = true) (hr : r ∈ lowNames) {i w j : Nat}
    (hw : i + w ≤ (L.region r).words) (hj : j < (L.region .vk).words) :
    (lowD L r i w).has L .vk j = true := by
  have h1 := lowZone h hm hr
  rw [lowD, DSet.has_write_iff]
  exact Or.inr ⟨persD_vk h hm false hj, by omega⟩

/-- A written word is meaningful in `lowD`. -/
theorem lowD_low {i w j : Nat} (h1 : i ≤ j) (h2 : j < i + w) : (lowD L r i w).has L r j = true := by
  rw [lowD, DSet.has_write_iff]
  exact Or.inl ⟨rfl, h1, h2⟩

/-- `lowD` has the slots of `persD`. -/
theorem persD_lowD (h : IsMain L m) (hm : m.ok = true) (hr : r ∈ lowNames) {i w : Nat}
    (hw : i + w ≤ (L.region r).words) : DLe L (persD L false) (lowD L r i w) := by
  have h1 := lowZone h hm hr
  refine persD_write h hm (DLe.refl _ _) _ _ _ (Or.inr (Or.inr (Or.inl ?_)))
  simp only [Layout.addr]
  omega

/-- **Writing `k` more words from word `j` of the range on** (or right after it): the first `w'`
    words of the range are written. -/
theorem lowD_write (h : IsMain L m) (hm : m.ok = true) (hr : r ∈ lowNames) {i w w' j k : Nat}
    (hw : i + w ≤ (L.region r).words) (h2 : j ≤ i + w)
    (h3 : w' ≤ w ∨ i + w' ≤ j + k) (h4 : j + k ≤ (L.region r).words) :
    DLe L (lowD L r i w') ((lowD L r i w).write L r j k) := by
  intro q l hl
  have hz := lowZone h hm hr
  rw [lowD, DSet.has_write_iff] at hl
  rcases hl with ⟨rfl, h5, h6⟩ | ⟨hl, -⟩
  · rw [DSet.has_write_iff]
    by_cases hin : j ≤ l ∧ l < j + k
    · exact Or.inl ⟨rfl, hin⟩
    · exact Or.inr ⟨lowD_low h5 (by omega), by omega⟩
  · refine persD_write h hm (persD_lowD h hm hr hw) r j k (Or.inr (Or.inr (Or.inl ?_))) _ _ hl
    simp only [Layout.addr]
    omega

/-- **Writing words of `data`** keeps `lowD`. -/
theorem lowD_write_data (h : IsMain L m) (hm : m.ok = true) (hr : r ∈ lowNames) {i w j k : Nat}
    (hw : i + w ≤ (L.region r).words) (hk : j + k ≤ (L.region .data).words) :
    DLe L (lowD L r i w) ((lowD L r i w).write L .data j k) := by
  intro q l hl
  have hz := lowZone h hm hr
  have hz' := h.zone hm
  have hl' := hl
  rw [lowD, DSet.has_write_iff] at hl
  rcases hl with ⟨rfl, h5, h6⟩ | ⟨hl, -⟩
  · rw [DSet.has_write_iff]
    exact Or.inr ⟨hl', by omega⟩
  · exact persD_write h hm (persD_lowD h hm hr hw) .data j k (Or.inl ⟨rfl, hk⟩) _ _ hl

end

/-- `slot` also reads `lowD`. -/
macro_rules
  | `(tactic| slot) => `(tactic| first
      | exact lowD_low (by omega) (by omega)
      | exact lowD_data (by assumption) (by assumption) (by decide) (by omega) (by omega)
      | exact lowD_vk (by assumption) (by assumption) (by decide) (by omega) (by omega))

/-- `scopy hD`: `mcopy`; `hD` says which slots are kept as the bound. -/
macro "scopy" hD:term:max : tactic =>
  `(tactic| (step (Acc1.copyMS ?_ ?_ ?_ ?_ ?_ ?_ (IsMain.isRom (by assumption) (by decide))
               (fun j hj => ?_) $hD)
             · aok
             · aok
             · ev
             · ev
             · omega
             · omega
             · slot))

/-! ### The helper -/

/-- The function scope of `ec_pairing`: its parameters and its result. -/
def epNames : List String := ["success", "lhs_mptr", "rhs_mptr", "ret"]

/-- The arguments of `ec_pairing` known at the call. -/
def epK (L : Layout) (il ir : Nat) : List (String × U256) :=
  [("lhs_mptr", BitVec.ofNat 256 (L.addr .data il)),
   ("rhs_mptr", BitVec.ofNat 256 (L.addr .data ir))]

/-- The bound at the exits of `ec_pairing`: no failure is untested. -/
def epV (L : Layout) : SState :=
  { ns := epNames, K := [], D := persD L false, clean := true, flags := [] }

variable {C : Ctx} {m : MainMap}

/-- **The body of `ec_pairing` is accepted**, for the points at `data[il]` and `data[ir]`: it starts
    clean, and every exit is clean and keeps the slots of `persD`. Hypotheses: `hf`, `hx`, `hv'`,
    the plan's frame and payload are the region's words; `hw`, `hk`, `hl`, `hr`, the frame, the
    key's points and the two points lie in their regions.

    What it does not say: what the result means (the algebra's part). -/
theorem ecPairing_ok (h : IsMain C.L m) (hm : m.ok = true) (P : PairingPlan) (il ir s : Nat)
    (hf : P.framePtr = C.L.addr .pair 20) (hx : lowIx P.lowMptr P.framePtr = 20)
    (hv' : P.vkMptr = C.L.addr .vk 0) (hw : 44 ≤ (C.L.region .pair).words)
    (hk : 32 ≤ (C.L.region .vk).words)
    (hl : il + 4 ≤ (C.L.region .data).words) (hr : ir + 4 ≤ (C.L.region .data).words) :
    AccV C (some epNames)
      { ns := epNames, K := epK C.L il ir, D := persD C.L false, clean := true, flags := [] }
      (ecPairingI P il ir s)
      { ns := "scratch" :: epNames, K := [], D := persD C.L false, clean := true, flags := [] }
        (epV C.L) := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hz := h.zone hm
  have hz' := lowZone h hm (r := .pair) (by decide)
  have h0 : DLe C.L (lowD C.L .pair 20 0) (persD C.L false) := by
    intro r i hh
    rw [lowD, DSet.has_write_iff] at hh
    rcases hh with ⟨_, hh⟩ | hh
    · omega
    · exact hh.1
  rw [hf] at hx
  simp only [ecPairingI, ecPairingPF, toACodeL, PCode.toACode, PExpr.toAExpr, PCallIO.toCallIO,
    Option.map_none, hf, hv', hx]
  unfold epNames epK
  ssetU
  refine AccV.cons (Acc1V.ifLeave ?_ fun T => ?_) ?_
  · aok
  · exact AccV.cons (Acc1V.leave (xs := []) rfl ⟨rfl, KLe.of_forall (by simp [epV]), DLe.refl _ _,
      Or.inl rfl⟩) (AccV.nil (SLe.refl _ _))
  slet (C.L.addr .pair 20)
  refine AccV.strengthen
    (S0 :=
      { ns := "scratch" :: epNames,
        K := ("scratch", BitVec.ofNat 256 (C.L.addr .pair 20)) :: epK C.L il ir,
        D := lowD C.L .pair 20 0, clean := true, flags := [] }) ?_
    ⟨rfl, KLe.refl _, h0, Or.inl rfl⟩
  unfold epNames epK
  scopy (lowD_write (w' := 4) h hm (by decide) (by omega) (by omega) (by omega) (by omega))
  scopy (lowD_write (w' := 12) h hm (by decide) (by omega) (by omega) (by omega) (by omega))
  scopy (lowD_write (w' := 16) h hm (by decide) (by omega) (by omega) (by omega) (by omega))
  scopy (lowD_write (w' := 24) h hm (by decide) (by omega) (by omega) (by omega) (by omega))
  scall (lowD_write (w' := 24) h hm (by decide) (by omega) (by omega) (by omega) (by omega))
  ssetU
  step (Acc1.guardS (by simp) (Or.inr (by simp)) (by simp [look_cons]))
  ssetU
  exact AccV.nil ⟨rfl, KLe.of_forall (by simp), persD_lowD h hm (by decide) (by omega), FLe.refl _⟩

/-- **The call of `ec_pairing`** on the points at `data[il]` and `data[ir]`: accepted from a clean
    bound, and clean afterwards. Hypotheses: the helper is in the table; the plan's addresses are
    those of the regions; the arguments are accepted and have the values the instance is annotated
    for. -/
theorem ecPairing_call (h : IsMain C.L m) (hm : m.ok = true) (P : PairingPlan)
    {fs : Option (List String)} {ns F : List String} {K : List (String × U256)}
    (il ir s il' ir' s' : Nat) {a1 a2 a3 : AExpr}
    (he : C.F.lookup "ec_pairing" = some (ecPairingPF P il' ir' s').sig.2)
    (hf : P.framePtr = C.L.addr .pair 20) (hx : lowIx P.lowMptr P.framePtr = 20)
    (hv' : P.vkMptr = C.L.addr .vk 0) (hw : 44 ≤ (C.L.region .pair).words)
    (hk : 32 ≤ (C.L.region .vk).words)
    (hl : il + 4 ≤ (C.L.region .data).words) (hr : ir + 4 ≤ (C.L.region .data).words)
    (hs : "success" ∈ ns) (hK : look K "success" = none)
    (h1 : a1.ok C.L { ns := ns, K := K, D := persD C.L false, clean := true, flags := F } = true)
    (h2 : a2.ok C.L { ns := ns, K := K, D := persD C.L false, clean := true, flags := F } = true)
    (h3 : a3.ok C.L { ns := ns, K := K, D := persD C.L false, clean := true, flags := F } = true)
    (e2 : a2.stat K = some (BitVec.ofNat 256 (C.L.addr .data il)))
    (e3 : a3.stat K = some (BitVec.ofNat 256 (C.L.addr .data ir))) :
    Acc1 C fs { ns := ns, K := K, D := persD C.L false, clean := true, flags := F }
      (.call false ["success"] "ec_pairing" [a1, a2, a3] (ecPairingI P il ir s))
      { ns := ns, K := K, D := persD C.L false, clean := true, flags := [] } := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hsig : (ecPairingPF P il' ir' s').sig.2 = ⟨["success", "lhs_mptr", "rhs_mptr"], ["ret"],
      emitL (ecPairingI P il ir s)⟩ := rfl
  rw [hsig] at he
  have hbo := ecPairing_ok h hm P il ir s hf hx hv' hw hk hl hr
  generalize ecPairingI P il ir s = inst at he hbo ⊢
  refine
    (Acc1.call
      (S0 :=
      { ns := epNames, K := epK C.L il ir, D := persD C.L false, clean := true, flags := [] })
      (V := epV C.L)
    (T' := { ns := epNames, K := [], D := persD C.L false, clean := true, flags := [] }) he ?_ ?_ ?_
      ?_
    (stmtsBeq_refl _) ?_ ?_ ?_ ?_ hbo ?_ ?_).weaken ?_
  · simp [h1, h2, h3]
  · rfl
  · simp
  · simp only [List.all_eq_true]
    intro y hy
    refine hv y fun e => ?_
    subst e
    simp at hy
  · rfl
  · simp
  · simp [hs]
  · refine ⟨rfl, ?_, DLe.refl _ _, Or.inl rfl⟩
    simp only [fnStart, List.map_cons, e2, e3]
    unfold epK
    cases a1.stat K <;> kle [List.zip_cons_cons, known]
  · exact exitTo_cons (xs := ["scratch"]) rfl
  · exact SLe.refl _ _
  · exact ⟨rfl, KLe.kset_fresh none hK, DLe.refl _ _, Or.inl (by simp [callPost, callClean, epV])⟩

end Midfall.Proofs.Coverage
