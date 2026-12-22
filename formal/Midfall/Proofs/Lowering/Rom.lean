import Midfall.Proofs.Lowering.Stmt

/-!
# Midfall.Proofs.Lowering.Rom: soundness of `switch` and of the key load

## Purpose
The soundness cases of the two statements that serve the key (SPEC §7.1; PLAN §3 decision 47):
* `switch e …` on a value the check knows: the run takes the arm the meaning selects, so the case
  is the block rule applied to that arm;
* the key load `extcodecopy(vk, VK_MPTR, 0x01, 32 w)`: it writes the payload into the read-only
  region, which then holds it (the read-only clause of `DInv`), under the invariant's clause
  `RomVar`.

## Main definitions
None.

## Main statements
* `TT.switch`: the Yul rule for `switch` (the vendored `selectSwitch`).
* `selectSwitch_emit`: the block the erased switch selects is the erasure of the meaning's arm.
* `sound_switch`, `sound_codeCopy`: the two soundness cases.
* `RomMem.write_other`, `romKeep_store`, `romKeep_copyCd`, `romKeep_copyM`, `romKeep_callOut`,
  `romKeep_load`: the read-only clause after each kind of write.

## Proof strategy
`switch`: the scrutinee evaluates to its static value, the selected Yul block is the erasure of
`arm (selSw …)`, and `block_tt` for that arm on its sub-interval of sites (`loopSites_arm`).
The load: `tt_write` with `copyInto` of the key's code from byte 1, which `RomVar` says is the
payload, as `sound_copyCd` does for calldata.

## Assumptions
None beyond the invariant `Inv`, whose clause `RomVar` says that the code at the address the key's
variable holds is one byte followed by the payload.

## References
SPEC §7.1; PLAN §3 decision 47.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul

section
variable {c : ExternalCalls} {g : ExternalGas}

/-- **`switch`**: the scrutinee evaluates to `v`, then the selected block runs. -/
theorem TT.switch {funs : FunEnv (DG c g)} {V st} {ce : Expr EVM.Op}
    {cases : List (Literal × Block EVM.Op)} {dflt : Option (Block EVM.Op)} {v : U256}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop} (he : EOk funs V st ce v)
    (h : ∀ st1, Same st st1 → TT funs V st1 (.stmt (.block (selectSwitch (DG c g) v cases dflt)))
        Q) :
    TT funs V st (.stmt (.switch ce cases dflt)) Q := by
  refine ⟨fun V' st' o hr => ?_, ?_⟩
  · cases hr with
    | switchExec hc hb =>
        obtain ⟨st1, h1, hs⟩ := (he st (Same.refl _)).1 _ hc
        cases h1; exact (h _ hs).1 _ _ _ hb
    | switchHalt hc => obtain ⟨_, h1, _⟩ := (he st (Same.refl _)).1 _ hc; cases h1
  · obtain ⟨st1, hc, hs⟩ := (he st (Same.refl _)).2
    obtain ⟨V', st', o, hb, hq⟩ := (h _ hs).2
    exact ⟨_, _, _, Step.switchExec hc hb, hq⟩

/-- **The erased switch selects the erasure of the meaning's arm.** -/
theorem selectSwitch_emit (n : Nat) (key : Nat → Nat) (arm : Nat → List ACode)
    (v : U256) :
    selectSwitch (DG c g) v ((List.range n).map fun j => (Literal.number (key j), emitL (arm j)))
      (some (emitL (arm n))) = emitL (arm (selSw n key v)) := by
  unfold selectSwitch selSw
  rw [List.find?_map]
  have hp : ((fun p : Literal × Block EVM.Op => decide (v = (DG c g).litValue p.1)) ∘
      fun j => (Literal.number (key j), emitL (arm j))) =
      fun j => decide (BitVec.ofNat 256 (key j) = v) := by
    funext j
    simp only [Function.comp, eq_comm (a := v)]
    rfl
  rw [hp]
  cases (List.range n).find? (fun j => decide (BitVec.ofNat 256 (key j) = v)) <;> rfl

end

/-- **`switch` on a statically known value** is sound: the run and the meaning both take the arm
    `selSw n key v`, and that arm is a block whose sites lie inside the switch's. -/
theorem sound_switch (W : World) (C : Ctx) (e : AExpr) (n : Nat) (key : Nat → Nat)
    (arm : Nat → List ACode) (harm : ∀ j, SoundL W C (arm j)) :
    Sound1 W C (.switch e n key arm) := by
  -- Strategy: invert the check (known value `v`), take the arm's sub-interval of sites, run
  -- `TT.switch` with the arm's `block_tt`, and widen its oracle interval to the switch's.
  intro fs S R lo hi h hsite env funs V σ st ω hω hfs hF hI
  simp only [ACode.check] at h
  split at h
  · exact absurd h fail_ne
  rename_i hok
  split at h
  · rename_i v hv
    obtain ⟨Rb, hRb, hx⟩ := bindE_ok h
    have hev : e.eval env V σ = v := AExpr.stat_sound hI.2.2.1 env σ e v hv
    simp only [ACode.sites] at hsite
    obtain ⟨_, ha⟩ := loopSites_arm _ (fun j a b h' => (sitesL_local C (arm j) a b h').1)
      (n + 1) 0 lo hi hsite
    obtain ⟨a, b, h1, h2, h3⟩ := ha (selSw n key v) (Nat.zero_le _)
      (by have := selSw_le n key v; omega)
    have hok' : e.ok C.L S = true := by simpa using hok
    simp only [ACode.emit]
    refine TT.single (TT.switch (hI.eok funs hok') fun st1 hs => ?_)
    rw [selectSwitch_emit, hev]
    refine (block_tt W C _ (harm _) hRb h3 hx hω hfs hF (hI.same hs)).conseq ?_
    intro V' st' o ⟨⟨ω', hω', hk, hq⟩, hm⟩
    refine ⟨⟨ω', hω', hk.widen h1 h2, ?_⟩, by rw [← hs.1]; exact hm⟩
    simp only [ACode.sem]
    rw [hev]
    exact hq
  · exact absurd h fail_ne

/-- A word of the payload read from the key's code at byte `1 + q`. -/
theorem wordFrom_drop_one {code bytes : List UInt8} (h : code.drop 1 = bytes) (q : Nat) :
    wordFrom code (1 + q) = wordFrom bytes q := by
  unfold wordFrom
  refine Word.foldl_congr _ _ _ (fun k _ acc => ?_) _
  simp only [byteFrom, ← h, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [show 1 + q + k = 1 + (q + k) by omega]

/-- **The key load** `extcodecopy(vk, VK_MPTR, 0x01, 32 w)` is sound: it ends normally with the
    read-only region's words meaningful, holding the payload (in the store as the meaning says, in
    memory by `RomVar`). -/
theorem sound_codeCopy (W : World) (C : Ctx) (a dst : AExpr) (w : Nat) :
    Sound1 W C (.codeCopy a dst w) := by
  -- Strategy: as `sound_copyCd`, with the key's code in place of calldata; the payload equality
  -- (`RomVar`) gives both the new store words and the read-only clause.
  intro fs S R lo hi h _ env funs V σ st ω hω _ _ hI
  refine TT.lift hω ?_
  simp only [ACode.check] at h
  split at h
  · exact absurd h fail_ne
  rename_i ro hro
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨ha1, ha2⟩, hsa⟩, hsd⟩, hw⟩, -⟩, hnt⟩ := hc
    subst hw
    have hb := C.L.bounded ro.name
    have hd : C.L.addr ro.name 0 + 32 * (C.L.region ro.name).words < 2 ^ 32 := by
      simp only [Layout.addr] at *; omega
    subst hsa
    have hmem : ro.var ∈ S.ns := by simpa [AExpr.ok] using ha1
    obtain ⟨A, hA, hcode⟩ := hI.2.2.2.2.2.2.2 ro hro hmem
    have hva : (AExpr.var ro.var).eval env V σ = A := by simp [AExpr.eval, hA]
    have hvd := AExpr.stat_sound hI.2.2.1 env σ dst _ hsd
    have hargs := AOk.cons (hI.eok funs ha1) (AOk.cons (hI.eok funs ha2)
      (AOk.cons (EOk.lit funs V st 1) (AOk.cons (EOk.lit funs V st (32 * (C.L.region
          ro.name).words))
        (AOk.nil funs V st))))
    rw [hva, hvd] at hargs
    have hn : (BitVec.ofNat 256 (C.L.addr ro.name 0)).toNat = C.L.addr ro.name 0 :=
      toNat_ofNat_small (by omega)
    have hn' : (BitVec.ofNat 256 (32 * (C.L.region ro.name).words)).toNat =
        32 * (C.L.region ro.name).words := toNat_ofNat_small (by omega)
    have henv : st.env = env := hI.2.2.2.2.2.1
    simp only [ACode.sem, ACode.emit, hro]
    refine tt_write (r₀ := ro.name) (i₀ := 0) (w := (C.L.region ro.name).words)
      (op := .extcodecopy) (σ' := Store.setCd σ ro.name 0 (C.L.region ro.name).words 0 ro.bytes)
      (fun st1 => { touchMemory st1 (C.L.addr ro.name 0) (32 * (C.L.region ro.name).words) with
        memory := copyInto st1.memory (C.L.addr ro.name 0) 1 (32 * (C.L.region ro.name).words)
          (env.extCodeOf A) })
      (fun m => copyInto m (C.L.addr ro.name 0) 1 (32 * (C.L.region ro.name).words)
          (env.extCodeOf A))
      hI hargs ?_ (fun _ => ⟨rfl, rfl, rfl⟩) ?_ ?_ ?_ rfl
      (fun m => MemKeep.of_words (r := ro.name) (i := 0) (w := (C.L.region ro.name).words)
        (by omega) (fun a' ha' => by
        simp only [copyInto]; rw [ite_eq_right ha'])) ?_
      (fun t ht e => absurd e.symm (by
        simp only [Layout.isTab, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hnt
        exact hnt t ht)) fs
    · intro st1 hs1 r'
      rw [builtin_local rfl]
      show some _ = some r' ↔ _
      rw [hn, hn', hs1.2.1, henv]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => by subst h; rfl⟩
    · intro m a' ha'
      simp only [copyInto]; rw [ite_eq_right ha']
    · intro m _ k hk'
      rw [Layout.addr_add, loadWord_copyInto _ _ _ _ k _ (by omega), wordFrom_drop_one hcode]
      simp only [Store.setCd, true_and, Nat.zero_le, Nat.zero_add,
        ite_eq_left (show k < (C.L.region ro.name).words by omega), Nat.sub_zero]
    · intro r' j hn''
      simp only [Store.setCd]
      rw [ite_eq_right (by simpa using hn'')]
    · intro ro' hro' _ m k hk
      rw [hro] at hro'
      cases hro'
      simp only [copyInto]
      rw [ite_eq_left (by omega), show 1 + (C.L.addr ro.name 0 + k - C.L.addr ro.name 0) = 1 + k by
        omega]
      simp only [byteFrom, ← hcode, List.getD_eq_getElem?_getD, List.getElem?_drop,
        Nat.mul_zero, Nat.zero_add]
  · exact absurd h fail_ne

/-! ### The read-only clause, construct by construct

Every construct that writes memory has a written range that is static: the check requires its
address to be statically the annotated slot's, and its length is a literal (`32`, `32 w`, the call's
`outW`). The soundness proof preserves the read-only clause through `RomMem.write`, one use per
construct: `store`, `copyCd`, `copyM` (`tt_write`, `Midfall.Proofs.Lowering.Stmt`), both call
forms' outputs (`callFacts`, `Midfall.Proofs.Lowering.Precompile`), and the key load
(`sound_codeCopy`). `revert`/`return` end the run. The lemmas below restate those uses at the memory
level, one per construct. -/

/-- A write annotated with a region that is not the read-only one keeps every still-meaningful
    read-only word. -/
theorem RomMem.write_other {L : Layout} {D : DSet} {m m' : Nat → UInt8} {r₀ : RegionName}
    {i₀ w : Nat} (h : RomMem L D m) (hr : L.isRom r₀ = false)
    (hout : ∀ a, ¬ (L.addr r₀ i₀ ≤ a ∧ a < L.addr r₀ i₀ + 32 * w) → m' a = m a) :
    RomMem L (D.write L r₀ i₀ w) m' :=
  RomMem.write h hout (fun ro h' e => absurd e (Layout.not_rom hr ro h'))

/-- `mstore` into `r[i]`, `r` not read-only. -/
theorem romKeep_store {L : Layout} {D : DSet} {m : Nat → UInt8} {r : RegionName} {i : Nat}
    (h : RomMem L D m) (hr : L.isRom r = false) (v : U256) :
    RomMem L (D.write L r i 1) (storeWord m (L.addr r i) v) :=
  RomMem.write_other h hr (fun a ha => storeWord_out m _ v a (by omega))

/-- `calldatacopy` into `r[i…i+w-1]`, `r` not read-only. -/
theorem romKeep_copyCd {L : Layout} {D : DSet} {m : Nat → UInt8} {r : RegionName} {i w : Nat}
    (h : RomMem L D m) (hr : L.isRom r = false) (src : Nat) (cd : List UInt8) :
    RomMem L (D.write L r i w) (copyInto m (L.addr r i) src (32 * w) cd) :=
  RomMem.write_other h hr (fun a ha => by simp only [copyInto]; rw [ite_eq_right ha])

/-- `mcopy` into `r[i…i+w-1]`, `r` not read-only. -/
theorem romKeep_copyM {L : Layout} {D : DSet} {m : Nat → UInt8} {r : RegionName} {i w : Nat}
    (h : RomMem L D m) (hr : L.isRom r = false) (src : Nat) :
    RomMem L (D.write L r i w) (copyWithin m (L.addr r i) src (32 * w)) :=
  RomMem.write_other h hr (fun a ha => by simp only [copyWithin]; rw [ite_eq_right ha])

/-- A call's output into `r[i…i+w-1]` (both call forms), `r` not read-only: the return data is
    copied into at most the output range, whatever its length. -/
theorem romKeep_callOut {L : Layout} {D : DSet} {m : Nat → UInt8} {r : RegionName} {i w : Nat}
    (h : RomMem L D m) (hr : L.isRom r = false) (dat : List UInt8) :
    RomMem L (D.write L r i w) (copyReturn m (L.addr r i) (32 * w) dat) :=
  RomMem.write_other h hr (fun a ha => by
    simp only [copyReturn]
    rw [ite_eq_right (fun h' => ha ⟨h'.1, Nat.lt_of_lt_of_le h'.2 (by omega)⟩)])

/-- The key load `extcodecopy(vk, base, 1, 32 w)` with the chain state's code at `vk` dropping its
    first byte to the payload: the read-only region's words hold the payload. -/
theorem romKeep_load {L : Layout} {D : DSet} {m : Nat → UInt8} {ro : Rom} {w : Nat}
    (h : RomMem L D m) (hro : L.rom = some ro) {code : List UInt8}
    (hcode : code.drop 1 = ro.bytes) :
    RomMem L (D.write L ro.name 0 w) (copyInto m (L.addr ro.name 0) 1 (32 * w) code) := by
  refine RomMem.write h (fun a ha => by simp only [copyInto]; rw [ite_eq_right ha])
    (fun ro' h' _ k hk => ?_)
  rw [hro] at h'; cases h'
  simp only [copyInto]
  rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  simp only [byteFrom, ← hcode, List.getD_eq_getElem?_getD, List.getElem?_drop,
    Nat.mul_zero, Nat.zero_add]

end Midfall.Proofs.Lowering
