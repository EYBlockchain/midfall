import Midfall.Proofs.Lowering.Stmt
import Midfall.Proofs.Yul.CallRun

/-!
# Midfall.Proofs.Lowering.Precompile: soundness of the two precompile-call statements

## Purpose
The two cases of the soundness theorem that make a precompile call, `callRevert` and `callFlag`, at
an arbitrary world `W` (`Midfall.Proofs.Yul.World`). They are where the oracle moves: every response
the world's call relation permits is the answer of an admissible oracle that differs from the
incoming one at the call's site only (`World.resp`), and the meaning at that oracle is what the run
did.

## Main definitions
None.

## Main statements
* `ioOk_spec`: what the check of a call's addresses guarantees.
* `scSt_mem`, `scSt_halted`, `scSt_env`: the state after a static call; `scSt_memKeep`: it
  changes no byte outside the footprint.
* `sound_callFlag`, `sound_callRevert`: the two cases (`Sound1 W C …`).

## Proof strategy
The Yul rules `TT.callFlag` / `TT.callRevert` (`Midfall.Proofs.Yul.CallRun`) give every run as a
permitted response at a state `Same` as the start. The input bytes are the meaning's input words
(`readBytes_words` with the invariant on the input slots); `World.resp` turns the response into an
oracle `ω'` with `Keep lo (lo+1) ω ω'`; a case split on `ω'`'s answer at the site then matches the
meaning: failure (flag 0, no return data, memory unchanged), or success with the answer (memory
`copyReturn`, which reads back as `CallIO.answer`: `loadWord_copyReturn`).

## Assumptions
None beyond those of the world (`World.resp`, `World.live`, `World.gasLive`).

## References
Round 2's `Proto.Call.CallBlock` / `CallRevert` (the same facts per block, through the WP engine);
SPEC §3.3. Transcribed from prototype round 4a, `Proto/Code/CallSound.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul

/-- **What the call check guarantees**: both addresses checked and statically those of the annotated
    words, the input length checked and statically `32 * inW`, both ranges inside their regions,
    input and output words meaningful. -/
theorem ioOk_spec {L : Layout} {S : SState} {io : CallIO} (h : ioOk L S io = true) :
    io.inE.ok L S = true ∧ io.outE.ok L S = true ∧
    io.inE.stat S.K = some (BitVec.ofNat 256 (L.addr io.inR io.inI)) ∧
    io.outE.stat S.K = some (BitVec.ofNat 256 (L.addr io.outR io.outI)) ∧
    io.inI + io.inW ≤ (L.region io.inR).words ∧ io.outI + io.outW ≤ (L.region io.outR).words ∧
    (∀ j, j < io.inW → S.D.has L io.inR (io.inI + j) = true) ∧
    (∀ j, j < io.outW → S.D.has L io.outR (io.outI + j) = true) ∧ L.isRom io.outR = false ∧
    io.lenE.ok L S = true ∧ io.lenE.stat S.K = some (BitVec.ofNat 256 (32 * io.inW)) := by
  simp only [ioOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, k⟩, l⟩, m⟩, n⟩ := h
  exact ⟨a, b, c, d, e, f, g, k, l, m, n⟩

section
variable {st1 : EvmState} {resp : CallResponse} {pin pout : U256} {nin nout : Nat}

/-- Memory after a static call. -/
theorem scSt_mem : (scSt st1 resp pin nin pout nout).memory =
    copyReturn st1.memory pout.toNat (BitVec.ofNat 256 nout).toNat resp.returndata := rfl

/-- A static call does not halt. -/
theorem scSt_halted : (scSt st1 resp pin nin pout nout).halted = st1.halted := by
  simp only [scSt, finishCall]
  rw [ite_eq_right (fun h => h.2 rfl)]
  rfl

/-- A static call keeps the call environment. -/
theorem scSt_env : (scSt st1 resp pin nin pout nout).env = st1.env := by
  simp only [scSt, finishCall]
  rw [ite_eq_right (fun h => h.2 rfl)]
  rfl
end

/-- **A static call writes only its output words**, which lie in the footprint: memory outside
    the footprint after the call is that of a state `Same` as the start. -/
theorem scSt_memKeep {L : Layout} {io : CallIO} {st st1 : EvmState} {resp : CallResponse}
    {pin : U256} {nin : Nat} (hw : io.outI + io.outW ≤ (L.region io.outR).words)
    (hs : Same st st1)
    (hN : (BitVec.ofNat 256 (L.addr io.outR io.outI)).toNat = L.addr io.outR io.outI)
    (hS : (BitVec.ofNat 256 (32 * io.outW)).toNat = 32 * io.outW) :
    MemKeep L st.memory
      (scSt st1 resp pin nin (BitVec.ofNat 256 (L.addr io.outR io.outI))
        (32 * io.outW)).memory := by
  rw [scSt_mem, hN, hS, hs.1]
  exact MemKeep.of_words hw (fun a ha => Bytes.copyReturn_outside _ _ _ _ a ha)

/-- An empty answer copies nothing. -/
theorem copyReturn_nil (m : Nat → UInt8) (p n : Nat) : copyReturn m p n [] = m := by
  funext a; simp only [copyReturn, List.length_nil, Nat.min_zero, Nat.add_zero]
  rw [ite_eq_right (by omega)]

/-- `1 and b2w b` is `b2w b`. -/
theorem one_and_b2w (b : Bool) : (1 : U256) &&& b2w b = b2w b := by cases b <;> decide

/-- The flag of a precompile response. -/
theorem responseOf_flag_none (st : EvmState) : (responseOf none st).flag = 0 := rfl
/-- The flag of a successful precompile response. -/
theorem responseOf_flag_some (out : List UInt8) (st : EvmState) : (responseOf (some out) st).flag =
    1 :=
  rfl

/-- The facts the two call cases share: addresses, input bytes, and the invariant after an answer.
    Stated once, used twice. -/
structure CallFacts (L : Layout) (env : ExecEnv) (S : SState) (σ : Store) (V : Vars)
    (st : EvmState) (io : CallIO) : Prop where
  /-- The input bytes the call reads are the meaning's input. -/
  input : ∀ st1, Same st st1 →
    scIn st1 (BitVec.ofNat 256 (L.addr io.inR io.inI)) (32 * io.inW) = io.input σ
  /-- The output address round-trips. -/
  outN : (BitVec.ofNat 256 (L.addr io.outR io.outI)).toNat = L.addr io.outR io.outI
  /-- The output size round-trips. -/
  outS : (BitVec.ofNat 256 (32 * io.outW)).toNat = 32 * io.outW
  /-- After a failure (memory unchanged), the invariant holds with the output slots meaningful. -/
  fail : ∀ st1 σ', Same st st1 → (∀ r i, σ' (.mem r i) = σ (.mem r i)) →
    DInv L (io.after L S.D) σ' st1.memory
  /-- After a success, the memory `copyReturn` makes holds the answer. -/
  succ : ∀ st1 out, Same st st1 →
    DInv L (io.after L S.D) (Store.setOut σ io out)
      (copyReturn st1.memory (L.addr io.outR io.outI) (32 * io.outW) out)

/-- **The shared facts hold** from the invariant and the call check. -/
theorem callFacts {L : Layout} {env : ExecEnv} {S : SState} {σ : Store} {V : Vars} {st : EvmState}
    {io : CallIO} (hI : Inv L env S σ V st) (hio : ioOk L S io = true) :
    CallFacts L env S σ V st io := by
  obtain ⟨_, _, _, _, hwi, hwo, hhi, hho, hro, _, _⟩ := ioOk_spec hio
  have hbi := L.bounded io.inR
  have hbo := L.bounded io.outR
  have hDI : ∀ st1, Same st st1 → DInv L S.D σ st1.memory := fun st1 hs => (hI.same hs).2.2.2.1
  refine ⟨fun st1 hs => ?_, toNat_ofNat_small (by simp only [Layout.addr] at *; omega),
    toNat_ofNat_small (by omega), fun st1 σ' hs hk => ?_, fun st1 out hs => ?_⟩
  · simp only [scIn]
    rw [toNat_ofNat_small (by simp only [Layout.addr] at *; omega), toNat_ofNat_small (by omega)]
    refine Bytes.readBytes_words _ _ _ _ fun j hj => ?_
    rw [← Layout.addr_add]
    exact (hDI st1 hs).1 _ _ (hhi j hj)
  · refine DInv.write (hDI st1 hs) (fun _ _ => rfl) (fun k hk' => ?_) (fun r i _ => hk r i)
      (fun ro h e => absurd e (Layout.not_rom hro ro h))
      (fun t h e => absurd e (Layout.not_tab hro t h))
    rw [hk]
    exact (hDI st1 hs).1 _ _ (hho k hk')
  · refine DInv.write (hDI st1 hs) (fun a ha => Bytes.copyReturn_outside _ _ _ _ a ha)
      (fun k hk => ?_) (fun r i hn => ?_) (fun ro h e => absurd e (Layout.not_rom hro ro h))
      (fun t h e => absurd e (Layout.not_tab hro t h))
    · rw [Layout.addr_add,
          Bytes.loadWord_copyReturn _ _ _ (fun k => σ (.mem io.outR (io.outI + k))) _
        (fun j hj => by rw [← Layout.addr_add]; exact (hDI st1 hs).1 _ _ (hho j hj)) k hk]
      simp only [Store.setOut, true_and, Nat.le_add_right,
          ite_eq_left (show io.outI + k < io.outI + io.outW by omega),
        Nat.add_sub_cancel_left, CallIO.answer]
    · simp only [Store.setOut]
      rw [ite_eq_right hn]

/-- **`x := staticcall(…)`, `x := and(x, eq(returndatasize(), 32·outW))` is sound at every world.**
    Reading guide:
    * Statement: if the check accepts the call (on a clean path, `x` in scope, addresses and slots
      right) and the site pass gives it the site `lo`, every run ends normally as the meaning says
      at an admissible oracle that differs from `ω` at `lo` only, and a run exists.
    * The check's state after: `x` unknown, the output words meaningful, not clean, flags `[x]`.
    * It does not say which answer the world gives: that is the oracle's choice. -/
theorem sound_callFlag (W : World) (C : Ctx) (s : Nat) (x : String) (io : CallIO) :
    Sound1 W C (.callFlag s x io) := by
  intro fs S R lo hi h hsite env funs V σ st ω hω _ _ hI
  simp only [ACode.sites] at hsite
  split at hsite
  · rename_i hsl
    cases hsite
    subst hsl
    simp only [ACode.check] at h
    split at h
    · exact absurd h fail_ne
    rename_i hcl
    have hcl' : S.clean = true := by simpa using hcl
    split at h
    · exact absurd h fail_ne
    rename_i hxs
    have hxs2 : x ∈ S.ns ∧ C.L.varFree x = true := by simpa using hxs
    have hxs' : x ∈ S.ns := hxs2.1
    split at h
    · rename_i hio
      cases h
      obtain ⟨hin, hout, hsin, hsout, _, hwo, _, _, _, hlen, hslen⟩ := ioOk_spec hio
      have F := callFacts hI hio
      have hinE := hI.eok funs hin
      rw [AExpr.stat_sound hI.2.2.1 env σ _ _ hsin] at hinE
      have houtE := hI.eok funs hout
      rw [AExpr.stat_sound hI.2.2.1 env σ _ _ hsout] at houtE
      have hlenE := hI.eok funs hlen
      rw [AExpr.stat_sound hI.2.2.1 env σ _ _ hslen] at hlenE
      have hxV : x ∈ V.map Prod.fst := hI.1 ▸ hxs'
      have hg0 : σ ghost = 0 := hI.2.2.2.2.2.2.1.1 hcl'
      simp only [ACode.emit]
      refine TT.callFlag (A := io.addr) (nin := 32 * io.inW) (nout := 32 * io.outW) hinE hlenE
        houtE hxV (fun st1 w resp hs hcall => ?_) (fun st1 hs => ⟨W.gasLive st1, fun w => ⟨_,
            W.live ω hω s _ st1⟩⟩)
      obtain ⟨ω', hω', hkeep, hresp⟩ := W.resp ω hω s _ st1 resp hcall
      refine ⟨⟨ω', hω', fun t ht => hkeep t (by omega), ?_⟩, scSt_memKeep hwo hs F.outN F.outS⟩
      obtain ⟨h1, h2, h3, _, h5, h6, _, h8⟩ := hI.same hs
      have hin' : (scReq io.addr w (scIn st1 (BitVec.ofNat 256 (C.L.addr io.inR io.inI))
          (32 * io.inW))).input = io.input σ := F.input st1 hs
      have hKOk : ∀ v, KOk (kset S.K x none) (vset V x v) := fun v =>
        kset_ok h3 (fun _ hw => by cases hw) (look_vset_same V x v hxV)
          (fun y hxy => look_vset_ne V x y v hxy)
      dsimp only
      simp only [ACode.sem]
      cases hans : ω' s (BitVec.ofNat 256 io.addr) (io.input σ) with
      | none =>
          rw [hin'] at hresp
          rw [show (scReq io.addr w _).target = BitVec.ofNat 256 io.addr from rfl, hans] at hresp
          subst hresp
          rw [responseOf_flag_none, zero_and']
          refine ⟨rfl, rfl, _, rfl, Nat.le_refl _, by rw [vset_names]; exact h1, h2, hKOk 0, ?_,
            by rw [scSt_halted]; exact h5, by rw [scSt_env]; exact h6, ⟨?_, ?_⟩,
            h8.set hxs2.2⟩
          · rw [scSt_mem]
            show DInv _ _ _ (copyReturn _ _ _ [])
            rw [copyReturn_nil]
            exact F.fail st1 _ hs (fun r i => by simp [Store.set, (ghost_ne_mem r i).symm])
          · intro hc; cases hc
          · intro _ y hy
            simp only [List.mem_singleton] at hy
            subst hy
            rw [look_vset_same V y 0 hxV]; rfl
      | some out =>
          rw [hin'] at hresp
          rw [show (scReq io.addr w _).target = BitVec.ofNat 256 io.addr from rfl, hans] at hresp
          subst hresp
          rw [responseOf_flag_some, one_and_b2w]
          refine ⟨rfl, rfl, _, rfl, Nat.le_refl _, by rw [vset_names]; exact h1, h2, hKOk _, ?_,
            by rw [scSt_halted]; exact h5, by rw [scSt_env]; exact h6, ⟨?_, ?_⟩,
            h8.set hxs2.2⟩
          · rw [scSt_mem, F.outN, F.outS]
            exact F.succ st1 out hs
          · intro hc; cases hc
          · intro hg; exact absurd hg0 (by simpa [Store.setOut, ghost] using hg)
    · exact absurd h fail_ne
  · cases hsite

/-- **`if iszero(staticcall(…)) { revert(0, 0) }`,
    `if iszero(eq(returndatasize(), 32·outW)) { revert(0, 0) }` is sound at every world.** Reading
    guide:
    * Statement: if the check accepts the call (addresses and slots right; no cleanliness needed, a
      failure reverts) and its site is `lo`, every run reverts or ends normally as the meaning says
      at an admissible oracle that differs from `ω` at `lo` only, and a run exists.
    * The check's state after: the output words meaningful; the flags unchanged. -/
theorem sound_callRevert (W : World) (C : Ctx) (s : Nat) (io : CallIO) :
    Sound1 W C (.callRevert s io) := by
  intro fs S R lo hi h hsite env funs V σ st ω hω _ _ hI
  simp only [ACode.sites] at hsite
  split at hsite
  · rename_i hsl
    cases hsite
    subst hsl
    simp only [ACode.check] at h
    split at h
    · rename_i hio
      cases h
      obtain ⟨hin, hout, hsin, hsout, _, hwo, _, _, _, hlen, hslen⟩ := ioOk_spec hio
      have F := callFacts hI hio
      have hinE := hI.eok funs hin
      rw [AExpr.stat_sound hI.2.2.1 env σ _ _ hsin] at hinE
      have houtE := hI.eok funs hout
      rw [AExpr.stat_sound hI.2.2.1 env σ _ _ hsout] at houtE
      have hlenE := hI.eok funs hlen
      rw [AExpr.stat_sound hI.2.2.1 env σ _ _ hslen] at hlenE
      have horacle : ∀ st1 w resp, Same st st1 → W.calls.Call (scReq io.addr w (scIn st1
          (BitVec.ofNat 256 (C.L.addr io.inR io.inI)) (32 * io.inW))) st1 resp →
          ∃ ω', W.Adm ω' ∧ Keep s (s + 1) ω ω' ∧
            resp = responseOf (ω' s (BitVec.ofNat 256 io.addr) (io.input σ)) st1 := by
        intro st1 w resp hs hcall
        obtain ⟨ω', hω', hkeep, hresp⟩ := W.resp ω hω s _ st1 resp hcall
        refine ⟨ω', hω', fun t ht => hkeep t (by omega), ?_⟩
        rw [hresp]; congr 2; exact F.input st1 hs
      simp only [ACode.emit]
      refine TT.callRevert (A := io.addr) (nin := 32 * io.inW) (nout := 32 * io.outW) hinE hlenE
        houtE (fun st1 w resp hs hcall hbad V' st' hrj hm => ?_)
        (fun st1 w resp hs hcall hf hl => ?_)
        (fun st1 hs => ⟨W.gasLive st1, fun w => ⟨_, W.live ω hω s _ st1⟩⟩)
      · obtain ⟨ω', hω', hk, hresp⟩ := horacle st1 w resp hs hcall
        refine ⟨⟨ω', hω', hk, ?_⟩, by rw [hm]; exact scSt_memKeep hwo hs F.outN F.outS⟩
        dsimp only
        simp only [ACode.sem]
        cases hans : ω' s (BitVec.ofNat 256 io.addr) (io.input σ) with
        | none => exact ⟨rfl, hrj⟩
        | some out =>
            rw [hans] at hresp
            subst hresp
            have hl : io.lenOk out = false := by
              rcases hbad with hb | hb
              · exact absurd hb (by rw [responseOf_flag_some]; decide)
              · have hb' : ¬ BitVec.ofNat 256 out.length = BitVec.ofNat 256 (32 * io.outW) := hb
                simpa [CallIO.lenOk] using hb'
            simp only [hl]
            exact ⟨rfl, hrj⟩
      · obtain ⟨ω', hω', hk, hresp⟩ := horacle st1 w resp hs hcall
        refine ⟨⟨ω', hω', hk, ?_⟩, scSt_memKeep hwo hs F.outN F.outS⟩
        obtain ⟨h1, h2, h3, _, h5, h6, h7, h8⟩ := hI.same hs
        dsimp only
        simp only [ACode.sem]
        cases hans : ω' s (BitVec.ofNat 256 io.addr) (io.input σ) with
        | none => rw [hans] at hresp; subst hresp; exact absurd rfl hf
        | some out =>
            rw [hans] at hresp
            subst hresp
            have hl1 : BitVec.ofNat 256 out.length = BitVec.ofNat 256 (32 * io.outW) := hl
            have hl' : io.lenOk out = true := by simpa [CallIO.lenOk] using hl1
            simp only [hl', ite_true]
            refine ⟨rfl, rfl, _, rfl, Nat.le_refl _, h1, h2, h3, ?_,
              by rw [scSt_halted]; exact h5, by rw [scSt_env]; exact h6,
              h7.ghost_eq rfl rfl rfl, h8⟩
            rw [scSt_mem, F.outN, F.outS]
            exact F.succ st1 out hs
    · exact absurd h fail_ne
  · cases hsite

end Midfall.Proofs.Lowering
