import Midfall.Proofs.Lowering.Inv

/-!
# Midfall.Proofs.Lowering.Stmt: soundness of the simple statements, lists, blocks and `if`

## Purpose
The per-construct cases of the soundness theorem (`Midfall.Proofs.Lowering.Sound`) for every
construct but `forN`, `call`, the two precompile calls,
`switch` and the key load: each is a lemma `Sound1 W C x` (or
`SoundL W C cs`), at any world `W`, taking the soundness of its sub-lists as hypotheses, so that the
main theorem is a short structural recursion. The call-free leaves are proved at the incoming oracle
and lifted (`TT.lift`); sequencing merges the oracles of the two parts
(`Midfall.Proofs.Lowering.Inv`).

## Main definitions
None.

## Main statements
* `sound_letE`, `sound_let0`, `sound_assign`, `sound_pop`, `sound_store`, `sound_copyCd`,
  `sound_copyM`, `sound_revert0`, `sound_leave`, `sound_ret`: the call-free leaf statements.
* `soundL_nil`, `soundL_cons`: sequencing (the oracle of the first part and that of the rest are
  merged: the rest's oracle agrees with the first's on the first part's sites).
* `block_tt`, `sound_block`, `sound_ifNZ`: blocks and `if` (known condition, or join).

## Proof strategy
Each leaf: invert the check (`split at h`), then one rule of `Midfall.Proofs.Yul.Run` (direct
big-step reasoning) with the expression lemma `Inv.eok`, then rebuild the invariant (`DInv.write`,
`kset_ok`, `FlagInv.setVar`). Sequencing: `TT.append`, whose continuation is the list hypothesis at
the next static state and at the oracle the first part ended with; locality (`sites_local`) shows
the first part's meaning is the same at the rest's oracle. Blocks: `TT.block`, then `exitTo_inv`
(normal exit) and `restore_drop` (leave exit). `if` on an unknown condition: the body starts at
`bodyS` and the skip path at `skipS` (`Inv.enterIf`, `Inv.skipIf`). The frame (`MemKeep`): a write
changes only bytes of valid words of its region (`MemKeep.of_words`), other leaves change no byte
(`MemKeep.of_same`), sequencing composes (`MemKeep.trans`).

## Assumptions
None; every rule holds at every world.

## References
SPEC §4, §5.3. Transcribed from prototype round 4a, `Proto/Code/Stmt.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul

section
variable {c : ExternalCalls} {g : ExternalGas}

/-- **A memory write.** An effect built-in with argument values `vs` that, from every state `Same`
    as the start, ends with no value in `T st1` whose memory is `M` of the old memory; `M` changes
    only bytes of the run `r₀[i₀] … r₀[i₀+w-1]`, makes the run's slots read as `σ'` says, and `σ'`
    agrees with `σ` elsewhere. Then the statement ends normally with the invariant at
    `D.write L r₀ i₀ w`; if `M` changes no byte outside the footprint (`hfp`), memory outside it is
    kept. -/
theorem tt_write {funs : FunEnv (DG c g)} {V : Vars} {st : EvmState} {op : EVM.Op}
    {args : List (Expr EVM.Op)} {vs : List U256} {L : Layout} {env : ExecEnv} {S : SState}
    {σ σ' : Store} {r₀ : RegionName} {i₀ w : Nat}
    (T : EvmState → EvmState) (M : (Nat → UInt8) → Nat → UInt8)
    (hI : Inv L env S σ V st) (ha : AOk funs V st args vs)
    (hop : ∀ st1, Same st st1 → ∀ r, (DG c g).Builtin op vs st1 r ↔ r = .ok [] (T st1))
    (hT : ∀ st1,
        (T st1).memory = M st1.memory ∧ (T st1).halted = st1.halted ∧ (T st1).env = st1.env)
    (hout : ∀ m a, ¬ (L.addr r₀ i₀ ≤ a ∧ a < L.addr r₀ i₀ + 32 * w) → M m a = m a)
    (hnew : ∀ m, DInv L S.D σ m → ∀ k, k < w →
      loadWord (M m) (L.addr r₀ (i₀ + k)) = σ' (.mem r₀ (i₀ + k)))
    (hkeep : ∀ r i, ¬ (r = r₀ ∧ i₀ ≤ i ∧ i < i₀ + w) → σ' (.mem r i) = σ (.mem r i))
    (hg : σ' ghost = σ ghost)
    (hfp : ∀ m, MemKeep L m (M m))
    (hrom : ∀ ro, L.rom = some ro → r₀ = ro.name → ∀ m k, k < 32 * w →
      M m (L.addr r₀ i₀ + k) = byteFrom ro.bytes (32 * i₀ + k))
    (htab : ∀ t ∈ L.tabs, r₀ = t.1 → ∀ i v, i₀ ≤ i → i < i₀ + w → t.2[i]? = some v →
      σ' (.mem r₀ i) = BitVec.ofNat 256 v) (fs : Option (List String)) :
    TT funs V st (.stmts [.exprStmt (.builtin op args)]) (fun V' st' o =>
      Post L env fs S.ns.length (.next V σ') ⟨some { S with D := S.D.write L r₀ i₀ w }, none⟩
        V' st' o ∧ MemKeep L st.memory st'.memory) := by
  refine TT.single (TT.exprBuiltin ha (fun st1 => .ok [] (T st1)) hop fun st1 hs => ?_)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI.same hs
  obtain ⟨hm, hh, he⟩ := hT st1
  refine ⟨⟨rfl, rfl, _, rfl, Nat.le_refl _, h1, h2, h3, ?_, by rw [hh]; exact h5,
      by rw [he]; exact h6,
    h7.ghost_eq rfl rfl hg, h8⟩, ?_⟩
  · rw [hm]
    exact DInv.write h4 (hout _) (hnew _ h4) hkeep (fun ro hr e k hk => hrom ro hr e _ k hk)
      htab
  · rw [hm, ← hs.1]
    exact hfp _

end

/-- The failure ghost is not a memory slot. -/
theorem ghost_ne_mem (r : RegionName) (i : Nat) : ghost ≠ .mem r i := by simp [ghost]

/-- `let x := e`. -/
theorem sound_letE (W : World) (C : Ctx) (x : String) (e : AExpr) : Sound1 W C (.letE x e) := by
  intro fs S R lo hi h _ env funs V σ st ω hω _ _ hI
  refine TT.lift hω ?_
  simp only [ACode.check] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h
    refine TT.single (TT.letE (hI.eok funs hc.1.1) fun st' hs => ⟨?_, MemKeep.of_same hs⟩)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI.same hs
    simp only [ACode.sem]
    refine ⟨rfl, rfl, _, rfl, by simp, by simp [h1], List.nodup_cons.mpr ⟨hc.1.2, h2⟩, ?_, h4, h5,
      h6, ?_, h8.cons hc.2⟩
    · exact kset_ok h3 (fun w hw => (AExpr.stat_sound h3 env σ e w hw).symm) (by simp [look_cons])
        (fun y hxy => by simp [look_cons, hxy])
    · exact FlagInv.setVar (env := env) h7 (by simp [look_cons])
        (fun y hxy => by simp [look_cons, Ne.symm hxy])
  · split at h <;> (try split at h) <;> exact absurd h fail_ne

/-- `let x`, without a value. -/
theorem sound_let0 (W : World) (C : Ctx) (x : String) : Sound1 W C (.let0 x) := by
  intro fs S R lo hi h _ env funs V σ st ω hω _ _ hI
  refine TT.lift hω ?_
  simp only [ACode.check] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h
    refine TT.single (TT.let0 ⟨?_, MemKeep.of_same (Same.refl _)⟩)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
    simp only [ACode.sem]
    refine ⟨rfl, rfl, _, rfl, by simp [SState.letS], by simp [SState.letS, h1],
      List.nodup_cons.mpr ⟨hc.1, h2⟩, ?_, h4, h5, h6, ?_, h8.cons hc.2⟩
    · exact kset_ok h3 (fun w hw => (AExpr.stat_sound h3 env σ (.lit 0) w hw).symm)
        (by simp [look_cons, AExpr.eval]) (fun y hxy => by simp [look_cons, hxy])
    · exact FlagInv.setVar (env := env) (e := .lit 0) h7 (by simp [look_cons, AExpr.eval])
        (fun y hxy => by simp [look_cons, Ne.symm hxy])
  · exact absurd h fail_ne

/-- `x := e`. -/
theorem sound_assign (W : World) (C : Ctx) (x : String) (e : AExpr) :
    Sound1 W C (.assign x e) := by
  intro fs S R lo hi h _ env funs V σ st ω hω _ _ hI
  refine TT.lift hω ?_
  simp only [ACode.check] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h
    refine TT.single (TT.assign1 (hI.eok funs hc.1.1) fun st' hs => ⟨?_, MemKeep.of_same hs⟩)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI.same hs
    simp only [ACode.sem]
    refine ⟨rfl, rfl, _, rfl, Nat.le_refl _, by simp [vset_names, h1], h2, ?_, h4, h5, h6, ?_,
      h8.set hc.2⟩
    · exact kset_ok h3 (fun w hw => (AExpr.stat_sound h3 env σ e w hw).symm)
        (look_vset_same V x _ (h1 ▸ hc.1.2)) (fun y hxy => look_vset_ne V x y _ hxy)
    · exact FlagInv.setVar (env := env) h7 (look_vset_same V x _ (h1 ▸ hc.1.2))
        (fun y hxy => look_vset_ne V x y _ (Ne.symm hxy))
  · split at h <;> (try split at h) <;> exact absurd h fail_ne

/-- `pop(e)`: the expression is evaluated and nothing changes. -/
theorem sound_pop (W : World) (C : Ctx) (e : AExpr) : Sound1 W C (.pop e) := by
  intro fs S R lo hi h _ env funs V σ st ω hω _ _ hI
  refine TT.lift hω ?_
  simp only [ACode.check] at h
  split at h
  · rename_i hc
    cases h
    refine TT.single (TT.exprBuiltin (AOk.cons (hI.eok funs hc) (AOk.nil funs V st))
      (fun st1 => .ok [] st1) ?_ fun st1 hs => ⟨?_, MemKeep.of_same hs⟩)
    · intro st1 _ r'
      rw [builtin_local rfl]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
    · exact ⟨rfl, rfl, _, rfl, Nat.le_refl _, hI.same hs⟩
  · exact absurd h fail_ne

/-- A word stored at `p` changes only bytes `p … p+31`. -/
theorem storeWord_out (m : Nat → UInt8) (p : Nat) (v : U256) (a : Nat)
    (h : ¬ (p ≤ a ∧ a < p + 32)) : storeWord m p v a = m a := by
  simp only [storeWord]; rw [ite_eq_right h]

/-- `mstore(a, e)` at the annotated slot. -/
theorem sound_store (W : World) (C : Ctx) (a : AExpr) (r : RegionName) (i : Nat) (e : AExpr) :
    Sound1 W C (.store a r i e) := by
  intro fs S R lo hi h _ env funs V σ st ω hω _ _ hI
  refine TT.lift hω ?_
  simp only [ACode.check] at h
  split at h
  · exact absurd h fail_ne
  rename_i hab
  split at h
  · exact absurd h fail_ne
  rename_i hsl
  split at h
  · rename_i hst
    cases h
    have hae : a.ok C.L S = true ∧ e.ok C.L S = true := by simpa using hab
    have hvi : i < (C.L.region r).words := by simp [slotOk] at hsl; exact hsl.1
    have hfit : C.L.isRom r = false ∨ e.fits C.L S.K r i = true := by
      simp only [slotOk, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
        Bool.or_eq_true] at hsl
      exact hsl.2
    have hro : ∀ ro, C.L.rom = some ro → r ≠ ro.name := by
      rcases hfit with h | h
      · exact Layout.not_rom h
      · intro ro hr
        simp only [AExpr.fits, hr, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1
    have htb : ∀ t ∈ C.L.tabs, r = t.1 → ∀ v, t.2[i]? = some v →
        e.eval env V σ = BitVec.ofNat 256 v := by
      intro t ht hrt v hv
      rcases hfit with h | h
      · exact absurd hrt (Layout.not_tab h t ht)
      · simp only [AExpr.fits, Bool.and_eq_true, List.all_eq_true] at h
        have := h.2 t ht
        simp only [hrt, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at this
        rw [hv] at this
        exact AExpr.stat_sound hI.2.2.1 env σ e _ (of_decide_eq_true this)
    have hlt := C.L.addr_lt hvi
    have hva := AExpr.stat_sound hI.2.2.1 env σ a _ hst
    have ha := AOk.cons (hI.eok funs hae.1) (AOk.cons (hI.eok funs hae.2) (AOk.nil funs V st))
    rw [hva] at ha
    have hn : (BitVec.ofNat 256 (C.L.addr r i)).toNat = C.L.addr r i := toNat_ofNat_small (by omega)
    simp only [ACode.sem, ACode.emit]
    refine tt_write (r₀ := r) (i₀ := i) (w := 1)
      (fun st1 => { touchMemory st1 (C.L.addr r i) 32 with
        memory := storeWord st1.memory (C.L.addr r i) (e.eval env V σ) })
      (fun m => storeWord m (C.L.addr r i) (e.eval env V σ)) hI ha ?_ (fun _ => ⟨rfl, rfl, rfl⟩)
      ?_ ?_ ?_ (by simp [Store.set, ghost_ne_mem])
      (fun m => MemKeep.of_words (r := r) (i := i) (w := 1) (by omega)
        (fun a' ha' => storeWord_out m _ _ a' (by omega)))
      (fun ro h e => absurd e (hro ro h))
      (fun t ht hrt j v h1 h2 hv => by
        obtain rfl : j = i := by omega
        simp [Store.set, htb t ht hrt v hv]) fs
    · intro st1 _ r'
      rw [builtin_local rfl]
      show some _ = some r' ↔ _
      rw [hn]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => by subst h; rfl⟩
    · intro m a' ha'; exact storeWord_out m _ _ a' (by omega)
    · intro m _ k hk
      obtain rfl : k = 0 := by omega
      simp [Store.set, Word.loadWord_storeWord_same]
    · intro r' i' hn'
      have : Slot.mem r' i' ≠ Slot.mem r i := by
        intro h'; cases h'; exact hn' ⟨rfl, by omega, by omega⟩
      simp [Store.set, this]
  · exact absurd h fail_ne

/-- `calldatacopy(dst, src, 32 * w)` to the annotated slots. -/
theorem sound_copyCd (W : World) (C : Ctx) (dst : AExpr) (r : RegionName) (i : Nat) (src : AExpr)
    (w : Nat) : Sound1 W C (.copyCd dst r i src w) := by
  intro fs S R lo hi h _ env funs V σ st ω hω _ _ hI
  refine TT.lift hω ?_
  simp only [ACode.check] at h
  split at h
  · exact absurd h fail_ne
  rename_i hab
  split at h
  · exact absurd h fail_ne
  rename_i hsl
  split at h
  · rename_i hst
    cases h
    have hae : dst.ok C.L S = true ∧ src.ok C.L S = true := by simpa using hab
    have hw : i + w ≤ (C.L.region r).words := by simp at hsl; exact hsl.1
    have hro : C.L.isRom r = false := by simp at hsl; exact hsl.2
    have hb := C.L.bounded r
    have hd : C.L.addr r i + 32 * w < 2 ^ 32 := by simp only [Layout.addr] at *; omega
    have hva := AExpr.stat_sound hI.2.2.1 env σ dst _ hst
    have ha := AOk.cons (hI.eok funs hae.1) (AOk.cons (hI.eok funs hae.2)
      (AOk.cons (EOk.lit funs V st (32 * w)) (AOk.nil funs V st)))
    rw [hva] at ha
    have hn : (BitVec.ofNat 256 (C.L.addr r i)).toNat = C.L.addr r i := toNat_ofNat_small (by omega)
    have hn' : (BitVec.ofNat 256 (32 * w)).toNat = 32 * w := toNat_ofNat_small (by omega)
    have henv : st.env = env := hI.2.2.2.2.2.1
    simp only [ACode.sem, ACode.emit]
    refine tt_write (r₀ := r) (i₀ := i) (w := w)
      (fun st1 => { touchMemory st1 (C.L.addr r i) (32 * w) with
        memory := copyInto st1.memory (C.L.addr r i) (src.eval env V σ).toNat (32 * w)
          env.calldata })
      (fun m => copyInto m (C.L.addr r i) (src.eval env V σ).toNat (32 * w) env.calldata)
      hI ha ?_ (fun _ => ⟨rfl, rfl, rfl⟩) ?_ ?_ ?_ ?_
      (fun m => MemKeep.of_words hw (fun a' ha' => by
        simp only [copyInto]; rw [ite_eq_right ha']))
      (fun ro h e => absurd e (Layout.not_rom hro ro h))
      (fun t h e => absurd e (Layout.not_tab hro t h)) fs
    · intro st1 hs1 r'
      rw [builtin_local rfl]
      show some _ = some r' ↔ _
      rw [hn, hn', hs1.2.1, henv]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => by subst h; rfl⟩
    · intro m a' ha'
      simp only [copyInto]; rw [ite_eq_right ha']
    · intro m _ k hk'
      rw [Layout.addr_add, loadWord_copyInto _ _ _ (32 * w) k _ (by omega)]
      simp only [Store.setCd, true_and, Nat.le_add_right, ite_eq_left (show i + k < i + w by omega),
        Nat.add_sub_cancel_left]
    · intro r' j hn''
      simp only [Store.setCd]
      rw [ite_eq_right hn'']
    · rfl
  · exact absurd h fail_ne

/-- `mcopy(dst, src, 32 * w)` between annotated slots. -/
theorem sound_copyM (W : World) (C : Ctx) (dst : AExpr) (r : RegionName) (i : Nat) (src : AExpr)
    (r' : RegionName) (i' w : Nat) : Sound1 W C (.copyM dst r i src r' i' w) := by
  intro fs S R lo hi h _ env funs V σ st ω hω _ _ hI
  refine TT.lift hω ?_
  simp only [ACode.check] at h
  split at h
  · exact absurd h fail_ne
  rename_i hab
  split at h
  · exact absurd h fail_ne
  rename_i hsl
  split at h
  · exact absurd h fail_ne
  rename_i hsrc
  split at h
  · rename_i hst
    cases h
    have hae : dst.ok C.L S = true ∧ src.ok C.L S = true := by simpa using hab
    have hw : i + w ≤ (C.L.region r).words ∧ i' + w ≤ (C.L.region r').words := by
      simp at hsl; exact hsl.1
    have hro : C.L.isRom r = false := by simp at hsl; exact hsl.2
    have hhas : ∀ k < w, S.D.has C.L r' (i' + k) = true := by
      intro k hk
      simpa using List.all_eq_true.mp (by simpa using hsrc) k (List.mem_range.mpr hk)
    have hb := C.L.bounded r
    have hb' := C.L.bounded r'
    have hd : C.L.addr r i + 32 * w < 2 ^ 32 := by simp only [Layout.addr] at *; omega
    have hd' : C.L.addr r' i' + 32 * w < 2 ^ 32 := by simp only [Layout.addr] at *; omega
    have hva := AExpr.stat_sound hI.2.2.1 env σ dst _ hst.1
    have hvs := AExpr.stat_sound hI.2.2.1 env σ src _ hst.2
    have ha := AOk.cons (hI.eok funs hae.1) (AOk.cons (hI.eok funs hae.2)
      (AOk.cons (EOk.lit funs V st (32 * w)) (AOk.nil funs V st)))
    rw [hva, hvs] at ha
    have hn : (BitVec.ofNat 256 (C.L.addr r i)).toNat = C.L.addr r i := toNat_ofNat_small (by omega)
    have hns : (BitVec.ofNat 256 (C.L.addr r' i')).toNat = C.L.addr r' i' :=
      toNat_ofNat_small (by omega)
    have hn' : (BitVec.ofNat 256 (32 * w)).toNat = 32 * w := toNat_ofNat_small (by omega)
    simp only [ACode.sem, ACode.emit]
    refine tt_write (r₀ := r) (i₀ := i) (w := w)
      (fun st1 => { touchMemory2 st1 (C.L.addr r i) (32 * w) (C.L.addr r' i') (32 * w) with
        memory := copyWithin st1.memory (C.L.addr r i) (C.L.addr r' i') (32 * w) })
      (fun m => copyWithin m (C.L.addr r i) (C.L.addr r' i') (32 * w))
      hI ha ?_ (fun _ => ⟨rfl, rfl, rfl⟩) ?_ ?_ ?_ ?_
      (fun m => MemKeep.of_words hw.1 (fun a' ha' => by
        simp only [copyWithin]; rw [ite_eq_right ha']))
      (fun ro h e => absurd e (Layout.not_rom hro ro h))
      (fun t h e => absurd e (Layout.not_tab hro t h)) fs
    · intro st1 _ r''
      rw [builtin_local rfl]
      show some _ = some r'' ↔ _
      rw [hn, hns, hn']
      exact ⟨fun h => (Option.some.inj h).symm, fun h => by subst h; rfl⟩
    · intro m a' ha'
      simp only [copyWithin]; rw [ite_eq_right ha']
    · intro m hm k hk'
      rw [Layout.addr_add, loadWord_copyWithin _ _ _ (32 * w) k (by omega), ← Layout.addr_add,
        hm.1 _ _ (hhas k hk')]
      simp only [Store.setM, true_and, Nat.le_add_right, ite_eq_left (show i + k < i + w by omega),
        Nat.add_sub_cancel_left]
    · intro q j hn''
      simp only [Store.setM]
      rw [ite_eq_right hn'']
    · rfl
  · exact absurd h fail_ne

/-- `revert(0, 0)`: exact rejection. -/
theorem sound_revert0 (W : World) (C : Ctx) : Sound1 W C .revert0 := by
  intro fs S R lo hi _ _ env funs V σ st ω hω _ _ _
  refine TT.lift hω ?_
  simp only [ACode.emit, ACode.sem, revertYul]
  refine TT.single (TT.exprBuiltin (AOk.cons (EOk.lit funs V st 0) (AOk.cons (EOk.lit funs V st 0)
    (AOk.nil funs V st))) (fun st1 => .halt { touchMemory st1 0 0 with halted := some (.revert,
        []) })
    ?_ fun st1 hs => ⟨⟨rfl, rfl⟩, fun a _ => congrFun hs.1 a⟩)
  intro st1 _ r'
  rw [builtin_local rfl]
  exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩

/-- `leave`: the leave exit, at the function scope. -/
theorem sound_leave (W : World) (C : Ctx) : Sound1 W C .leave := by
  intro fs S R lo hi h _ env funs V σ st ω hω _ _ hI
  refine TT.lift hω ?_
  rcases fs with _ | fns
  · exact absurd h fail_ne
  simp only [ACode.check] at h
  split at h
  · rename_i hs
    cases h
    simp only [ACode.emit, ACode.sem]
    refine TT.single (TT.leave ?_)
    have hl : V.length = S.ns.length := by rw [← hI.1, List.length_map]
    have hle : fns.length ≤ S.ns.length := by
      have := congrArg List.length hs; simp only [List.length_drop] at this; omega
    exact ⟨⟨rfl, rfl, _, rfl, rfl, (by show fns.length ≤ V.length; omega), Inv.exit hI hs⟩,
      MemKeep.refl _ _⟩
  · exact absurd h fail_ne

/-- `return(a, 0x20)` at the annotated slot: the run halts returning the slot's 32 bytes. The check
    accepts it only on a clean path, so the failure ghost is 0 (`Post` of `returned`). -/
theorem sound_ret (W : World) (C : Ctx) (a : AExpr) (r : RegionName) (i : Nat) :
    Sound1 W C (.ret a r i) := by
  intro fs S R lo hi h _ env funs V σ st ω hω _ _ hI
  refine TT.lift hω ?_
  simp only [ACode.check] at h
  split at h
  · exact absurd h fail_ne
  rename_i hcl
  split at h
  · rename_i hc
    cases h
    have hc' : a.ok C.L S = true ∧ a.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i)) ∧
        slotOk C.L r i = true ∧ S.D.has C.L r i = true := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc
    have hvi : i < (C.L.region r).words := by simpa [slotOk] using hc'.2.2.1
    have hlt := C.L.addr_lt hvi
    have hva := AExpr.stat_sound hI.2.2.1 env σ a _ hc'.2.1
    have ha := AOk.cons (hI.eok funs hc'.1) (AOk.cons (EOk.lit funs V st 32) (AOk.nil funs V st))
    rw [hva] at ha
    have hn : (BitVec.ofNat 256 (C.L.addr r i)).toNat = C.L.addr r i := toNat_ofNat_small (by omega)
    have hcl' : S.clean = true := by simpa using hcl
    simp only [ACode.sem, ACode.emit]
    refine TT.single (TT.exprBuiltin ha (fun st1 => .halt { touchMemory st1 (C.L.addr r i) 32 with
      halted := some (.ret, readBytes st1.memory (C.L.addr r i) 32) }) ?_ fun st1 hs => ?_)
    · intro st1 _ r'
      rw [builtin_local rfl]
      show some _ = some r' ↔ _
      rw [hn]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => by subst h; rfl⟩
    · refine ⟨⟨rfl, ?_, hI.2.2.2.2.2.2.1.1 hcl'⟩, fun a _ => congrFun hs.1 a⟩
      rw [← (hI.same hs).2.2.2.1.1 r i hc'.2.2.2, ← Bytes.readBytes_word]
  · exact absurd h fail_ne

/-! ### Lists -/

/-- The empty list. -/
theorem soundL_nil (W : World) (C : Ctx) : SoundL W C [] := by
  intro fs S k R lo hi h _ env funs V σ st ω hω _ _ hI
  cases h
  exact TT.nil ⟨⟨ω, hω, Keep.refl _ _ _, rfl, rfl, S, rfl, Nat.le_refl _, hI⟩, MemKeep.refl _ _⟩

/-- **Sequencing.** Reading guide: the first statement ends at some admissible oracle `ω1` that
    agrees with `ω` outside its sites `[lo, m)`; the rest, started at `ω1`, ends at some `ω2` that
    agrees with `ω1` outside `[m, hi)`. Then `ω2` agrees with `ω` outside `[lo, hi)`, and with `ω1`
    on `[lo, m)`, so (locality) the first statement means the same at `ω2`: the whole list's meaning
    at `ω2` is the one the run followed. -/
theorem soundL_cons (W : World) (C : Ctx) (x : ACode) (cs : List ACode) (h1 : Sound1 W C x)
    (h2 : SoundL W C cs) : SoundL W C (x :: cs) := by
  -- Strategy: `TT.append`. The first statement's post-condition at a normal end gives the next
  -- static state `S1`, the invariant there and the oracle `ω1`, which are the list hypothesis's
  -- premises; its other ends are the list's. Leave exits of the two parts are joined.
  intro fs S k R lo hi h hsite env funs V σ st ω hω hfs hF hI
  simp only [sitesL] at hsite
  split at hsite
  · cases hsite
  rename_i m hm
  have hlm := sites_mono C x hm
  have hmh := (sitesL_local C cs m hi hsite).1
  simp only [checkL] at h
  obtain ⟨R1, hR1, h⟩ := bindE_ok h
  have T1 := h1 fs S R1 lo m (atE_ok hR1) hm env funs V σ st ω hω hfs hF hI
  simp only [emitL]
  refine TT.append T1 ?_ ?_
  · -- normal end of the first statement
    intro V1 st1 ⟨⟨ω1, hω1, hk1, hp⟩, hm1⟩
    dsimp only at hp
    cases hs : x.sem C env ω1 V σ with
    | «leave» _ _ => rw [hs] at hp; exact absurd hp.1 (by decide)
    | reject => rw [hs] at hp; exact absurd hp.1 (by decide)
    | returned _ _ => rw [hs] at hp; exact absurd hp.1 (by decide)
    | next Vm σm =>
      rw [hs] at hp
      obtain ⟨_, rfl, S1, hS1, hn1, hI1⟩ := hp
      rw [hS1] at h
      obtain ⟨R2, hR2, h⟩ := bindE_ok h
      obtain ⟨lv, hlv, h⟩ := bindE_ok h
      cases h
      have hfs1 : FsOk fs S1 := fun fns hf => Nat.le_trans (hfs fns hf) hn1
      refine (h2 fs S1 (k + 1) R2 m hi hR2 hsite env funs _ σm st1 ω1 hω1 hfs1 hF hI1).conseq ?_
      intro V' st' o ⟨⟨ω2, hω2, hk2, hq⟩, hm2⟩
      refine ⟨⟨ω2, hω2, Keep.trans hk1 hk2 hlm hmh, ?_⟩, hm1.trans hm2⟩
      have hx2 : x.sem C env ω2 V σ = .next V1 σm := by
        rw [(sites_local C x lo m hm).2 ω2 ω1 (Keep.agree hk2) env V σ, hs]
      dsimp only at hq ⊢
      simp only [semL, hx2]
      simp only [Post] at hq ⊢
      split at hq
      · obtain ⟨h1', h2', S', h3, h4, h5⟩ := hq
        exact ⟨h1', h2', S', h3, Nat.le_trans hn1 h4, h5⟩
      · obtain ⟨h1', h2', S', h3, h4, h5, h6⟩ := hq
        rw [h3] at hlv
        obtain ⟨S'', rfl, hns, hinv⟩ := joinO_right hlv
        exact ⟨h1', h2', S'', rfl, hns ▸ h4, hns ▸ h5, by rw [hns]; exact hinv _ _ _ _ h6⟩
      · exact hq
      · exact hq
  · -- abnormal end of the first statement
    intro V1 st1 o ho ⟨⟨ω1, hω1, hk1, hp⟩, hm1⟩
    refine ⟨⟨ω1, hω1, hk1.widen (Nat.le_refl _) hmh, ?_⟩, hm1⟩
    dsimp only at hp ⊢
    simp only [semL]
    cases hs : x.sem C env ω1 V σ with
    | next _ _ => rw [hs] at hp; exact absurd hp.1 ho
    | reject => rw [hs] at hp; exact hp
    | returned _ _ => rw [hs] at hp; exact hp
    | «leave» Vm σm =>
      rw [hs] at hp
      obtain ⟨h1', h2', S', h3, h4, h5, h6⟩ := hp
      simp only [Post]
      cases hn : R1.nx with
      | none =>
          rw [hn] at h; cases h
          exact ⟨h1', h2', S', h3, h4, h5, h6⟩
      | some S1 =>
          rw [hn] at h
          obtain ⟨R2, _, h⟩ := bindE_ok h
          obtain ⟨lv, hlv, h⟩ := bindE_ok h
          cases h
          rw [h3] at hlv
          obtain ⟨S'', rfl, hns, hinv⟩ := joinO_left hlv
          exact ⟨h1', h2', S'', rfl, hns ▸ h4, hns ▸ h5, by rw [hns]; exact hinv _ _ _ _ h6⟩

/-! ### Blocks and `if` -/

/-- **A block** `{ b }` from state `S`: the body's check `Rb`, restricted at the exit, gives `R'`;
    every run ends as `blockRes` of the body's meaning says, at an admissible oracle that keeps `ω`
    outside the body's sites. *Used in:* `sound_block`, `sound_ifNZ`, the loop. -/
theorem block_tt (W : World) (C : Ctx) (b : List ACode) (hb : SoundL W C b)
    {fs : Option (List String)} {S : SState} {Rb R' : CRes} {lo hi : Nat}
    (hc : checkL C fs S 0 b = .ok Rb) (hsb : sitesL b lo = some hi)
    (hx : exitBlock S.ns Rb = .ok R') {env : ExecEnv}
    {funs : FunEnv (DG W.calls W.gas)} {V : Vars} {σ : Store} {st : EvmState} {ω : Oracle}
    (hω : W.Adm ω) (hfs : FsOk fs S) (hF : FunsOk C.F funs) (hI : Inv C.L env S σ V st) :
    TT funs V st (.stmt (.block (emitL b))) (fun V' st' o =>
      PostW W C.L env fs S.ns.length (fun ω' => blockRes V (semL C env ω' b V σ)) R' lo hi ω
        V' st' o ∧ MemKeep C.L st.memory st'.memory) := by
  -- Strategy: `TT.block`, the body's hypothesis in the pushed (empty) scope, then the four
  -- exits: normal (`exitTo_inv`), leave (`restore_drop`, with `FsOk`), reject, return.
  refine TT.block ?_
  rw [hoist_emitL]
  refine (hb fs S 0 Rb lo hi hc hsb env ([] :: funs) V σ st ω hω hfs hF.cons_nil hI).conseq ?_
  intro Vb stb o ⟨⟨ω', hω', hk, hq⟩, hm⟩
  refine ⟨⟨ω', hω', hk, ?_⟩, hm⟩
  dsimp only at hq ⊢
  have hV := hI.1
  simp only [Post] at hq
  cases hs : semL C env ω' b V σ with
  | next Vm σm =>
      rw [hs] at hq
      obtain ⟨rfl, rfl, S', hS', _, hI'⟩ := hq
      simp only [exitBlock, hS'] at hx
      cases he : exitTo S.ns S' with
      | error e => rw [he] at hx; cases hx
      | ok S'' =>
          rw [he] at hx; cases hx
          obtain ⟨hns, hinv⟩ := exitTo_inv he hV hI'
          exact ⟨rfl, rfl, S'', rfl, by rw [hns]; exact Nat.le_refl _, hinv⟩
  | «leave» Vm σm =>
      rw [hs] at hq
      obtain ⟨rfl, rfl, S', hS', hfs', hle, hI'⟩ := hq
      have hlv : R'.lv = Rb.lv := by
        simp only [exitBlock] at hx; split at hx
        · cases hx; rfl
        · cases h : exitTo S.ns _ with
          | error e => rw [h] at hx; cases hx
          | ok _ => rw [h] at hx; cases hx; rfl
      have hle2 : S'.ns.length ≤ V.length := by
        rw [← List.length_map (f := Prod.fst), hV]; exact hfs _ hfs'
      obtain ⟨h1, h2⟩ := restore_drop V Vb S'.ns.length hle hle2
      exact ⟨rfl, rfl, S', by rw [hlv, hS'], hfs', h1, by rw [h2]; exact hI'⟩
  | reject => rw [hs] at hq; exact hq
  | returned _ _ => rw [hs] at hq; exact hq

/-- `{ b }`. -/
theorem sound_block (W : World) (C : Ctx) (b : List ACode) (hb : SoundL W C b) :
    Sound1 W C (.block b) := by
  intro fs S R lo hi h hsite env funs V σ st ω hω hfs hF hI
  simp only [ACode.check] at h
  simp only [ACode.sites] at hsite
  obtain ⟨Rb, hRb, hx⟩ := bindE_ok h
  simp only [ACode.emit, ACode.sem]
  exact TT.single (block_tt W C b hb hRb hsite hx hω hfs hF hI)

/-- `if c { b }`: a statically known condition follows one branch; otherwise both are checked and
    the normal exits joined; the body starts at `bodyS` (clean if `c` is a flag expression) and the
    skip path at `skipS` (clean if `c` is `iszero` of one). -/
theorem sound_ifNZ (W : World) (C : Ctx) (ce : AExpr) (b : List ACode) (hb : SoundL W C b) :
    Sound1 W C (.ifNZ ce b) := by
  -- Strategy: `TT.cond` with the condition's exact value; the taken branch is `block_tt`; the
  -- skipped branch ends at `S` and the incoming oracle; when the condition is unknown both are
  -- weakened into the join.
  intro fs S R lo hi h hsite env funs V σ st ω hω hfs hF hI
  simp only [ACode.check] at h
  simp only [ACode.sites] at hsite
  split at h
  · exact absurd h fail_ne
  rename_i hok
  have hc : ce.ok C.L S = true := by simpa using hok
  simp only [ACode.emit, ACode.sem]
  refine TT.single (TT.cond (hI.eok funs hc) (fun hnz st1 hs => ?_) (fun hz st1 hs => ?_))
  · -- the body runs
    simp only [ne_eq, hnz, not_false_eq_true, ite_true]
    split at h
    · rename_i v hv
      have hval := AExpr.stat_sound hI.2.2.1 env σ ce v hv
      split at h
      · obtain ⟨Rb, hRb, hx⟩ := bindE_ok h
        have hx' : exitBlock (bodyS S ce).ns Rb = .ok R := by rw [bodyS_ns]; exact hx
        have hfs' : FsOk fs (bodyS S ce) := by intro f hf; rw [bodyS_ns]; exact hfs f hf
        have T := block_tt W C b hb hRb hsite hx' hω hfs' hF ((hI.same hs).enterIf hnz)
        rw [hs.1] at T
        rwa [bodyS_ns] at T
      · rename_i hv0; exact absurd (hval.trans (by simpa using hv0)) hnz
    · obtain ⟨Rb, hRb, h⟩ := bindE_ok h
      obtain ⟨Rb', hx, h⟩ := bindE_ok h
      obtain ⟨nx, hnx, h⟩ := bindE_ok h
      cases h
      have hx' : exitBlock (bodyS S ce).ns Rb = .ok Rb' := by rw [bodyS_ns]; exact hx
      have hfs' : FsOk fs (bodyS S ce) := by intro f hf; rw [bodyS_ns]; exact hfs f hf
      refine (block_tt W C b hb hRb hsite hx' hω hfs' hF ((hI.same hs).enterIf hnz)).conseq ?_
      intro V' st' o ⟨⟨ω', hω', hk, hq⟩, hm⟩
      refine ⟨⟨ω', hω', hk, ?_⟩, by rw [← hs.1]; exact hm⟩
      rw [bodyS_ns] at hq
      dsimp only at hq ⊢
      simp only [Post] at hq ⊢
      split at hq
      · obtain ⟨h1, h2, S', h3, h4, h5⟩ := hq
        rw [h3] at hnx
        obtain ⟨S'', rfl, hns, hinv⟩ := joinO_right hnx
        exact ⟨h1, h2, S'', rfl, hns ▸ h4, hinv _ _ _ _ h5⟩
      · exact hq
      · exact hq
      · exact hq
  · -- the body is skipped
    have hI1 := hI.same hs
    refine ⟨⟨ω, hω, Keep.refl _ _ _, ?_⟩, MemKeep.of_same hs⟩
    dsimp only
    simp only [ne_eq, hz, not_true_eq_false, ite_false]
    split at h
    · rename_i v hv
      have hval := AExpr.stat_sound hI.2.2.1 env σ ce v hv
      split at h
      · rename_i hv0; exact absurd (hval ▸ hz) (by simpa using hv0)
      · cases h
        exact ⟨rfl, rfl, skipS S ce, rfl, by rw [skipS_ns]; exact Nat.le_refl _, hI1.skipIf hz⟩
    · obtain ⟨Rb, _, h⟩ := bindE_ok h
      obtain ⟨Rb', _, h⟩ := bindE_ok h
      obtain ⟨nx, hnx, h⟩ := bindE_ok h
      cases h
      obtain ⟨S'', rfl, hns, hinv⟩ := joinO_left hnx
      exact ⟨rfl, rfl, S'', rfl, by rw [hns, skipS_ns]; exact Nat.le_refl _,
          hinv _ _ _ _ (hI1.skipIf hz)⟩

end Midfall.Proofs.Lowering
