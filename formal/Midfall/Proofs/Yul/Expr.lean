import Midfall.Ir.Check
import Midfall.Proofs.Yul.Run
import Midfall.Proofs.Yul.Memory
import Midfall.Proofs.Yul.Bytes

/-!
# Midfall.Proofs.Yul.Expr: a checked expression evaluates to its meaning

## Purpose
The one expression lemma of the lowering proofs: an expression that passes the check (`AExpr.ok`)
has, from every machine state the invariant describes, exactly one value, its meaning `AExpr.eval`,
at any call relation and gas oracle.

## Main definitions
None.

## Main statements
* `Op1.step`, `Op2.step`, `Op3.step`: the operators are local and step as their meaning.
* `romOk_apply`: an accepted read-only read gives its annotated value.
* `AExpr.eok`, `AExpr.aok`: a checked expression (list) evaluates to its meaning.

## Proof strategy
Structural induction on the expression; each constructor is `EOk.builtin` with the operator's step
lemma. The address of a `load` is the slot's because its static value is (`AExpr.stat_sound`), and
the memory word is the store's because the slot is meaningful (`DInv`). A `keccak256` hashes the
bytes of the meaningful words (`Bytes.readBytes_words`).

## Assumptions
None.

## References
SPEC §4, §5.6. Transcribed from prototype round 4a, `Proto/Code/Expr.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Yul
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir

/-- Unary operators are local and step as their meaning. -/
theorem Op1.step (o : Op1) (a : U256) (st : EvmState) :
    isLocal o.yul = true ∧ stepOp o.yul [a] st = some (.ok [o.eval a] st) := by
  cases o <;> exact ⟨rfl, rfl⟩

/-- Binary operators are local and step as their meaning. -/
theorem Op2.step (o : Op2) (a b : U256) (st : EvmState) :
    isLocal o.yul = true ∧ stepOp o.yul [a, b] st = some (.ok [o.eval a b] st) := by
  cases o <;> exact ⟨rfl, rfl⟩

/-- Ternary operators are local and step as their meaning. -/
theorem Op3.step (o : Op3) (a b n : U256) (st : EvmState) :
    isLocal o.yul = true ∧ stepOp o.yul [a, b, n] st = some (.ok [o.eval a b n] st) := by
  cases o <;> exact ⟨rfl, rfl⟩


/-- The chain-state reads are local and step as their meaning, read in the state's environment. -/
theorem ExtOp.step (o : ExtOp) (a : U256) (st : EvmState) :
    isLocal o.yul = true ∧ stepOp o.yul [a] st = some (.ok [o.eval st.env a] st) := by
  cases o <;> exact ⟨rfl, rfl⟩

/-- `RomOp.apply` only looks at the `o.len` leading bytes: it factors through
    `>>> 8 (32 - o.len)`. -/
theorem RomOp.apply_congr (o : RomOp) {x y : U256}
    (h : x >>> (8 * (32 - o.len)) = y >>> (8 * (32 - o.len))) : o.apply x = o.apply y := by
  cases o with
  | word => simpa [RomOp.apply, RomOp.len] using h
  | byte0 =>
      simp only [RomOp.apply, Op2.eval, RomOp.len] at h ⊢
      simp only [BitVec.toNat_ofNat, Nat.zero_mod]
      rw [show 248 - 8 * 0 = 8 * (32 - 1) by decide, h]
  | top k =>
      simp only [RomOp.apply, Op2.eval, RomOp.len] at h ⊢
      have hk : (BitVec.ofNat 256 (8 * (32 - k))).toNat = 8 * (32 - k) :=
        toNat_ofNat_small (by omega)
      rw [hk, h]

/-- **A checked read-only load reads the payload**: if `romOk` holds at address `p` for `o` under
    `DInv`, `o` applied to the word loaded at `p` is `w`. -/
theorem romOk_apply {L : Layout} {D : DSet} {σ : Store} {mem : Nat → UInt8} {p : U256}
    {o : RomOp} {w : Nat} {ro : Rom} (hD : DInv L D σ mem) (hro : L.rom = some ro)
    (h : romOk L D p o w = true) : o.apply (loadWord mem p.toNat) = BitVec.ofNat 256 w := by
  -- Strategy: leading byte `k < o.len` lies in word `(q + k) / 32` of the region (`q` the offset
  -- of `p`), one of the two words `romOk` checks; the read-only clause of `DInv` gives it as the
  -- payload's byte. `RomOp.apply_congr` then replaces the memory by the payload.
  simp only [romOk, hro, Rom.wordAt_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [← h5]
  apply RomOp.apply_congr
  have hw : wordFrom ro.bytes (p.toNat - (L.region ro.name).base) =
      loadWord (fun a => byteFrom ro.bytes a) (p.toNat - (L.region ro.name).base) := rfl
  rw [hw]
  refine Bytes.loadWord_shr_congr _ _ _ _ _ h0.2 (fun k hk => ?_)
  have hi : (p.toNat - (L.region ro.name).base + k) / 32 < (L.region ro.name).words := by omega
  have hd : D.has L ro.name ((p.toNat - (L.region ro.name).base + k) / 32) = true := by
    rcases (by omega : (p.toNat - (L.region ro.name).base + k) / 32 =
        (p.toNat - (L.region ro.name).base) / 32 ∨ (p.toNat - (L.region ro.name).base + k) / 32 =
        (p.toNat - (L.region ro.name).base + (o.len - 1)) / 32) with e | e <;> rw [e] <;>
      assumption
  have := hD.2.1 ro hro _ hi hd ((p.toNat - (L.region ro.name).base + k) % 32) (Nat.mod_lt _ (by
      omega))
  simp only [Layout.addr] at this
  rw [show (L.region ro.name).base + 32 * ((p.toNat - (L.region ro.name).base + k) / 32) +
      (p.toNat - (L.region ro.name).base + k) % 32 = p.toNat + k by omega,
    show 32 * ((p.toNat - (L.region ro.name).base + k) / 32) +
      (p.toNat - (L.region ro.name).base + k) % 32 = p.toNat - (L.region ro.name).base + k by
      omega] at this
  exact this

/-- **A checked table read reads the table**: if `tabOk` holds at address `p` under `DInv`, the
    word loaded at `p` is `w` (the operator is `mload` alone). -/
theorem tabOk_apply {L : Layout} {D : DSet} {σ : Store} {mem : Nat → UInt8} {p : U256}
    {o : RomOp} {w : Nat} (hD : DInv L D σ mem) (h : tabOk L D p o w = true) :
    o.apply (loadWord mem p.toNat) = BitVec.ofNat 256 w := by
  simp only [tabOk, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨rfl, t, ht, ⟨hp, hv⟩, hd⟩ := h
  rw [hp, hD.1 _ _ hd]
  exact hD.2.2 t ht _ _ hv hd

/-- The operator around a read-only load evaluates as its meaning. -/
theorem RomOp.eok {c : ExternalCalls} {g : ExternalGas} {funs : FunEnv (DG c g)}
    {V : List (String × U256)} {st0 : EvmState} (o : RomOp) {m : Expr EVM.Op} {x : U256}
    (hm : EOk funs V st0 m x) : EOk funs V st0 (o.wrap m) (o.apply x) := by
  cases o with
  | word => exact hm
  | byte0 =>
      refine EOk.builtin (AOk.cons (EOk.lit funs V st0 0) (AOk.cons hm (AOk.nil funs V st0)))
        (fun st hst => ⟨st, fun r' => ?_, hst⟩)
      rw [show EVM.Op.byte = Op2.yul .byte from rfl,
        builtin_local (Op2.step .byte (BitVec.ofNat 256 0) x st).1,
        (Op2.step .byte (BitVec.ofNat 256 0) x st).2]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
  | top k =>
      refine EOk.builtin (AOk.cons (EOk.lit funs V st0 _) (AOk.cons hm (AOk.nil funs V st0)))
        (fun st hst => ⟨st, fun r' => ?_, hst⟩)
      rw [show EVM.Op.shr = Op2.yul .shr from rfl,
        builtin_local (Op2.step .shr (BitVec.ofNat 256 (8 * (32 - k))) x st).1,
        (Op2.step .shr (BitVec.ofNat 256 (8 * (32 - k))) x st).2]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩

/-- With the variable itself in its own place, `toYulAt` is `toYul`. -/
theorem AExpr.toYulAt_var (h : String) (e : AExpr) : e.toYulAt h (.var h) = e.toYul := by
  induction e with
  | var x =>
      simp only [AExpr.toYulAt, AExpr.toYul]
      split
      · rename_i hx; rw [hx]
      · rfl
  | _ => simp_all [AExpr.toYulAt, AExpr.toYul]

/-- **One lemma for every expression, with an expression in the place of a variable.** Reading
    guide:
    * Statement: let `V` be the variables of the run and `V'` those of the meaning. If every name in
      scope, printed as itself or, for `h`, as the expression `ce`, evaluates to its value in `V'`,
      then a checked expression, printed with `ce` for `h`, evaluates to its meaning at `V'`, from
      every state `Same` as `st0`.
    * Hypotheses: `hns` as said; `hK` (the known values are true of `V'`, needed for the address of
      `load`); `hD` (memory holds `σ` on `D`, needed for the value of `load`).
    * Does not say: anything about an expression that fails `ok`.
    * Used in: `AExpr.eok` (`ce` the variable itself) and `sound_withCall` (`ce` a helper call). -/
theorem AExpr.eokAt {c : ExternalCalls} {g : ExternalGas} (L : Layout) (funs : FunEnv (DG c g))
    (S : SState) (h : String) (ce : Expr EVM.Op) (V V' : List (String × U256)) (σ : Store)
    (st0 : EvmState)
    (hns : ∀ x ∈ S.ns, EOk funs V st0 (if x = h then ce else .var x) ((look V' x).getD 0))
    (hK : KOk S.K V') (hD : DInv L S.D σ st0.memory) :
    ∀ e : AExpr, e.ok L S = true → EOk funs V st0 (e.toYulAt h ce) (e.eval st0.env V' σ) := by
  -- Strategy: induction on `e`; each built-in is `EOk.builtin` with its step lemma; the
  -- environment and memory of a state `Same` as `st0` are `st0`'s.
  intro e
  induction e with
  | lit c => intro _; exact EOk.lit funs V st0 c
  | var x =>
      intro hk
      exact hns x (by simpa [AExpr.ok] using hk)
  | load a r i iha =>
      intro hk
      simp only [AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨⟨ha, hs⟩, hv⟩, hd⟩ := hk
      have hvi : i < (L.region r).words := by simpa [slotOk] using hv
      have hlt := L.addr_lt hvi
      have hval := AExpr.stat_sound hK st0.env σ a _ hs
      have ea := iha ha
      rw [hval] at ea
      refine EOk.builtin (AOk.cons ea (AOk.nil funs V st0)) (fun st hst =>
        ⟨touchMemory st (BitVec.ofNat 256 (L.addr r i)).toNat 32, fun r' => ?_, ?_⟩)
      · rw [builtin_local rfl]
        show some _ = some r' ↔ _
        rw [toNat_ofNat_small (by omega), hst.1, hD.1 r i hd]
        exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
      · exact hst.trans (same_touch _ _ _)
  | cd a iha =>
      intro hk
      refine EOk.builtin (AOk.cons (iha hk) (AOk.nil funs V st0)) (fun st hst => ⟨st, fun r' => ?_,
          hst⟩)
      rw [builtin_local rfl]
      show some _ = some r' ↔ _
      rw [hst.2.1]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
  | rom o a w iha =>
      intro hk
      simp only [AExpr.ok, Bool.and_eq_true] at hk
      obtain ⟨ha, hr⟩ := hk
      split at hr
      · rename_i p hs
        have happ : o.apply (loadWord st0.memory p.toNat) = BitVec.ofNat 256 w := by
          rcases Bool.or_eq_true _ _ |>.mp hr with hr | hr
          · have hro : ∃ ro, L.rom = some ro := by
              revert hr; unfold romOk; split <;> simp_all
            obtain ⟨ro, hro⟩ := hro
            exact romOk_apply hD hro hr
          · exact tabOk_apply hD hr
        have hval := AExpr.stat_sound hK st0.env σ a _ hs
        have ea := iha ha
        rw [hval] at ea
        have em : EOk funs V st0 (.builtin .mload [a.toYulAt h ce]) (loadWord st0.memory p.toNat) :=
          EOk.builtin (AOk.cons ea (AOk.nil funs V st0)) (fun st hst =>
            ⟨touchMemory st p.toNat 32, fun r' => by
              rw [builtin_local rfl]
              show some _ = some r' ↔ _
              rw [hst.1]
              exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩,
              hst.trans (same_touch _ _ _)⟩)
        have e2 := RomOp.eok o em
        rw [happ] at e2
        exact e2
      · cases hr
  | ext o a iha =>
      intro hk
      refine EOk.builtin (AOk.cons (iha hk) (AOk.nil funs V st0)) (fun st hst => ⟨st, fun r' => ?_,
          hst⟩)
      rw [builtin_local (ExtOp.step o (a.eval st0.env V' σ) st).1,
        (ExtOp.step o (a.eval st0.env V' σ) st).2, hst.2.1]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
  | cdsize =>
      intro _
      refine EOk.builtin (AOk.nil funs V st0) (fun st hst => ⟨st, fun r' => ?_, hst⟩)
      rw [builtin_local rfl]
      show some _ = some r' ↔ _
      rw [hst.2.1]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
  | op1 o a iha =>
      intro hk
      refine EOk.builtin (AOk.cons (iha hk) (AOk.nil funs V st0)) (fun st hst => ⟨st, fun r' => ?_,
          hst⟩)
      rw [builtin_local (Op1.step o (a.eval st0.env V' σ) st).1,
          (Op1.step o (a.eval st0.env V' σ) st).2]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
  | op2 o a b iha ihb =>
      intro hk
      simp only [AExpr.ok, Bool.and_eq_true] at hk
      refine EOk.builtin (AOk.cons (iha hk.1) (AOk.cons (ihb hk.2) (AOk.nil funs V st0)))
        (fun st hst => ⟨st, fun r' => ?_, hst⟩)
      rw [builtin_local (Op2.step o (a.eval st0.env V' σ) (b.eval st0.env V' σ) st).1,
        (Op2.step o (a.eval st0.env V' σ) (b.eval st0.env V' σ) st).2]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
  | op3 o a b n iha ihb ihn =>
      intro hk
      simp only [AExpr.ok, Bool.and_eq_true] at hk
      refine EOk.builtin (AOk.cons (iha hk.1.1) (AOk.cons (ihb hk.1.2) (AOk.cons (ihn hk.2)
        (AOk.nil funs V st0)))) (fun st hst => ⟨st, fun r' => ?_, hst⟩)
      rw [builtin_local (Op3.step o (a.eval st0.env V' σ) (b.eval st0.env V' σ)
          (n.eval st0.env V' σ) st).1,
        (Op3.step o (a.eval st0.env V' σ) (b.eval st0.env V' σ) (n.eval st0.env V' σ) st).2]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
  | keccak a n r i w iha ihn =>
      intro hk
      simp only [AExpr.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range] at hk
      obtain ⟨⟨⟨⟨⟨ha, hn⟩, hsa⟩, hsn⟩, hw⟩, hd⟩ := hk
      have hb := L.bounded r
      have hva := AExpr.stat_sound hK st0.env σ a _ hsa
      have hvn := AExpr.stat_sound hK st0.env σ n _ hsn
      have ea := iha ha
      rw [hva] at ea
      have en := ihn hn
      rw [hvn] at en
      have h1 : (BitVec.ofNat 256 (L.addr r i)).toNat = L.addr r i :=
        toNat_ofNat_small (by simp only [Layout.addr] at *; omega)
      have h2 : (BitVec.ofNat 256 (32 * w)).toNat = 32 * w := toNat_ofNat_small (by omega)
      refine EOk.builtin (AOk.cons ea (AOk.cons en (AOk.nil funs V st0))) (fun st hst =>
        ⟨touchMemory st (BitVec.ofNat 256 (L.addr r i)).toNat (BitVec.ofNat 256 (32 * w)).toNat,
          fun r' => ?_, hst.trans (same_touch _ _ _)⟩)
      rw [builtin_local rfl]
      show some _ = some r' ↔ _
      rw [h1, h2, hst.1, hst.2.1, Bytes.readBytes_words _ _ (fun j => σ (.mem r (i + j))) w
        (fun j hj => by rw [← Layout.addr_add]; exact hD.1 r (i + j) (hd j hj))]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩

/-- **One lemma for every expression.** Reading guide:
    * Statement: for every call relation `c` and gas oracle `g`, a checked expression evaluates,
      from every state `Same` as `st0`, to exactly its meaning `e.eval st0.env V σ`.
    * Hypotheses: `hns` (every name in scope is bound, else `var` is stuck); `hK` (the known values
      are true, needed for the address of `load`); `hD` (memory holds `σ` on `D`, needed for the
      value of `load`).
    * Does not say: anything about an expression that fails `ok`.
    * Used in: every statement case of `Midfall.Proofs.Lowering.Sound`. -/
theorem AExpr.eok {c : ExternalCalls} {g : ExternalGas} (L : Layout) (funs : FunEnv (DG c g))
    (S : SState) (V : List (String × U256)) (σ : Store) (st0 : EvmState)
    (hns : ∀ x ∈ S.ns, ∃ v, look V x = some v) (hK : KOk S.K V)
    (hD : DInv L S.D σ st0.memory) :
    ∀ e : AExpr, e.ok L S = true → EOk funs V st0 e.toYul (e.eval st0.env V σ) := by
  intro e he
  have h := AExpr.eokAt L funs S "" (.var "") V V σ st0 (fun x hx => ?_) hK hD e he
  · rwa [AExpr.toYulAt_var] at h
  · obtain ⟨v, hv⟩ := hns x hx
    rw [hv]
    split
    · rename_i hx0; subst hx0; exact EOk.var funs st0 hv
    · exact EOk.var funs st0 hv

/-- An argument list of checked expressions has exactly the list of their meanings. -/
theorem AExpr.aok {c : ExternalCalls} {g : ExternalGas} (L : Layout) (funs : FunEnv (DG c g))
    (S : SState) (V : List (String × U256)) (σ : Store) (st0 : EvmState)
    (hns : ∀ x ∈ S.ns, ∃ v, look V x = some v) (hK : KOk S.K V)
    (hD : DInv L S.D σ st0.memory) :
    ∀ es : List AExpr, es.all (AExpr.ok L S) = true →
      AOk funs V st0 (es.map AExpr.toYul) (es.map (AExpr.eval st0.env V σ)) := by
  intro es
  induction es with
  | nil => intro _; exact AOk.nil funs V st0
  | cons e es ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact AOk.cons (AExpr.eok L funs S V σ st0 hns hK hD e h.1) (ih h.2)

end Midfall.Proofs.Yul
