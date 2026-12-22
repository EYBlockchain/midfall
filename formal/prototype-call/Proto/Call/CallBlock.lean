import Proto.Call.Lift
import Proto.Blocks.Check

/-!
# Proto.Call.CallBlock: the `staticcall` site with deferred failure

## Purpose
The `Call` kernel of PLAN §5.6 in its deferred-failure form (SPEC §5.4): a precompile call whose
failure clears `success` instead of reverting. Its meaning is a total function on words, and one
proof per world establishes it: the ordinary contract (`Triple`, both directions) and the
may-fail contract (all runs, some choice of failing sites). Layer: block library (kernels).

Emitted Yul, for the pairing-batch site of the template (input 5 words at `batch_ptr`, output 4
words at `batch_ptr`, address `0x0c`):
```
if success {
    success := staticcall(gas(), 0x0c, batch_ptr, 0xa0, batch_ptr, 0x80)
    success := and(success, eq(returndatasize(), 0x80))
}
```
Here the input and output regions are parameters (they may be the same region, as above, or
disjoint), and the addresses are literals because the layout is fixed at generation time.

## Main definitions
* `CallSite`: the static data of a call: site, precompile address, input and output regions.
* `callCode L c`: the emitter.
* `callSpec c`: the specification. Slots and meaning:

  | read | written | scratch |
  | --- | --- | --- |
  | `success`, input words, output words | output words, `success` | none |

  With `x = bytes(σ(in[0..nIn)))` and `q` the answers by site:
  - `σ(success) = 0`: nothing changes;
  - `q site addr x = none` (failure): `success := 0`, the output words keep their value;
  - `q site addr x = some out`: output word `i := wordFrom(overlay(out, bytes(σ(out[..]))), 32 i)`
    (the first `min(|out|, 32 nOut)` bytes are `out`'s, the rest keep their old bytes), and
    `success := 1` iff `|out| = 32 nOut` (as words, i.e. modulo `2^256`).

## Main statements
* `call_holds`: the ordinary contract, for every precompile model and gas function.
* `call_holdsMF`: the may-fail contract.

## Proof strategy
Both: unpack `Rep`, make the variable environment the concrete list `envOf σ`, run `wp_run` (with
the functional transformer `BO` for the ordinary world, the demonic `Bmf` for the may-fail world),
and close every leaf with one of two lemmas proved once for both worlds: `call_skip` (`success`
was 0) and `call_post` (a call answered `o`, for any `o`). In the may-fail world `wp_run` produces
two `call_post` leaves (failure, `P`'s answer); each picks its choice of failing sites.

## Assumptions
None. No restriction on the precompile model: any answer length is covered exactly, by
`overlay`. The price: the output words must be meaningful before the call (they are in
`reads`), because when the answer is short the old bytes stay and the meaning must name them.

## References
SPEC §3.3, §5.3, §5.4; PLAN §5.6 (`Call` kernel). Template: the pairing-batch call in the
generated verifier (`success := staticcall(gas(), 0x0c, batch_ptr, 0xa0, batch_ptr, 0x80)`).
Earlier project: `Midfall/LoweringV3/ScalarInvSummary.lean` `staticcallGuard_lit_contract`
(stepped by hand through `Step`, about 90 lines for one fixed site).
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge Proto.WpTac

/-- The static data of a precompile call site. -/
structure CallSite where
  /-- The site identifier (SPEC §3.3 step 1). -/
  site : Site
  /-- The precompile address (`0x0c` for the G1 MSM of EIP-2537, `0x05` for modexp). -/
  addr : Nat
  /-- The region holding the input. -/
  inR : RegionName
  /-- The input length, in words. -/
  nIn : Nat
  /-- The region receiving the output. -/
  outR : RegionName
  /-- The expected output length, in words. -/
  nOut : Nat

/-- The words of the input region. -/
def CallSite.inSlots (c : CallSite) : List Slot := (List.range c.nIn).map (Slot.mem c.inR)
/-- The words of the output region. -/
def CallSite.outSlots (c : CallSite) : List Slot := (List.range c.nOut).map (Slot.mem c.outR)

/-- The bytes the precompile receives: the input words, big-endian, in order. -/
def CallSite.input (c : CallSite) (σ : Store) : List UInt8 :=
  Bytes.wordsBytes (fun j => σ (.mem c.inR j)) c.nIn

/-- Output word `i` after the answer `out`: `out` copied over the old bytes of the region. -/
def CallSite.answerWord (c : CallSite) (σ : Store) (out : List UInt8) (i : Nat) : U256 :=
  wordFrom (Bytes.overlay out (Bytes.wordsBytes (fun j => σ (.mem c.outR j)) c.nOut)) (32 * i)

/-- The word `success` takes after an answer: 1 iff its length is the expected one (as words). -/
def CallSite.lenOk (c : CallSite) (out : List UInt8) : U256 :=
  b2w (decide (BitVec.ofNat 256 out.length = BitVec.ofNat 256 (32 * c.nOut)))

/-- `σ` with words `0 … n-1` of region `r` set to `f 0, …, f (n-1)`. -/
def Store.setRegion (σ : Store) (r : RegionName) (n : Nat) (f : Nat → U256) : Store :=
  fun x => match x with
    | .mem r' i => if r' = r ∧ i < n then f i else σ x
    | .var _ => σ x

/-- **The meaning of a call site** (SPEC §5.4), at the answers `q`. Total on words. -/
def callSem (c : CallSite) (q : Oracle) (σ : Store) : Result :=
  if σ (.var "success") = 0 then .next σ
  else
    match q c.site (BitVec.ofNat 256 c.addr) (c.input σ) with
    | none => .next (σ.set (.var "success") 0)
    | some out =>
        .next ((σ.setRegion c.outR c.nOut (c.answerWord σ out)).set (.var "success") (c.lenOk out))

/-- **The emitter.** See the module header for the text it prints. -/
def callCode (L : Layout) (c : CallSite) : Block Op :=
  [.cond (.var "success")
    [.assign ["success"] (.builtin .staticcall [.builtin .gas [], .lit (.number c.addr),
        .lit (.number (L.addr c.inR 0)), .lit (.number (32 * c.nIn)),
        .lit (.number (L.addr c.outR 0)), .lit (.number (32 * c.nOut))]),
     .assign ["success"] (.builtin .and [.var "success",
        .builtin .eq [.builtin .returndatasize [], .lit (.number (32 * c.nOut))]])]]

/-- A slot outside the region is not changed by `setRegion`. -/
theorem Store.setRegion_other (σ : Store) (r : RegionName) (n : Nat) (f : Nat → U256) (x : Slot)
    (hx : x ∉ (List.range n).map (Slot.mem r)) : σ.setRegion r n f x = σ x := by
  cases x with
  | var _ => rfl
  | mem r' i =>
      simp only [Store.setRegion]
      rw [ite_eq_right_iff]
      rintro ⟨rfl, hi⟩
      exact absurd (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) hx

/-- **Specification of the call site.** Table and meaning in the module header. Needs: the
    regions are long enough, and the address fits in a word. -/
def callSpec (c : CallSite) : CSpec where
  sig :=
    { reads := .var "success" :: c.inSlots ++ c.outSlots
      writes := c.outSlots ++ [.var "success"]
      scratch := fun _ => []
      needs := fun L => decide (c.nIn ≤ (L.region c.inR).words) &&
        decide (c.nOut ≤ (L.region c.outR).words) && decide (c.addr < 2 ^ 256) }
  post_nil := rfl
  sem := fun q _ σ => callSem c q σ
  frame := by
    intro q env σ σ' h x hx
    simp only [List.mem_append, List.mem_singleton, not_or] at hx
    simp only [callSem] at h
    split at h
    · cases h; rfl
    · split at h <;> cases h
      · simp [Store.set, hx.2]
      · simp only [Store.set, hx.2, ite_false]
        exact Store.setRegion_other _ _ _ _ _ hx.1
  sites := [c.site]
  onlySites := by
    intro q q' h
    funext env σ
    simp only [callSem, h c.site (List.mem_singleton_self _)]

/-! ### The two leaves, proved once for both worlds -/

/-- The dialect's literal value, in every Bridge dialect. -/
theorem litNumB {c : ExternalCalls} {g : ExternalGas} (n : Nat) :
    (Bridge.Dialect c g).litValue (.number n) = BitVec.ofNat 256 n := rfl

/-- `1 &&& b = b` on Boolean words. -/
theorem one_and_b2w (b : Bool) : (1 : U256) &&& b2w b = b2w b := by cases b <;> decide

/-- Copying empty return data leaves memory unchanged. -/
theorem copyReturn_nil (mem : Nat → UInt8) (p n : Nat) : copyReturn mem p n [] = mem := by
  funext a; unfold copyReturn; rw [ite_eq_right (by intro h; simp at h; omega)]

/-- The facts every leaf needs, unpacked from the hypotheses of `Holds`: the layout bounds, and
    `Rep` on the input and output words. -/
structure CallCtx (L : Layout) (c : CallSite) (σ : Store) (st : EvmState) : Prop where
  /-- The input region is long enough. -/
  hin : c.nIn ≤ (L.region c.inR).words
  /-- The output region is long enough. -/
  hout : c.nOut ≤ (L.region c.outR).words
  /-- Memory holds the input words. -/
  memIn : ∀ j, j < c.nIn → loadWord st.memory (L.addr c.inR j) = σ (.mem c.inR j)
  /-- Memory holds the output words. -/
  memOut : ∀ j, j < c.nOut → loadWord st.memory (L.addr c.outR j) = σ (.mem c.outR j)
  /-- The machine has not halted. -/
  live : st.halted = none

/-- Build `CallCtx` from the hypotheses of `Holds`. *Used in:* `call_holds`, `call_holdsMF`. -/
theorem CallCtx.of {L : Layout} {c : CallSite} {D : List Slot} {σ : Store} {V : List (String × U256)}
    {st : EvmState} (hn : (callSpec c).sig.needs L = true)
    (hr : ∀ x ∈ (callSpec c).sig.reads, x ∈ D) (hR : Rep L D σ V st) : CallCtx L c σ st := by
  simp only [callSpec, Bool.and_eq_true, decide_eq_true_eq] at hn
  refine ⟨hn.1.1, hn.1.2, fun j hj => hR.mem _ _ (hr _ ?_), fun j hj => hR.mem _ _ (hr _ ?_), hR.live⟩
  · simp [callSpec, CallSite.inSlots, hj]
  · simp [callSpec, CallSite.outSlots, hj]

/-- **Leaf 1: `success` was 0.** The run ends where it started and the meaning changes nothing.
    *Used in:* the first leaf of both block lemmas. -/
theorem call_skip {L : Layout} {c : CallSite} {σ : Store} {st : EvmState} (q : Oracle)
    (h : CallCtx L c σ st) (hs : σ (.var "success") = 0) :
    BlockPost L ((callSpec c).at q) σ st (envOf σ) st .normal := by
  simp only [BlockPost, CSpec.at, callSpec, callSem, hs, ite_true]
  refine ⟨by trivial, h.live, by trivial, by trivial, ?_, fun _ _ => rfl⟩
  intro r i hri
  simp only [CallSite.outSlots, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    Slot.mem.injEq, reduceCtorEq, or_false] at hri
  obtain ⟨j, hj, rfl, rfl⟩ := hri
  exact h.memOut j hj

/-- The four literal offsets of the call survive `toNat ∘ ofNat`: they are below `2^32`. -/
theorem CallCtx.offsets {L : Layout} {c : CallSite} {σ : Store} {st : EvmState}
    (h : CallCtx L c σ st) :
    (BitVec.ofNat 256 (L.addr c.inR 0)).toNat = L.addr c.inR 0 ∧
    (BitVec.ofNat 256 (32 * c.nIn)).toNat = 32 * c.nIn ∧
    (BitVec.ofNat 256 (L.addr c.outR 0)).toNat = L.addr c.outR 0 ∧
    (BitVec.ofNat 256 (32 * c.nOut)).toNat = 32 * c.nOut := by
  have hbi := L.bounded c.inR
  have hbo := L.bounded c.outR
  have := h.hin
  have := h.hout
  refine ⟨toNat_ofNat_small ?_, toNat_ofNat_small ?_, toNat_ofNat_small ?_, toNat_ofNat_small ?_⟩
  all_goals simp [Layout.addr]; omega

/-- **The bytes sent are the input words' bytes**, so the oracle's answer on the bytes the code
    sends is its answer on `c.input σ`. *Used in:* every call leaf. -/
theorem CallCtx.answer {L : Layout} {c : CallSite} {σ : Store} {st : EvmState}
    (h : CallCtx L c σ st) (q : Oracle) (o : Option (List UInt8))
    (ho : q c.site (BitVec.ofNat 256 c.addr)
      (readBytes st.memory (BitVec.ofNat 256 (L.addr c.inR 0)).toNat
        (BitVec.ofNat 256 (32 * c.nIn)).toNat) = o) :
    q c.site (BitVec.ofNat 256 c.addr) (c.input σ) = o := by
  rw [h.offsets.1, h.offsets.2.1,
    Bytes.readBytes_words _ _ (fun j => σ (.mem c.inR j)) c.nIn
      (fun j hj => by rw [← h.memIn j hj]; simp [Layout.addr])] at ho
  exact ho

/-- **The output region after an answer** (both call kernels): word `i` is `c.answerWord σ out i`,
    and no byte outside the output words changed. *Used in:* `call_post`, `cr_ok`. -/
theorem CallCtx.answerMem {L : Layout} {c : CallSite} {σ : Store} {st : EvmState}
    (h : CallCtx L c σ st) (out : List UInt8) :
    (∀ i, i < c.nOut → loadWord (copyReturn st.memory (L.addr c.outR 0) (32 * c.nOut) out)
        (L.addr c.outR i) = c.answerWord σ out i) ∧
    Unchanged (c.outSlots.filterMap (Slot.bytes L)) st.memory
      (copyReturn st.memory (L.addr c.outR 0) (32 * c.nOut) out) := by
  -- Strategy: words by `loadWord_copyReturn`; frame by `copyReturn_outside`, with the word of
  -- the region containing an address `a` found as `(a - base) / 32`.
  have hout : ∀ j, j < c.nOut → loadWord st.memory (L.addr c.outR 0 + 32 * j) = σ (.mem c.outR j) :=
    fun j hj => by rw [← h.memOut j hj]; simp [Layout.addr]
  refine ⟨fun i hi => ?_, fun a ha => ?_⟩
  · rw [show L.addr c.outR i = L.addr c.outR 0 + 32 * i by simp [Layout.addr],
      Bytes.loadWord_copyReturn st.memory _ c.nOut (fun j => σ (.mem c.outR j)) out hout i hi]
    rfl
  · refine Bytes.copyReturn_outside _ _ _ _ _ (fun ⟨h1, h2⟩ => ha ?_)
    refine ⟨(L.addr c.outR ((a - L.addr c.outR 0) / 32), 32), ?_, ?_⟩
    · simp only [List.mem_filterMap]
      refine ⟨.mem c.outR ((a - L.addr c.outR 0) / 32), ?_, rfl⟩
      simp only [CallSite.outSlots, List.mem_map, List.mem_range]
      exact ⟨_, by omega, rfl⟩
    · simp only [Layout.addr] at h1 h2 ⊢; omega

/-- **Leaf 2: the call answered `o`.** Whatever `o` is (a failure, or any output), the state the
    code reaches after `staticcall` and the length check is the one the meaning describes, at
    every oracle `q` that answers `o` at this site and input.
    * Hypothesis `ho`: the oracle answers `o` on the bytes the code actually sends
      (`CallCtx.answer` turns them into `c.input σ`).
    * Hypothesis `hs`: `success` was not 0, so the call ran.
    * Statement form: offsets appear as `(BitVec.ofNat 256 n).toNat`, exactly as `wp_run`
      leaves them, so that the leaves close by `exact`.
    * Used in: the call leaves of `call_holds` (once) and `call_holdsMF` (twice). -/
theorem call_post {L : Layout} {c : CallSite} {σ : Store} {st : EvmState} (q : Oracle)
    (o : Option (List UInt8)) (h : CallCtx L c σ st) (hs : σ (.var "success") ≠ 0)
    (ho : q c.site (BitVec.ofNat 256 c.addr)
      (readBytes st.memory (BitVec.ofNat 256 (L.addr c.inR 0)).toNat
        (BitVec.ofNat 256 (32 * c.nIn)).toNat) = o) :
    BlockPost L ((callSpec c).at q) σ st
      [("r", σ (.var "r")), ("proof_cptr", σ (.var "proof_cptr")),
       ("success", (responseOf o st).flag &&&
          b2w (decide (BitVec.ofNat 256 (responseOf o st).returndata.length =
            BitVec.ofNat 256 (32 * c.nOut))))]
      (finishCall .staticcall st (responseOf o st)
        (BitVec.ofNat 256 (L.addr c.inR 0)).toNat (BitVec.ofNat 256 (32 * c.nIn)).toNat
        (BitVec.ofNat 256 (L.addr c.outR 0)).toNat (BitVec.ofNat 256 (32 * c.nOut)).toNat)
      .normal := by
  -- Strategy: (1) the meaning's match is on `o` (`CallCtx.answer`); (2) on failure memory is
  -- unchanged and `success` is 0; (3) on an answer the output words and the frame are
  -- `CallCtx.answerMem`, and `success` is `1 &&& lenOk`.
  -- Step 1.
  have ho' := h.answer q o ho
  obtain ⟨_, _, e3, e4⟩ := h.offsets
  rw [e3, e4]
  simp only [BlockPost, CSpec.at, callSpec, callSem, hs, ite_false, ho']
  cases o with
  | none =>
      -- Step 2.
      refine ⟨by trivial, h.live, by trivial, ?_, ?_, ?_⟩
      · simp [envOf, Γ, Store.set, responseOf, failedResponse, CallResponse.flag]
      · intro r i hri
        simp only [CallSite.outSlots, List.mem_append, List.mem_map, List.mem_range,
          List.mem_singleton, Slot.mem.injEq, reduceCtorEq, or_false] at hri
        obtain ⟨j, hj, rfl, rfl⟩ := hri
        simp [finishCall, responseOf, failedResponse, copyReturn_nil, Store.set, h.memOut j hj]
      · intro a _
        simp [finishCall, responseOf, failedResponse, copyReturn_nil]
  | some out =>
      -- Step 3.
      obtain ⟨hw, hu⟩ := h.answerMem out
      refine ⟨by trivial, h.live, ?_, ?_, ?_, ?_⟩
      · simp [finishCall, responseOf, touchMemory2, touchMemory]
      · rw [show (responseOf (some out) st).flag = 1 from rfl, one_and_b2w,
          show (responseOf (some out) st).returndata = out from rfl]
        simp [envOf, Γ, Store.set, Store.setRegion, CallSite.lenOk]
      · intro r i hri
        simp only [CallSite.outSlots, List.mem_append, List.mem_map, List.mem_range,
          List.mem_singleton, Slot.mem.injEq, reduceCtorEq, or_false] at hri
        obtain ⟨j, hj, rfl, rfl⟩ := hri
        simp only [finishCall, responseOf]
        rw [hw j hj]
        simp [Store.set, Store.setRegion, hj]
      · intro a ha
        exact hu a (fun hin => ha (by
          simp only [Sig.footprint, List.filterMap_append, List.filterMap_cons,
            Slot.bytes, List.filterMap_nil, List.append_nil]
          exact hin))

/-! ### The two contracts -/

set_option wpLets false in
/-- **Ordinary contract of the call site.** For every precompile model `P` and gas function, the
    code meets the meaning at `Oracle.ordinary P`, both directions.
    * Hypotheses: those of `HoldsAt`. `success`, the input words and the output words must be
      meaningful (`reads`).
    * Does not say: anything when `needs` fails (a region too short for the literal sizes).
    * Used in: the toy program (`Proto.Call.Toy`), through `CBlock`. -/
theorem call_holds (L : Layout) (c : CallSite) : (callSpec c).Holds L (callCode L c) := by
  -- Strategy: (1) unpack; (2) `wp_run` under the functional transformer; (3) two leaves:
  -- `call_skip`, and `call_post` at `o := P addr bytes`.
  -- Step 1.
  intro P gf hn funs D σ V st hr _ hR
  have h := CallCtx.of hn hr hR
  obtain ⟨_, hV, _⟩ := hR
  subst hV
  refine (Triple.of_wp 20
    (Q := fun V' st' o => Hold (BlockPost L ((callSpec c).at (Oracle.ordinary P)) σ st V' st' o))
    ?_).conseq (fun _ _ _ h => h.elim)
  simp only [envOf, Γ, List.map]
  -- Step 2.
  wp_run
  -- Step 3.
  · exact ⟨call_skip _ h (by assumption)⟩
  · exact ⟨call_post _ _ h (by assumption) rfl⟩

set_option wpLets false in
/-- **May-fail contract of the call site.** For every precompile model `P`, every run of the code
    in the may-fail world ends as the meaning says for some choice of failing sites: the site
    failed (`success := 0`, output kept) or it answered as `P`.
    * Hypotheses: those of `HoldsMF`, the same as the ordinary contract's.
    * Does not say: that a run exists.
    * Used in: the toy program, through `CBlock`. -/
theorem call_holdsMF (L : Layout) (c : CallSite) : (callSpec c).HoldsMF L (callCode L c) := by
  -- Strategy: (1) unpack; (2) `wpSS_sound` at the demonic `Bmf`, then `wp_run`; it splits the
  -- `staticcall` into its two permitted responses; (3) three leaves: `call_skip` (any choice),
  -- `call_post` at `none` (choice: the site fails), at `P`'s answer (choice: nothing fails).
  -- Step 1.
  intro P hn funs D σ V st hr _ hR V' st' o hrun
  have h := CallCtx.of hn hr hR
  obtain ⟨_, hV, _⟩ := hR
  subst hV
  -- Step 2.
  refine (wpSS_sound (MF P) (Bmf P) (Cnone _) (Bmf_sound P) (Cnone_sound _) (n := 20)
    (Q := fun V' st' o => Hold (∃ ch : Site → Bool,
      BlockPost L ((callSpec c).at (Oracle.chosen P ch)) σ st V' st' o)) ?_ V' st' o hrun).elim
  simp only [envOf, Γ, List.map]
  wp_run
  -- Step 3.
  · exact ⟨⟨fun _ => false, call_skip _ h (by assumption)⟩⟩
  · exact ⟨⟨fun _ => true, call_post _ none h (by assumption) rfl⟩⟩
  · exact ⟨⟨fun _ => false, call_post _ _ h (by assumption) rfl⟩⟩

end Proto
