import Proto.Call.Seq
import Proto.Call.CallBlock

/-!
# Proto.Call.CallRevert: the `staticcall` site that reverts at once

## Purpose
The second call pattern of the template, where a failed call reverts immediately instead of
clearing `success`. Same kernel shape as `Proto.Call.CallBlock`, to test that the leaf-lemma
method carries over. Layer: block library (kernels).

Emitted Yul, for the modexp site of the template (input 6 words at `p`, output 1 word at `p`,
address `0x05`):
```
if iszero(staticcall(gas(), 0x05, p, 0xc0, p, 0x20)) { revert(0, 0) }
if iszero(eq(returndatasize(), 0x20)) { revert(0, 0) }
```

## Main definitions
* `callRevertCode L c`, `callRevertSpec c`, `callRevertBlock c`.

  | read | written | scratch |
  | --- | --- | --- |
  | input words, output words | output words | none |

  Meaning, with `x = bytes(σ(in[..]))`: `q site addr x = none` rejects; `some out` with
  `|out| ≠ 32 nOut` (as words) rejects; otherwise output word `i := wordFrom(overlay(out, old), 32 i)`.

## Main statements
* `callRevert_holds`, `callRevert_holdsMF`: the two contracts.

## Proof strategy
As `CallBlock`: `wp_run`, then one of three leaf lemmas, each proved once for any answer `o`:
both guards pass (`cr_ok`), the length guard reverts (`cr_len`), the flag guard reverts
(`cr_flag`). The facts about the call itself (offsets, bytes sent, output region after an answer)
are `CallCtx.offsets`, `CallCtx.answer`, `CallCtx.answerMem` from `CallBlock`, shared by both
kernels. `wp_run` cannot decide the guards on the failed response, so each world has three leaves
per response, some of them impossible; the same lemmas close those, their hypotheses then being
contradictory.

## Assumptions
None.

## References
SPEC §5.3, §5.4; PLAN §5.6 (`Call` kernel). Earlier project:
`Midfall/LoweringV3/ScalarInvSummary.lean` `staticcallGuard_lit_contract`.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge Proto.WpTac

/-- **The emitter.** See the module header. -/
def callRevertCode (L : Layout) (c : CallSite) : Block Op :=
  [.cond (.builtin .iszero [.builtin .staticcall [.builtin .gas [], .lit (.number c.addr),
        .lit (.number (L.addr c.inR 0)), .lit (.number (32 * c.nIn)),
        .lit (.number (L.addr c.outR 0)), .lit (.number (32 * c.nOut))]])
     [.exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])],
   .cond (.builtin .iszero [.builtin .eq [.builtin .returndatasize [], .lit (.number (32 * c.nOut))]])
     [.exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])]]

/-- **The meaning** at the answers `q`: reject on failure or wrong length, else write the output. -/
def callRevertSem (c : CallSite) (q : Oracle) (σ : Store) : Result :=
  match q c.site (BitVec.ofNat 256 c.addr) (c.input σ) with
  | none => .reject
  | some out =>
      if BitVec.ofNat 256 out.length = BitVec.ofNat 256 (32 * c.nOut) then
        .next (σ.setRegion c.outR c.nOut (c.answerWord σ out))
      else .reject

/-- **Specification.** Table in the module header. -/
def callRevertSpec (c : CallSite) : CSpec where
  sig :=
    { reads := c.inSlots ++ c.outSlots
      writes := c.outSlots
      scratch := fun _ => []
      needs := fun L => decide (c.nIn ≤ (L.region c.inR).words) &&
        decide (c.nOut ≤ (L.region c.outR).words) && decide (c.addr < 2 ^ 256) }
  post_nil := rfl
  sem := fun q _ σ => callRevertSem c q σ
  frame := by
    intro q env σ σ' h x hx
    simp only [callRevertSem] at h
    split at h
    · cases h
    · split at h
      · cases h; exact Store.setRegion_other _ _ _ _ _ hx
      · cases h
  sites := [c.site]
  onlySites := by
    intro q q' h
    funext env σ
    simp only [callRevertSem, h c.site (List.mem_singleton_self _)]

/-- The two specs share their needs, so `CallCtx` is built the same way. -/
theorem CallCtx.ofRevert {L : Layout} {c : CallSite} {D : List Slot} {σ : Store}
    {V : List (String × U256)} {st : EvmState} (hn : (callRevertSpec c).sig.needs L = true)
    (hr : ∀ x ∈ (callRevertSpec c).sig.reads, x ∈ D) (hR : Rep L D σ V st) : CallCtx L c σ st := by
  simp only [callRevertSpec, Bool.and_eq_true, decide_eq_true_eq] at hn
  refine ⟨hn.1.1, hn.1.2, fun j hj => hR.mem _ _ (hr _ ?_), fun j hj => hR.mem _ _ (hr _ ?_), hR.live⟩
  · simp [callRevertSpec, CallSite.inSlots, hj]
  · simp [callRevertSpec, CallSite.outSlots, hj]

/-- The state after the call answered `o`, as `wp_run` leaves it. -/
abbrev afterCall (L : Layout) (c : CallSite) (st : EvmState) (o : Option (List UInt8)) : EvmState :=
  finishCall .staticcall st (responseOf o st)
    (BitVec.ofNat 256 (L.addr c.inR 0)).toNat (BitVec.ofNat 256 (32 * c.nIn)).toNat
    (BitVec.ofNat 256 (L.addr c.outR 0)).toNat (BitVec.ofNat 256 (32 * c.nOut)).toNat

/-- **Leaf: the flag guard reverts.** The flag was 0, so the call failed, and the meaning
    rejects. *Used in:* both contracts. -/
theorem cr_flag {L : Layout} {c : CallSite} {σ : Store} {st st'' : EvmState} (q : Oracle)
    (o : Option (List UInt8)) (h : CallCtx L c σ st)
    (ho : q c.site (BitVec.ofNat 256 c.addr)
      (readBytes st.memory (BitVec.toNat (BitVec.ofNat 256 (L.addr c.inR 0)))
        (BitVec.toNat (BitVec.ofNat 256 (32 * c.nIn)))) = o)
    (hf : b2w (decide ((responseOf o st).flag = 0)) ≠ 0) (hst : st''.halted = some (.revert, [])) :
    ∀ V', BlockPost L ((callRevertSpec c).at q) σ st V' st'' .halt := by
  intro V'
  cases o with
  | none =>
      simp only [BlockPost, CSpec.at, callRevertSpec, callRevertSem, h.answer q _ ho]
      exact ⟨trivial, hst⟩
  | some out => exact absurd (by rfl) hf

/-- **Leaf: the length guard reverts.** The call answered, with the wrong length (as words), and
    the meaning rejects; or the flag hypothesis is contradictory. *Used in:* both contracts. -/
theorem cr_len {L : Layout} {c : CallSite} {σ : Store} {st st'' : EvmState} (q : Oracle)
    (o : Option (List UInt8)) (h : CallCtx L c σ st)
    (ho : q c.site (BitVec.ofNat 256 c.addr)
      (readBytes st.memory (BitVec.toNat (BitVec.ofNat 256 (L.addr c.inR 0)))
        (BitVec.toNat (BitVec.ofNat 256 (32 * c.nIn)))) = o)
    (hf : b2w (decide ((responseOf o st).flag = 0)) = 0)
    (hl : b2w (decide (b2w (decide (BitVec.ofNat 256 (afterCall L c st o).returndata.length =
      BitVec.ofNat 256 (32 * c.nOut))) = 0)) ≠ 0)
    (hst : st''.halted = some (.revert, [])) :
    ∀ V', BlockPost L ((callRevertSpec c).at q) σ st V' st'' .halt := by
  intro V'
  cases o with
  | none => exact absurd hf (show ¬ b2w (decide ((0 : U256) = 0)) = 0 by decide)
  | some out =>
      have hne : ¬ BitVec.ofNat 256 out.length = BitVec.ofNat 256 (32 * c.nOut) := by
        intro he
        apply hl
        show b2w (decide (b2w (decide (BitVec.ofNat 256 out.length =
          BitVec.ofNat 256 (32 * c.nOut))) = 0)) = 0
        rw [decide_eq_true he]; rfl
      simp only [BlockPost, CSpec.at, callRevertSpec, callRevertSem, h.answer q _ ho, hne, ite_false]
      exact ⟨trivial, hst⟩

/-- **Leaf: both guards pass.** The call answered with the right length; the output region holds
    the answer, nothing else changed; the variables are untouched. The failure case `o = none` is
    contradictory (`hf`). *Used in:* both contracts. -/
theorem cr_ok {L : Layout} {c : CallSite} {σ : Store} {st : EvmState} (q : Oracle)
    (o : Option (List UInt8)) (h : CallCtx L c σ st)
    (ho : q c.site (BitVec.ofNat 256 c.addr)
      (readBytes st.memory (BitVec.toNat (BitVec.ofNat 256 (L.addr c.inR 0)))
        (BitVec.toNat (BitVec.ofNat 256 (32 * c.nIn)))) = o)
    (hf : b2w (decide ((responseOf o st).flag = 0)) = 0)
    (hl : b2w (decide (b2w (decide (BitVec.ofNat 256 (afterCall L c st o).returndata.length =
      BitVec.ofNat 256 (32 * c.nOut))) = 0)) = 0) :
    BlockPost L ((callRevertSpec c).at q) σ st
      [("r", σ (.var "r")), ("proof_cptr", σ (.var "proof_cptr")), ("success", σ (.var "success"))]
      (afterCall L c st o) .normal := by
  -- Strategy: (1) rule out `none`; (2) the length guard passing means the right length;
  -- (3) memory clauses from `CallCtx.answerMem`, as in `call_post`.
  cases o with
  | none => exact absurd hf (show ¬ b2w (decide ((0 : U256) = 0)) = 0 by decide)
  | some out =>
      -- Step 2.
      have hok : BitVec.ofNat 256 out.length = BitVec.ofNat 256 (32 * c.nOut) := by
        by_cases he : BitVec.ofNat 256 out.length = BitVec.ofNat 256 (32 * c.nOut)
        · exact he
        · exfalso; apply absurd hl
          show ¬ b2w (decide (b2w (decide (BitVec.ofNat 256 out.length =
            BitVec.ofNat 256 (32 * c.nOut))) = 0)) = 0
          rw [decide_eq_false he]; decide
      -- Step 3.
      obtain ⟨hw, hu⟩ := h.answerMem out
      obtain ⟨_, _, e3, e4⟩ := h.offsets
      simp only [afterCall, e3, e4]
      simp only [BlockPost, CSpec.at, callRevertSpec, callRevertSem, h.answer q _ ho, hok, ite_true]
      refine ⟨by trivial, h.live, ?_, ?_, ?_, ?_⟩
      · simp [finishCall, responseOf, touchMemory2, touchMemory]
      · simp [envOf, Γ, Store.setRegion]
      · intro r i hri
        simp only [CallSite.outSlots, List.mem_map, List.mem_range, Slot.mem.injEq] at hri
        obtain ⟨j, hj, rfl, rfl⟩ := hri
        simp only [finishCall, responseOf]
        rw [hw j hj]
        simp [Store.setRegion, hj]
      · intro a ha
        exact hu a (fun hin => ha (by
          simp only [Sig.footprint, List.append_nil]
          exact hin))

set_option wpLets false in
/-- **Ordinary contract of the reverting call site.** As `call_holds`.
    *Used in:* `callRevertBlock`. -/
theorem callRevert_holds (L : Layout) (c : CallSite) :
    (callRevertSpec c).Holds L (callRevertCode L c) := by
  -- Strategy: unpack; `wp_run`; three leaves, `cr_ok`, `cr_len`, `cr_flag`, at `o := P's answer`.
  intro P gf hn funs D σ V st hr _ hR
  have h := CallCtx.ofRevert hn hr hR
  obtain ⟨_, hV, _⟩ := hR
  subst hV
  refine (Triple.of_wp 20
    (Q := fun V' st' o => Hold (BlockPost L ((callRevertSpec c).at (Oracle.ordinary P)) σ st V' st' o))
    ?_).conseq (fun _ _ _ h => h.elim)
  simp only [envOf, Γ, List.map]
  wp_run
  · exact ⟨cr_ok _ _ h rfl (by assumption) (by assumption)⟩
  · exact ⟨cr_len _ _ h rfl (by assumption) (by assumption) rfl _⟩
  · exact ⟨cr_flag _ _ h rfl (by assumption) rfl _⟩

set_option wpLets false in
/-- **May-fail contract of the reverting call site.** As `call_holdsMF`; the failure response
    takes the choice "this site failed", `P`'s answer the choice "nothing failed".
    *Used in:* `callRevertBlock`. -/
theorem callRevert_holdsMF (L : Layout) (c : CallSite) :
    (callRevertSpec c).HoldsMF L (callRevertCode L c) := by
  -- Strategy: unpack; `wpSS_sound` at `Bmf`; `wp_run`; six leaves, three per response.
  intro P hn funs D σ V st hr _ hR V' st' o hrun
  have h := CallCtx.ofRevert hn hr hR
  obtain ⟨_, hV, _⟩ := hR
  subst hV
  refine (wpSS_sound (MF P) (Bmf P) (Cnone _) (Bmf_sound P) (Cnone_sound _) (n := 20)
    (Q := fun V' st' o => Hold (∃ ch : Site → Bool,
      BlockPost L ((callRevertSpec c).at (Oracle.chosen P ch)) σ st V' st' o)) ?_ V' st' o hrun).elim
  simp only [envOf, Γ, List.map]
  wp_run
  · exact ⟨⟨fun _ => true, cr_ok _ none h rfl (by assumption) (by assumption)⟩⟩
  · exact ⟨⟨fun _ => true, cr_len _ none h rfl (by assumption) (by assumption) rfl _⟩⟩
  · exact ⟨⟨fun _ => true, cr_flag _ none h rfl (by assumption) rfl _⟩⟩
  · exact ⟨⟨fun _ => false, cr_ok _ _ h rfl (by assumption) (by assumption)⟩⟩
  · exact ⟨⟨fun _ => false, cr_len _ _ h rfl (by assumption) (by assumption) rfl _⟩⟩
  · exact ⟨⟨fun _ => false, cr_flag _ _ h rfl (by assumption) rfl _⟩⟩

/-- **The reverting call site, certified.** Monotone: a failed site rejects. Absorbing: it never
    writes `success`. -/
def callRevertBlock (c : CallSite) : CBlock where
  code L := callRevertCode L c
  spec := callRevertSpec c
  holds L := callRevert_holds L c
  holdsMF L := callRevert_holdsMF L c
  mono P ch _ σ σ' h _ := by
    simp only [callRevertSpec, callRevertSem, Oracle.chosen, Oracle.ordinary] at h ⊢
    cases hch : ch c.site
    · simpa [hch] using h
    · simp [hch] at h
  absorb q env σ σ' hs h := by
    rw [(callRevertSpec c).frame q env σ σ' h (.var "success") (by simp [callRevertSpec, CallSite.outSlots])]
    exact hs

end Proto
