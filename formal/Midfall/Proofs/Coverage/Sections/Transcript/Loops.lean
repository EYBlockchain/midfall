import Midfall.Ir.Blocks.Transcript
import Midfall.Proofs.Coverage.Sections.Transcript.State

/-!
# Midfall.Proofs.Coverage.Sections.Transcript.Loops: the loops of the transcript are accepted

## Purpose
Triples of the three loops of the transcript section, for every number of iterations: points,
scalars, public inputs; and of the read of a single point into a named slot. Layer: coverage
(SPEC §3, §11).

## Main definitions
* `trS L ns w p E`: the bound of the section: `w` words absorbed, the proof read up to `p`.
* `TrScope ns`: the names in scope while the proof is read.
* `frK`, `frBodyP`: the bound and the erased body of a loop over scalars.

## Main statements
* `g1_loop`: **the loop over points**; `g1_named`: one point into a named slot.
* `fr_loop`: **the loop over scalars**, with and without the copy into `data`.
* `inst_ok`: **the block of the public inputs.**

## Proof strategy
Each loop is `Acc1.cursorLow` with the canonical bound `trS` at iteration `j`; the body is a chain
of the rules of `State.lean`. Known values are compared by `kle`.

## Assumptions
`m.ok = true`; the helpers' signatures; that the runs fit their regions and the calldata positions
are words.

## Not covered
The meaning of the loops (`Midfall.Proofs.Algebra`).

## References
`Midfall/Ir/Blocks/Transcript/Reads.lean`, `Absorb.lean`; `docs/COVERAGE.md` §3. The same
loop in the slice's layout: `Midfall/Proofs/Coverage/Blocks/Transcript.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

variable {C : Ctx} {m : MainMap} {fs : Option (List String)}

/-- **The bound of the section**: `w` words absorbed, the proof read up to `p`, and the values `E`
    known besides the two cursors. -/
abbrev trS (L : Layout) (ns : List String) (w p : Nat) (E : List (String × U256)) : SState :=
  lb ns (("buf_len", BitVec.ofNat 256 (L.addr "tr" w)) :: ("proof_cptr", BitVec.ofNat 256 p) :: E)
    (trD L w)

/-- The names in scope while the proof is read. -/
structure TrScope (ns : List String) : Prop where
  /-- The cursor of the buffer is in scope. -/
  bl : "buf_len" ∈ ns
  /-- The cursor of the proof is in scope. -/
  pc : "proof_cptr" ∈ ns
  /-- The modulus is in scope. -/
  r : "r" ∈ ns
  /-- The flag of the deferred tests is in scope. -/
  su : "success" ∈ ns
  /-- Every name in scope is one of the block's outer names. -/
  all : ∀ x ∈ ns, x ∈ allNames

/-- A name that is not an outer name is free for a block's own variable. -/
theorem TrScope.fresh {ns : List String} (h : TrScope ns) {x : String} (hx : x ∉ allNames) :
    x ∉ ns := fun hh => hx (h.all x hh)

/-- Four words further, as the code computes it. -/
theorem addr_add4 (L : Layout) (r : RegionName) (i : Nat) :
    BitVec.ofNat 256 (L.addr r i) + BitVec.ofNat 256 0x80 =
      BitVec.ofNat 256 (L.addr r (i + 4)) := by
  rw [BitVec.ofNat_add_ofNat]; simp only [Layout.addr]; congr 1

/-- **One point is read** through the walk `wk`: absorbed, copied to `data[a …]`, and the walk and
    the proof's cursor move on. -/
theorem g1_read (h : IsMain C.L m) (hm : m.ok = true)
    (hF : C.F.lookup "common_uncompressed_g1" = some (g1PF 0).sig.2)
    {ns : List String} (hbl : "buf_len" ∈ ns) (hpc : "proof_cptr" ∈ ns)
    {E : List (String × U256)} {wk : String} {w p a : Nat} (hwk : wk ∈ ns)
    (hne : wk ≠ "buf_len" ∧ wk ≠ "proof_cptr" ∧ wk ≠ "vk")
    (hw : w + 4 ≤ (C.L.region "tr").words) (ha : a + 4 ≤ (C.L.region "data").words) :
    Acc C fs (trS C.L ns w p ((wk, BitVec.ofNat 256 (C.L.addr "data" a)) :: E))
      (g1BodyP wk "data" w a 0)
      (trS C.L ns (w + 4) (p + 128) ((wk, BitVec.ofNat 256 (C.L.addr "data" (a + 4))) :: E)) := by
  obtain ⟨n1, n2, n3⟩ := hne
  have e1 := addr_add4 C.L "data" a
  have e2 := Yul.bv_add p 0x80
  refine Acc.cons (g1_low h hm hF hbl (by simp [look_cons]) (by simp [AExpr.ok, hpc]) hw
    (K' := ("buf_len", BitVec.ofNat 256 (C.L.addr "tr" (w + 4))) ::
      ("proof_cptr", BitVec.ofNat 256 p) :: (wk, BitVec.ofNat 256 (C.L.addr "data" a)) :: E)
    (by kle)) ?_
  refine Acc.cons (copy_data h hm (by simp [AExpr.ok, hwk]) (by simp [AExpr.ok, hpc])
    (by simp [AExpr.stat, look_cons, n1.symm, n2.symm]) hw ha) ?_
  refine Acc.cons (Acc1.assign_low (K' := ("buf_len", BitVec.ofNat 256 (C.L.addr "tr" (w + 4))) ::
      ("proof_cptr", BitVec.ofNat 256 p) :: (wk, BitVec.ofNat 256 (C.L.addr "data" (a + 4))) :: E)
    (by simp [AExpr.ok, hwk]) hwk (h.varFree n3) ?_) ?_
  · rw [← e1]; kle
  refine Acc.cons (Acc1.assign_low (by simp [AExpr.ok, hpc]) hpc (h.varFree (by decide)) ?_)
    (Acc.nil (SLe.refl _ _))
  rw [← e2]; kle

open YulSemantics.SyntaxEq in
/-- **The loop over `n` points**, for every walk, count and start: the transcript grows by `4 n`
    words, the walk by `4 n` words of `data`, the proof's cursor by `128 n` bytes. -/
theorem g1_loop (h : IsMain C.L m) (hm : m.ok = true)
    (hF : C.F.lookup "common_uncompressed_g1" = some (g1PF 0).sig.2)
    {ns : List String} (hs : TrScope ns) {E : List (String × U256)} {wk : String}
    (n : Nat) {w p a : Nat} (hwk : wk ∈ ns) (hne : wk ≠ "buf_len" ∧ wk ≠ "proof_cptr" ∧ wk ≠ "vk")
    (hE : ∀ q ∈ E, q.1 ∈ ns) (hw : w + 4 * n ≤ (C.L.region "tr").words)
    (ha : a + 4 * n ≤ (C.L.region "data").words) (hp : p + 128 * n < 2 ^ 256) :
    Acc1 C fs (trS C.L ns w p ((wk, BitVec.ofNat 256 (C.L.addr "data" a)) :: E))
      (g1LoopP wk "data" n w a)
      (trS C.L ns (w + 4 * n) (p + 128 * n)
        ((wk, BitVec.ofNat 256 (C.L.addr "data" (a + 4 * n))) :: E)) := by
  have hen : "end" ∉ ns := hs.fresh (by decide)
  have hwe : wk ≠ "end" := fun hh => hen (hh ▸ hwk)
  obtain ⟨n1, n2, n3⟩ := hne
  let K : Nat → List (String × U256) := fun j =>
    ("buf_len", BitVec.ofNat 256 (C.L.addr "tr" (w + 4 * j))) ::
      ("proof_cptr", BitVec.ofNat 256 (p + 128 * j)) ::
      (wk, BitVec.ofNat 256 (C.L.addr "data" (a + 4 * j))) :: E
  have hKn : ∀ j, ∀ q ∈ K j, q.1 ∈ ns := by
    intro j q hq
    simp only [K, List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | hq
    exacts [hs.bl, hs.pc, hwk, hE q hq]
  refine Acc1.cursorLow "proof_cptr" "end" p 128 K (fun j => K (j + 1))
    (fun j => trD C.L (w + 4 * j)) _ _ (fun i => ?_) hs.pc hen (h.varFree (by decide)) hp
    (by decide) (fun j => by simp [K, look_cons]) (fun j => ⟨hKn j, hKn (j + 1)⟩)
    (fun j hj => ⟨[], ?_⟩) (fun j _ => Acc.nil (SLe.refl _ _))
  · have : emitL (g1BodyP wk "data" w a i) = emitL (g1BodyP wk "data" w a 0) := rfl
    simp [this, stmtsBeq_refl]
  · have := g1_read (fs := fs) h hm hF (ns := "end" :: ns)
      (E := ("end", BitVec.ofNat 256 (p + 128 * n)) :: E) (w := w + 4 * j) (p := p + 128 * j)
      (a := a + 4 * j) (List.mem_cons_of_mem _ hs.bl) (List.mem_cons_of_mem _ hs.pc)
      (List.mem_cons_of_mem _ hwk) ⟨n1, n2, n3⟩ (by omega) (by omega)
    refine Acc.weaken (Acc.strengthen this ⟨rfl, ?_, DLe.refl _ _, FLe.refl _⟩)
      ⟨rfl, ?_, DLe.refl _ _, FLe.refl _⟩
    · simp only [K]; kle
    · simp only [K, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]; kle

/-- **A single G1 read into a named slot** (`f_com`, `pi`). -/
theorem g1_named (h : IsMain C.L m) (hm : m.ok = true)
    (hF : C.F.lookup "common_uncompressed_g1" = some (g1PF 0).sig.2)
    {ns : List String} (hs : TrScope ns) {E : List (String × U256)} (pre : List Trivia)
    (cn : String) {w p a A : Nat} (hA : A = C.L.addr "data" a)
    (hw : w + 4 ≤ (C.L.region "tr").words) (ha : a + 4 ≤ (C.L.region "data").words) :
    Acc C fs (trS C.L ns w p E) (toACodeL (g1ReadPC pre [] (pn cn A) none "data" w a))
      (trS C.L ns (w + 4) (p + 128) E) := by
  have e2 := Yul.bv_add p 0x80
  show Acc C fs _ [.call false ["buf_len"] "common_uncompressed_g1" [av "buf_len",
    av "proof_cptr"] (g1I w), .copyCd (al A) "data" a (av "proof_cptr") 4,
    .assign "proof_cptr" (aadd (av "proof_cptr") (al 0x80))] _
  refine Acc.cons (g1_low h hm hF hs.bl (by simp [look_cons]) (by simp [AExpr.ok, hs.pc]) hw
    (K' := ("buf_len", BitVec.ofNat 256 (C.L.addr "tr" (w + 4))) ::
      ("proof_cptr", BitVec.ofNat 256 p) :: E) (by kle)) ?_
  refine Acc.cons (copy_data h hm rfl (by simp [AExpr.ok, hs.pc])
    (by simp [AExpr.stat, hA]) hw ha) ?_
  refine Acc.cons (Acc1.assign_low (by simp [AExpr.ok, hs.pc]) hs.pc (h.varFree (by decide)) ?_)
    (Acc.nil (SLe.refl _ _))
  rw [← e2]; kle

/-! ### Scalars -/

/-- A name out of scope has no known value. -/
theorem look_off {E : List (String × U256)} {ns : List String} (hE : ∀ q ∈ E, q.1 ∈ ns)
    {x : String} (hx : x ∉ ns) : look E x = none :=
  look_none_of_not_mem fun hh => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hh
    exact hx (hE q hq)

/-- The known values of a scalar loop at the head of iteration `j`. -/
def frK (L : Layout) (spill : Bool) (w p a : Nat) (E : List (String × U256)) (j : Nat) :
    List (String × U256) :=
  ("buf_len", BitVec.ofNat 256 (L.addr "tr" (w + j))) ::
    ("proof_cptr", BitVec.ofNat 256 (p + 32 * j)) ::
    ((if spill then [("eval_buf", BitVec.ofNat 256 (L.addr "data" (a + j)))] else []) ++ E)

/-- One scalar read, erased. -/
def frBodyP (spill : Bool) (ev : RegionName) (t e : Nat) : List ACode :=
  .letE "eval" (.cd (av "proof_cptr")) ::
  .guard (.op1 .iszero (.op2 .lt (av "eval") (av "r"))) ::
  ((if spill then [.store (av "eval_buf") ev e (av "eval"),
     .assign "eval_buf" (aadd (av "eval_buf") (al 0x20))] else []) ++
  [.call false ["buf_len"] "common_word" [av "buf_len", av "eval"] (cwI t),
   .assign "proof_cptr" (aadd (av "proof_cptr") (al 0x20))])

/-- A scalar loop, erased. -/
theorem frLoopPC_toACode (chk : List Trivia) (spill : Bool) (n t0 e0 : Nat) (ev : RegionName) :
    (frLoopPC chk spill n t0 e0 ev).toACode =
      .forN n [.letE "end" (aadd (av "proof_cptr") (al (32 * n)))]
        (.op2 .lt (av "proof_cptr") (av "end")) (fun _ => [])
        (fun j => frBodyP spill ev (t0 + j) (e0 + j)) := by
  cases spill <;> rfl

open YulSemantics.SyntaxEq in
/-- **The scalar loops**: the evaluations (range check, spill, absorb) and the `q_eval`s (no
    spill). -/
theorem fr_loop (h : IsMain C.L m) (hm : m.ok = true)
    (hF : C.F.lookup "common_word" = some (commonWordPF 0).sig.2)
    {ns : List String} (hbl : "buf_len" ∈ ns) (hpc : "proof_cptr" ∈ ns) (hr : "r" ∈ ns)
    (hen : "end" ∉ ns) (hev : "eval" ∉ ns) {E : List (String × U256)} (hE : ∀ q ∈ E, q.1 ∈ ns)
    (spill : Bool) (chk : List Trivia) (ev : RegionName) (n : Nat) {w p a : Nat}
    (hsp : spill = true → ev = "data" ∧ "eval_buf" ∈ ns ∧ a + n ≤ (C.L.region "data").words)
    (hw : w + n ≤ (C.L.region "tr").words) (hp : p + 32 * n < 2 ^ 256) :
    Acc1 C fs (lb ns (frK C.L spill w p a E 0) (trD C.L w))
      (frLoopPC chk spill n w a ev).toACode
      (lb ns (frK C.L spill w p a E n) (trD C.L (w + n))) := by
  have hlE := look_off hE hev
  have hKn : ∀ j, ∀ q ∈ frK C.L spill w p a E j, q.1 ∈ ns := by
    intro j q hq
    simp only [frK, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | rfl | hq | hq
    · exact hbl
    · exact hpc
    · cases spill
      · cases hq
      · simp only [ite_true, List.mem_singleton] at hq
        exact hq ▸ (hsp rfl).2.1
    · exact hE q hq
  rw [frLoopPC_toACode]
  refine Acc1.cursorLow "proof_cptr" "end" p 32 (frK C.L spill w p a E)
    (fun j => frK C.L spill w p a E (j + 1)) (fun j => trD C.L (w + j)) _ _ (fun i => ?_) hpc
    hen (h.varFree (by decide)) hp (by decide) (fun j => by simp [frK, look_cons])
    (fun j => ⟨hKn j, hKn (j + 1)⟩) (fun j hj => ⟨["eval"], ?_⟩)
    (fun j _ => Acc.nil (SLe.refl _ _))
  · have : emitL (frBodyP spill ev (w + i) (a + i)) = emitL (frBodyP spill ev w a) := by
      cases spill <;> rfl
    simp [this, stmtsBeq_refl]
  · have e2 := Yul.bv_add (p + 32 * j) 0x20
    simp only [frBodyP]
    refine Acc.cons (Acc1.letE_low (K' := ("end", BitVec.ofNat 256 (p + 32 * n)) ::
      frK C.L spill w p a E j) (by simp [AExpr.ok, hpc]) (by simp [hev]) (h.varFree (by decide))
      (KLe.kset_fresh _ (by cases spill <;> simp [frK, look_cons, hlE]))) ?_
    refine Acc.cons (guard_low (by simp [AExpr.ok, hr])
      (by cases spill <;> simp [AExpr.stat, frK, look_cons, hlE])) ?_
    refine Acc.append (T1 := lb ("eval" :: "end" :: ns) (("end", BitVec.ofNat 256 (p + 32 * n)) ::
      ("buf_len", BitVec.ofNat 256 (C.L.addr "tr" (w + j))) ::
      ("proof_cptr", BitVec.ofNat 256 (p + 32 * j)) ::
      ((if spill then [("eval_buf", BitVec.ofNat 256 (C.L.addr "data" (a + j + 1)))] else []) ++
        E)) (trD C.L (w + j))) ?_ ?_
    · cases spill with
      | false => exact Acc.nil (SLe.refl _ _)
      | true =>
          simp only [ite_true]
          obtain ⟨rfl, hsb, hsn⟩ := hsp rfl
          have e1 := addr_succ C.L "data" (a + j)
          refine Acc.cons (store_data h hm (by simp [AExpr.ok, hsb]) (by simp [AExpr.ok])
            (by simp [AExpr.stat, frK, look_cons]) (by omega) (by omega)) ?_
          refine Acc.cons (Acc1.assign_low (by simp [AExpr.ok, hsb]) (by simp [hsb])
            (h.varFree (by decide)) ?_) (Acc.nil (SLe.refl _ _))
          rw [← e1]; simp only [frK, ite_true, List.cons_append, List.nil_append]; kle
    · refine Acc.cons (cw_low h hm hF (by simp [hbl]) (by simp [look_cons]) (by simp [AExpr.ok])
        (by omega) (K' := ("end", BitVec.ofNat 256 (p + 32 * n)) ::
          ("buf_len", BitVec.ofNat 256 (C.L.addr "tr" (w + j + 1))) ::
          ("proof_cptr", BitVec.ofNat 256 (p + 32 * j)) ::
          ((if spill then [("eval_buf", BitVec.ofNat 256 (C.L.addr "data" (a + j + 1)))]
            else []) ++ E)) (by kle)) ?_
      refine Acc.cons (Acc1.assign_low (by simp [AExpr.ok, hpc]) (by simp [hpc])
        (h.varFree (by decide)) ?_) (Acc.nil (SLe.refl _ _))
      rw [show frK C.L spill w p a E (j + 1) =
        ("buf_len", BitVec.ofNat 256 (C.L.addr "tr" (w + j + 1))) ::
        ("proof_cptr", BitVec.ofNat 256 (p + 32 * j + 0x20)) ::
        ((if spill then [("eval_buf", BitVec.ofNat 256 (C.L.addr "data" (a + j + 1)))]
          else []) ++ E) from rfl, ← e2]
      kle

/-! ### The public inputs -/

open YulSemantics.SyntaxEq in
/-- **The block of the public inputs**: the count is absorbed, then `n` inputs, each tested below
    `r` in `success`; then `success` is tested. The transcript grows by `n + 1` words. -/
theorem inst_ok (h : IsMain C.L m) (hm : m.ok = true)
    (hF : C.F.lookup "common_word" = some (commonWordPF 0).sig.2)
    {ns : List String} (hbl : "buf_len" ∈ ns) (hsu : "success" ∈ ns) (hr : "r" ∈ ns)
    (hns : ∀ x ∈ ns, x ∈ allNames) (n : Nat) {w c : Nat}
    (hw : w + 1 + n ≤ (C.L.region "tr").words) (hp : c + 32 * n < 2 ^ 256) :
    Acc1 C fs (lb ns [("buf_len", BitVec.ofNat 256 (C.L.addr "tr" w)),
        ("r", BitVec.ofNat 256 frMod)] (trD C.L w))
      (instBlockP n c w)
      (lb ns [("buf_len", BitVec.ofNat 256 (C.L.addr "tr" (w + 1 + n))),
        ("r", BitVec.ofNat 256 frMod)] (trD C.L (w + 1 + n))) := by
  have hic : "instance_cptr" ∉ ns := fun hh => absurd (hns _ hh) (by decide)
  have hie : "instance_cptr_end" ∉ ns := fun hh => absurd (hns _ hh) (by decide)
  have hib : "inst_be" ∉ ns := fun hh => absurd (hns _ hh) (by decide)
  let K : Nat → Nat → List (String × U256) := fun j c =>
    [("instance_cptr", BitVec.ofNat 256 c),
      ("buf_len", BitVec.ofNat 256 (C.L.addr "tr" (w + 1 + j))), ("r", BitVec.ofNat 256 frMod)]
  have hKn : ∀ j c, ∀ q ∈ K j c, q.1 ∈ "instance_cptr" :: ns := by
    intro j c q hq
    simp only [K, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp [hbl, hr]
  refine Acc1.weaken (Acc1.block (T := lb ("instance_cptr" :: ns) (K n (c + 32 * n))
    (trD C.L (w + 1 + n))) ?_ (exitTo_cons (xs := ["instance_cptr"]) rfl)) ?_
  · refine Acc.cons (cw_low h hm hF hbl (by simp [look_cons]) rfl (by omega)
      (K' := [("buf_len", BitVec.ofNat 256 (C.L.addr "tr" (w + 1))),
        ("r", BitVec.ofNat 256 frMod)]) (by kle)) ?_
    refine Acc.cons (Acc1.letE_low (K' := K 0 (c + 32 * 0)) rfl hic (h.varFree (by decide))
      (by simp only [K]; kle)) ?_
    refine Acc.cons (Acc1.cursorLow "instance_cptr" "instance_cptr_end" c 32
      (fun j => K j (c + 32 * j)) (fun j => K (j + 1) (c + 32 * j))
      (fun j => trD C.L (w + 1 + j)) _ _ (fun i => ?_) List.mem_cons_self (by simp [hie])
      (h.varFree (by decide)) hp (by decide) (fun j => by simp [K, look_cons])
      (fun j => ⟨hKn _ _, hKn _ _⟩) (fun j hj => ⟨["inst_be"], ?_⟩) (fun j _ => ?_)) ?_
    · have e1 : emitL (instBodyP w i) = emitL (instBodyP w 0) := rfl
      have e2 : emitL (instPostP i) = emitL (instPostP 0) := rfl
      simp [e1, e2, stmtsBeq_refl]
    · refine Acc.cons (Acc1.letE_low (K' := ("instance_cptr_end", BitVec.ofNat 256 (c + 32 * n)) ::
        K j (c + 32 * j)) (by simp [AExpr.ok]) (by simp [hib]) (h.varFree (by decide))
        (KLe.kset_fresh _ (by simp [K, look_cons]))) ?_
      refine Acc.cons (Acc1.assign_low (K' := ("instance_cptr_end",
        BitVec.ofNat 256 (c + 32 * n)) :: K j (c + 32 * j)) (by simp [AExpr.ok, hsu, hr])
        (by simp [hsu]) (h.varFree (by decide)) (KLe.kset_fresh _ (by simp [K, look_cons]))) ?_
      exact Acc.cons (cw_low h hm hF (by simp [hbl]) (by simp [K, look_cons]) (by simp [AExpr.ok])
        (by omega) (by simp only [K, ← Nat.add_assoc]; kle)) (Acc.nil (SLe.refl _ _))
    · refine Acc.cons (Acc1.assign_low (by simp [AExpr.ok]) (by simp) (h.varFree (by decide)) ?_)
        (Acc.nil (SLe.refl _ _))
      simp only [K, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Yul.bv_add (c + 32 * j) 32]
      kle
    · exact Acc.cons (guard_low (by simp [AExpr.ok, hsu]) (by simp [AExpr.stat, K, look_cons]))
        (Acc.nil (SLe.refl _ _))
  · refine ⟨rfl, ?_, DLe.refl _ _, FLe.of_bot rfl rfl⟩
    intro y v hy
    rw [look_scopeK]
    simp only [K, look_cons, look_nil] at hy ⊢
    split at hy
    · next e => subst e; simpa [hbl] using hy
    · split at hy
      · next e => subst e; simpa [hr] using hy
      · cases hy

end Midfall.Proofs.Coverage
