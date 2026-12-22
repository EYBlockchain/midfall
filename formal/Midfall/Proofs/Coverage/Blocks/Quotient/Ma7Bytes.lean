import Midfall.Proofs.Coverage.Blocks.Quotient.Record

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.Ma7Bytes: the bytes of a `modarith7` in the payload

## Purpose
The facts about the payload that `modarith7` (template 888–1045) needs: which bytes of the payload
are which field of which record of which group.

## Main definitions
* `Ma7At`: a well-formed `modarith7` placed in the program at abstract state `a`.

## Main statements
* `ma7_counts`: the header's five counts.
* `Ma7At.byte`: byte `t` of record `b` of a group; `lin_rec`, `row_head`, `row_rec`, `mem_rec`,
  `prod_byte`: its instances, one per group.

## Proof strategy
Byte positions are split with `byteFrom_append_left/right`. A group is one factor
`L.flatMap f` of the encoding, so one lemma about `X ++ (L.flatMap f ++ R)` serves the four groups.

## Assumptions
The tail has at least one word (`Qvm.wf`), the groups' records have their fixed sizes (`MA7.ok`).

## References
`Instr.lean` (`MA7.encode`), `Midfall/Ir/Blocks/Quotient/Modarith7.lean` (`MA7.kLin` and the other
offsets).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient

/-- A byte of the encoding after the opcode is a byte of the operands. -/
theorem ma7_byte_succ (m : MA7) (t : Nat) :
    byteFrom (QInstr.modarith7 m).encode (t + 1) = byteFrom m.encode t := by
  simp [QInstr.encode, byteFrom]

/-- **The header's first bytes**: the flags, the condition pointer's two bytes, the seed. -/
theorem ma7_head_bytes (m : MA7) :
    byteFrom (QInstr.modarith7 m).encode 1 = UInt8.ofNat m.flags ∧
    (∀ p, m.cond = some p → byteFrom (QInstr.modarith7 m).encode 2 = UInt8.ofNat (p / 256) ∧
      byteFrom (QInstr.modarith7 m).encode 3 = UInt8.ofNat p) ∧
    (∀ c, m.seed = some c → byteFrom (QInstr.modarith7 m).encode
      (2 + (if m.cond.isSome then 2 else 0)) = UInt8.ofNat c) := by
  refine ⟨by simp [QInstr.encode, MA7.encode, MA7.head, byteFrom], fun p hp => ?_, fun c hc => ?_⟩
  · simp [QInstr.encode, MA7.encode, MA7.head, byteFrom, hp, u16]
  · cases hp : m.cond <;> simp [QInstr.encode, MA7.encode, MA7.head, byteFrom, hp, hc, u16]

/-- **The five count bytes** of the header, at encoding bytes `kCounts - o + t`. -/
theorem ma7_counts (m : MA7) (t : Nat) (ht : t < 5) :
    byteFrom (QInstr.modarith7 m).encode
      (2 + (if m.cond.isSome then 2 else 0) + (if m.seed.isSome then 1 else 0) + t) =
      UInt8.ofNat ([m.lin.length, m.rows.length, m.pairs.length, m.mems.length,
        m.prods.length].getD t 0) := by
  rw [show 2 + (if m.cond.isSome then 2 else 0) + (if m.seed.isSome then 1 else 0) + t =
    (1 + (if m.cond.isSome then 2 else 0) + (if m.seed.isSome then 1 else 0) + t) + 1 by omega,
    ma7_byte_succ, MA7.encode, List.append_assoc, List.append_assoc, List.append_assoc,
    List.append_assoc, byteFrom_append_left (by rw [MA7.head_length]; omega)]
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  cases hc : m.cond <;> cases hs : m.seed <;>
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [MA7.head, hc, hs, u16, byteFrom]

/-! ### A `modarith7` in the program -/

/-- **A well-formed `modarith7` at abstract state `a` of the program**: what the acceptance of its
    parts uses (all of it follows from `Qvm.wf`). -/
structure Ma7At (L : Layout) (cfg : QCfg) (prog : List QInstr) (a : QAbs) (m : MA7) : Prop where
  /-- The layout is below `2^32`. -/
  fit : Fit L cfg prog
  /-- The payload goes on for a word after the program. -/
  tail : 32 ≤ cfg.tail.size
  /-- The operands are in range. -/
  ok : m.ok cfg (qlen prog) = true
  /-- The pairwise group is empty. -/
  pairs : m.pairs = []
  /-- A live top is spilled inside the stack. -/
  spill : a.top = false ∨ a.depth < cfg.nstack
  /-- The instruction is inside the program. -/
  off : a.off + (QInstr.modarith7 m).size ≤ qlen prog
  /-- The payload holds its bytes. -/
  bytes : ∀ t, t < (QInstr.modarith7 m).size →
    pbyte cfg prog (a.off + t) = byteFrom (QInstr.modarith7 m).encode t

/-- `Ma7At` from a well-formed instruction in the program. -/
theorem Ma7At.of_at {L : Layout} {cfg : QCfg} {prog : List QInstr} {ops : List Nat} {a : QAbs}
    {m : MA7}
    (A : At L cfg prog ops a (.modarith7 m)) : Ma7At L cfg prog a m := by
  have hw := A.wf
  simp only [wfStep, MA7.proved, Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hw
  exact ⟨A.fit, A.tail, hw.1.1, hw.1.2, hw.2, A.off, A.bytes⟩

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {a : QAbs} {m : MA7}

/-- **Byte `t` of record `b` of a group**: when the operands are `X`, then the group's records
    `L.flatMap f` of `w` bytes each, then `R`. -/
theorem Ma7At.byte (A : Ma7At L cfg prog a m) {α : Type} {xs : List α} {f : α → List UInt8}
    {w : Nat} {X R : List UInt8} (e : m.encode = X ++ (xs.flatMap f ++ R))
    (hf : ∀ x ∈ xs, (f x).length = w) {b t : Nat} (hb : b < xs.length) (ht : t < w) :
    a.off + 1 + X.length + w * b + t < qlen prog ∧
      pbyte cfg prog (a.off + 1 + X.length + w * b + t) = byteFrom (f xs[b]) t := by
  have h1 : (QInstr.modarith7 m).size = 1 + X.length + w * xs.length + R.length := by
    simp only [QInstr.size, e, List.length_append, length_flatMap_const xs f w hf]; omega
  have h2 : w * (b + 1) ≤ w * xs.length := Nat.mul_le_mul_left w hb
  rw [Nat.mul_succ] at h2
  have hoff := A.off
  refine ⟨by omega, ?_⟩
  rw [show a.off + 1 + X.length + w * b + t = a.off + (X.length + (w * b + t) + 1) by omega,
    A.bytes _ (by omega), ma7_byte_succ, e, byteFrom_append_right,
    byteFrom_flatMap xs f w hf b t hb ht R]

/-- **Term `i` of `LIN7` block `b`** is at program byte `kLin + 21 b + 3 i`. -/
theorem Ma7At.lin_rec (A : Ma7At L cfg prog a m) {b i : Nat} (hb : b < m.lin.length) (hi : i < 7) :
    Rec3 cfg prog (m.kLin a.off + 21 * b + 3 * i) ((m.lin.getD b []).getD i (0, 0)) := by
  obtain ⟨-, -, -, hl, -⟩ := MA7.ok_parts A.ok
  obtain ⟨e, he⟩ := getD_mem hb []
  have hlb := (hl _ he).1
  have hk : m.kLin a.off = a.off + 1 + m.head.length := by
    simp only [MA7.kLin, MA7.kCounts, MA7.head_length]; omega
  obtain ⟨R, e'⟩ : ∃ R, m.encode = m.head ++ (m.lin.flatMap linBytes ++ R) :=
    ⟨_, by simp only [MA7.encode, List.append_assoc]; rfl⟩
  have H := fun s (hs : s < 3) => A.byte e' (fun x hx => linBytes_length x (hl x hx).1)
    hb (show 3 * i + s < 21 by omega)
  refine ⟨by have := (H 0 (by decide)).1; omega, (hl _ he).2 _ (getD_mem (by omega) _).2,
    fun s hs => ?_⟩
  rw [hk, Nat.add_assoc _ (3 * i), (H s hs).2, ← e, linBytes_byte _ i s (by omega) hs]

/-- **The left pointer of row `b`** is at program byte `kRow + 23 b`. -/
theorem Ma7At.row_head (A : Ma7At L cfg prog a m) {b : Nat} (hb : b < m.rows.length) :
    m.kRow a.off + 23 * b + 2 ≤ qlen prog ∧
    pbyte cfg prog (m.kRow a.off + 23 * b) = UInt8.ofNat ((m.rows.getD b (0, [])).1 / 256) ∧
    pbyte cfg prog (m.kRow a.off + 23 * b + 1) = UInt8.ofNat (m.rows.getD b (0, [])).1 := by
  obtain ⟨X, R, e, hk, hf⟩ := row_split A.ok a.off
  have h0 := A.byte e hf hb (show 0 < 23 by decide)
  have h1 := A.byte e hf hb (show 1 < 23 by decide)
  rw [(getD_mem hb _).1, hk]
  exact ⟨by omega, h0.2.trans (by simp [u16, byteFrom]), h1.2.trans (by simp [u16, byteFrom])⟩

/-- **Term `i` of row `b`** is at program byte `kRow + 23 b + 2 + 3 i`. -/
theorem Ma7At.row_rec (A : Ma7At L cfg prog a m) {b i : Nat} (hb : b < m.rows.length)
    (hi : i < 7) : Rec3 cfg prog (m.kRow a.off + 23 * b + 2 + 3 * i)
      ((m.rows.getD b (0, [])).2.getD i (0, 0)) := by
  obtain ⟨-, -, -, -, hr, -⟩ := MA7.ok_parts A.ok
  obtain ⟨X, R, e, hk, hf⟩ := row_split A.ok a.off
  obtain ⟨e', he⟩ := getD_mem hb (0, [])
  have hlb := (hr _ he).2.1
  have H := fun s (hs : s < 3) => A.byte e hf hb (show 2 + (3 * i + s) < 23 by omega)
  refine ⟨by have := (H 0 (by decide)).1; omega, (hr _ he).2.2 _ (getD_mem (by omega) _).2,
    fun s hs => ?_⟩
  rw [hk, show a.off + 1 + X.length + 23 * b + 2 + 3 * i + s =
    a.off + 1 + X.length + 23 * b + (2 + (3 * i + s)) by omega, (H s hs).2, ← e',
    show 2 = (u16 (m.rows.getD b (0, [])).1).length from rfl, byteFrom_append_right,
    linBytes_byte _ i s (by omega) hs]

/-- **Extra linear term `b`** is at program byte `kMem + 3 b`. -/
theorem Ma7At.mem_rec (A : Ma7At L cfg prog a m) {b : Nat} (hb : b < m.mems.length) :
    Rec3 cfg prog (m.kMem a.off + 3 * b) (m.mems.getD b (0, 0)) := by
  obtain ⟨-, -, -, -, -, he, -⟩ := MA7.ok_parts A.ok
  obtain ⟨X, e, hk⟩ := mem_split A.ok A.pairs a.off
  have H := fun s (hs : s < 3) => A.byte e (fun _ _ => rfl) hb hs
  refine ⟨by have := (H 0 (by decide)).1; omega, he _ (getD_mem hb _).2, fun s hs => ?_⟩
  rw [hk, (H s hs).2, (getD_mem hb _).1]

/-- **Byte `s` of extra product `b`** is at program byte `kProd + 5 b + s`. -/
theorem Ma7At.prod_byte (A : Ma7At L cfg prog a m) {b s : Nat} (hb : b < m.prods.length)
    (hs : s < 5) : m.kProd a.off + 5 * b + s < qlen prog ∧
      pbyte cfg prog (m.kProd a.off + 5 * b + s) =
        byteFrom (UInt8.ofNat (m.prods.getD b (0, 0, 0)).1 :: (u16 (m.prods.getD b (0, 0, 0)).2.1 ++
          u16 (m.prods.getD b (0, 0, 0)).2.2)) s := by
  obtain ⟨X, e, hk⟩ := mem_split A.ok A.pairs a.off
  have H := A.byte (X := X ++ m.mems.flatMap (fun t => term3 t.1 t.2)) (R := [])
    (xs := m.prods) (f := fun t => UInt8.ofNat t.1 :: (u16 t.2.1 ++ u16 t.2.2))
    (by rw [e]; simp only [List.append_nil, List.append_assoc])
    (fun _ _ => rfl) hb hs
  simp only [List.length_append, length_flatMap_const m.mems (fun t => term3 t.1 t.2) 3
    (fun _ _ => rfl)] at H
  rw [show m.kProd a.off = a.off + 1 + (X.length + 3 * m.mems.length) by
    simp only [MA7.kProd, hk]; omega, (getD_mem hb _).1]
  exact H

end

end Midfall.Proofs.Coverage.Qvm
