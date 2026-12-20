import Midfall.Common.Keccak
import Midfall.Tools.Done

/-!
A kernel-friendly expression for VCVio's Keccak permutation. The layout
below names lanes by (x,y). The single round is definitionally the
original function on the 25 coordinates. Equality for arbitrary inputs
is proved before using this representation for closed computations.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Digest
open VCVio.Algorithms.Keccak

structure Lanes where
  l00 : UInt64
  l10 : UInt64
  l20 : UInt64
  l30 : UInt64
  l40 : UInt64
  l01 : UInt64
  l11 : UInt64
  l21 : UInt64
  l31 : UInt64
  l41 : UInt64
  l02 : UInt64
  l12 : UInt64
  l22 : UInt64
  l32 : UInt64
  l42 : UInt64
  l03 : UInt64
  l13 : UInt64
  l23 : UInt64
  l33 : UInt64
  l43 : UInt64
  l04 : UInt64
  l14 : UInt64
  l24 : UInt64
  l34 : UInt64
  l44 : UInt64

def unpack (s : Lanes) : Array UInt64 :=
  #[s.l00, s.l10, s.l20, s.l30, s.l40,
    s.l01, s.l11, s.l21, s.l31, s.l41,
    s.l02, s.l12, s.l22, s.l32, s.l42,
    s.l03, s.l13, s.l23, s.l33, s.l43,
    s.l04, s.l14, s.l24, s.l34, s.l44]

def mix (s : Lanes) (rc : UInt64) : Lanes :=
  let c0 := s.l00 ^^^ s.l01 ^^^ s.l02 ^^^ s.l03 ^^^ s.l04
  let c1 := s.l10 ^^^ s.l11 ^^^ s.l12 ^^^ s.l13 ^^^ s.l14
  let c2 := s.l20 ^^^ s.l21 ^^^ s.l22 ^^^ s.l23 ^^^ s.l24
  let c3 := s.l30 ^^^ s.l31 ^^^ s.l32 ^^^ s.l33 ^^^ s.l34
  let c4 := s.l40 ^^^ s.l41 ^^^ s.l42 ^^^ s.l43 ^^^ s.l44
  let d0 := c4 ^^^ rotl64 c1 1
  let d1 := c0 ^^^ rotl64 c2 1
  let d2 := c1 ^^^ rotl64 c3 1
  let d3 := c2 ^^^ rotl64 c4 1
  let d4 := c3 ^^^ rotl64 c0 1
  let b00 := rotl64 (s.l00 ^^^ d0) 0
  let b02 := rotl64 (s.l10 ^^^ d1) 1
  let b04 := rotl64 (s.l20 ^^^ d2) 62
  let b01 := rotl64 (s.l30 ^^^ d3) 28
  let b03 := rotl64 (s.l40 ^^^ d4) 27
  let b13 := rotl64 (s.l01 ^^^ d0) 36
  let b10 := rotl64 (s.l11 ^^^ d1) 44
  let b12 := rotl64 (s.l21 ^^^ d2) 6
  let b14 := rotl64 (s.l31 ^^^ d3) 55
  let b11 := rotl64 (s.l41 ^^^ d4) 20
  let b21 := rotl64 (s.l02 ^^^ d0) 3
  let b23 := rotl64 (s.l12 ^^^ d1) 10
  let b20 := rotl64 (s.l22 ^^^ d2) 43
  let b22 := rotl64 (s.l32 ^^^ d3) 25
  let b24 := rotl64 (s.l42 ^^^ d4) 39
  let b34 := rotl64 (s.l03 ^^^ d0) 41
  let b31 := rotl64 (s.l13 ^^^ d1) 45
  let b33 := rotl64 (s.l23 ^^^ d2) 15
  let b30 := rotl64 (s.l33 ^^^ d3) 21
  let b32 := rotl64 (s.l43 ^^^ d4) 8
  let b42 := rotl64 (s.l04 ^^^ d0) 18
  let b44 := rotl64 (s.l14 ^^^ d1) 2
  let b41 := rotl64 (s.l24 ^^^ d2) 61
  let b43 := rotl64 (s.l34 ^^^ d3) 56
  let b40 := rotl64 (s.l44 ^^^ d4) 14
  ⟨(b00 ^^^ (~~~b10 &&& b20)) ^^^ rc,
   b10 ^^^ (~~~b20 &&& b30),
   b20 ^^^ (~~~b30 &&& b40),
   b30 ^^^ (~~~b40 &&& b00),
   b40 ^^^ (~~~b00 &&& b10),
   b01 ^^^ (~~~b11 &&& b21),
   b11 ^^^ (~~~b21 &&& b31),
   b21 ^^^ (~~~b31 &&& b41),
   b31 ^^^ (~~~b41 &&& b01),
   b41 ^^^ (~~~b01 &&& b11),
   b02 ^^^ (~~~b12 &&& b22),
   b12 ^^^ (~~~b22 &&& b32),
   b22 ^^^ (~~~b32 &&& b42),
   b32 ^^^ (~~~b42 &&& b02),
   b42 ^^^ (~~~b02 &&& b12),
   b03 ^^^ (~~~b13 &&& b23),
   b13 ^^^ (~~~b23 &&& b33),
   b23 ^^^ (~~~b33 &&& b43),
   b33 ^^^ (~~~b43 &&& b03),
   b43 ^^^ (~~~b03 &&& b13),
   b04 ^^^ (~~~b14 &&& b24),
   b14 ^^^ (~~~b24 &&& b34),
   b24 ^^^ (~~~b34 &&& b44),
   b34 ^^^ (~~~b44 &&& b04),
   b44 ^^^ (~~~b04 &&& b14)⟩

-- The elaborator eagerly unfolds nested array updates. Supply the
-- proof term Eq.refl and let the kernel check definitional equality.
open Lean Elab Tactic Meta in
theorem step (s : Lanes) (rc : UInt64) : round (unpack s) rc = unpack (mix s rc) := by
  run_tac do
    let g ← getMainGoal
    let some (_,_,rhs) := (← g.getType).eq? | throwError "equality expected"
    g.assign (← mkEqRefl rhs)

def loop (iters : List ℕ) (s : Lanes) := iters.foldl (fun t i => mix t roundConstants[i]!) s

theorem loop_eq (iters : List ℕ) (s : Lanes) :
    iters.foldl (fun t i => round t roundConstants[i]!) (unpack s) = unpack (loop iters s) := by
  induction iters generalizing s with
  | nil => rfl
  | cons i iters ih =>
    rw [List.foldl_cons, step]
    exact ih _

def perm (s : Lanes) := loop (List.range 24) s

theorem perm_eq (s : Lanes) : f1600 (unpack s) = unpack (perm s) :=
  loop_eq _ _
def start : Lanes := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def padded (input : ByteArray) : ByteArray :=
  let n := 136 - input.size % 136
  let pad : List UInt8 :=
    if n = 1 then [0x01 ||| 0x80]
    else 0x01 :: (List.replicate (n - 2) 0 ++ [0x80])
  input ++ ByteArray.mk pad.toArray

def update (bs : ByteArray) (b j : ℕ) (v : UInt64) : UInt64 :=
  (List.range 8).foldl (fun w i =>
    let t := bs[b * 136 + (j * 8 + i)]!.toNat.toUInt64
    w ^^^ (t <<< (i * 8).toUInt64)) v

def inject (bs : ByteArray) (b : ℕ) (s : Lanes) : Lanes :=
  let u := update bs b
  ⟨u 0 s.l00, u 1 s.l10, u 2 s.l20, u 3 s.l30, u 4 s.l40,
   u 5 s.l01, u 6 s.l11, u 7 s.l21, u 8 s.l31, u 9 s.l41,
   u 10 s.l02, u 11 s.l12, u 12 s.l22, u 13 s.l32, u 14 s.l42,
   u 15 s.l03, u 16 s.l13, s.l23, s.l33, s.l43,
   s.l04, s.l14, s.l24, s.l34, s.l44⟩

def load (bs : ByteArray) (b : ℕ) (t : Array UInt64) : Array UInt64 := Id.run do
  let mut s := t
  for i in [0:136] do
    let bv := bs[b * 136 + i]!.toNat.toUInt64
    s := s.set! (i / 8) (s[i / 8]! ^^^ (bv <<< ((i % 8) * 8).toUInt64))
  return s

open Lean Elab Tactic Meta in
theorem load_eq (bs : ByteArray) (b : ℕ) (s : Lanes) :
    load bs b (unpack s) = unpack (inject bs b s) := by
  run_tac do
    let g ← getMainGoal
    let some (_,_,rhs) := (← g.getType).eq? | throwError "equality expected"
    g.assign (← mkEqRefl rhs)

def absorbFrom (bs : ByteArray) (is : List ℕ) (s : Lanes) :=
  is.foldl (fun t i => perm (inject bs i t)) s

def absorbArray (bs : ByteArray) (is : List ℕ) (t : Array UInt64) : Array UInt64 := Id.run do
  let mut s := t
  for i in is do
    s := f1600 (load bs i s)
  return s

theorem absorbFrom_eq (bs : ByteArray) (is : List ℕ) (s : Lanes) :
    absorbArray bs is (unpack s) = unpack (absorbFrom bs is s) := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [absorbArray, List.forIn_cons]
    change absorbArray bs is (f1600 (load bs i (unpack s))) = _
    rw [load_eq, perm_eq]
    exact ih _

def digest (bs : ByteArray) : ByteArray :=
  let p := padded bs
  squeeze (unpack (absorbFrom p (List.range (p.size / 136)) start)) 32

theorem digest_eq (bs : ByteArray) :
    VCVio.Algorithms.Keccak.keccak256 bs = digest bs := by
  unfold digest VCVio.Algorithms.Keccak.keccak256
  dsimp only
  congr 1
  rw [← absorbFrom_eq]
  unfold absorb
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
  rfl

def hash (bs : ByteArray) := Midfall.bytesToWordBE (digest bs)

theorem hash_eq (bs : ByteArray) : Midfall.keccak256 bs = hash bs :=
  congrArg Midfall.bytesToWordBE (digest_eq bs)

#assert_axioms hash_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Digest
