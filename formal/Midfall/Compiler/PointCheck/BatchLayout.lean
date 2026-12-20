import Midfall.Compiler.PointCheck.Memory
import Midfall.Compiler.KeyLoad
import Midfall.Compiler.PointCheck.BatchMSM

/-! The IVC preflight uses one 160-byte record per point in the key window.
The records are written using the same calldata copy and zero-scalar store
as the single-point preflight. The next key load erases the entire scratch
region and absorbs its memory expansion. -/

set_option autoImplicit false
namespace Midfall.CheckedGenerator.PointCheck.BatchLayout

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics.EVM
open Midfall.LoweringV3.ModexpGeneral (readBytes_append)

def ivcOffsets : List Nat := consecutive 32 100 ++ [7460,7748]

def pointBytes (cd : Bytes) (p : Nat) : Bytes := ⟨cd.data.extract p (p+128)⟩

def points (cd : Bytes) (ps : List Nat) : List Bytes := ps.map (pointBytes cd)

def fill (s : EvmState) (dst : Nat) : List Nat → EvmState
  | [] => s
  | p :: ps => fill (prepared s dst p) (dst+160) ps

theorem ivc_length : ivcOffsets.length = 34 := by decide

private theorem prefix_bound {p n i : Nat} (hi : i ∈ consecutive n p) :
    i + 128 ≤ p + n * 128 := by
  induction n generalizing p with
  | zero => simp [consecutive] at hi
  | succ n ih =>
    rw [consecutive,List.mem_cons] at hi
    rcases hi with rfl | hi
    · omega
    · have := ih hi
      omega

theorem ivc_bound {p : Nat} (hp : p ∈ ivcOffsets) : p + 128 ≤ 7876 := by
  rw [ivcOffsets,List.mem_append] at hp
  rcases hp with h|h
  · have := prefix_bound h
    omega
  · simp at h
    omega

variable {cd : Bytes} {s : EvmState} {dst : Nat} {ps : List Nat}

theorem ivc_nonempty (cd : Bytes) : points cd ivcOffsets ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [points,ivc_length] at this

theorem ivc_sizes (hl : 7876 ≤ cd.size) :
    ∀ b ∈ points cd ivcOffsets, b.size = 128 := by
  intro b hb
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  exact bytesTake_size (bytesTake_some_of_le ((ivc_bound hp).trans hl))

theorem ivc_valid_iff (hl : 7876 ≤ cd.size) :
    (∀ b ∈ points cd ivcOffsets, Valid b) ↔ All cd ivcOffsets := by
  constructor
  · intro h p hp
    exact ⟨pointBytes cd p,bytesTake_some_of_le ((ivc_bound hp).trans hl),
      h _ (List.mem_map_of_mem hp)⟩
  · intro h b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    obtain ⟨b,hb,hv⟩ := h p hp
    rw [bytesTake_some_of_le ((ivc_bound hp).trans hl)] at hb
    cases hb
    exact hv

theorem fill_state (s : EvmState) (dst : Nat) (ps : List Nat) :
    let t := fill s dst ps
    t = {s with memory := t.memory, activeWords := t.activeWords} := by
  induction ps generalizing s dst with
  | nil => rfl
  | cons p ps ih => exact ih (prepared s dst p) (dst+160)

theorem fill_outside (hd : dst + ps.length * 160 ≤ 2^256) (s : EvmState) :
    Opening.Outside s (fill s dst ps) dst (ps.length * 160) := by
  induction ps generalizing s dst with
  | nil => exact fun _ _ => rfl
  | cons p ps ih =>
    rw [List.length_cons] at hd
    rw [fill,List.length_cons]
    intro i hi
    exact (ih (dst := dst+160) (by omega) (prepared s dst p) i (by omega)).trans
      ((prepared_frame s p (dst := dst) (by omega)).memory i (by omega))

private theorem fill_bytes (hd : dst + ps.length * 160 ≤ 2^256)
    (hc : s.env.calldata = cd.data.toList) (hp : ∀ p ∈ ps, p+128 ≤ cd.size) :
    readBytes (fill s dst ps).memory dst (ps.length * 160) =
      (points cd ps).flatMap fun p => p.data.toList ++ (Yul.bytesNatBE 0 32).data.toList := by
  induction ps generalizing s dst with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons] at hd
    have hdst : dst + 160 + ps.length * 160 ≤ 2^256 := by omega
    have htail := fill_outside hdst (prepared s dst p)
    have hfirst := (htail.bytes (q := dst) (k := 160) (Or.inl (le_refl _))).trans
      (prepared_input hc (bytesTake_some_of_le (hp p List.mem_cons_self)) dst)
    have hread := congrArg (fun b : Bytes => b.data.toList) hfirst
    simp only [bytesAt,List.toList_toArray,Yul.bytesAppend,Array.toList_append] at hread
    rw [fill,List.length_cons,show (ps.length+1)*160 = 160 + ps.length*160 by omega,
      readBytes_append,hread,ih hdst (s := prepared s dst p) hc
        (fun i hi => hp i (List.mem_cons_of_mem _ hi))]
    rfl

theorem fill_input (hd : dst + ps.length * 160 ≤ 2^256)
    (hc : s.env.calldata = cd.data.toList) (hp : ∀ p ∈ ps, p+128 ≤ cd.size) :
    bytesAt (fill s dst ps) dst (ps.length * 160) =
      BatchMSM.frame (points cd ps) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [BatchMSM.frame_data]
  exact fill_bytes hd hc hp

theorem ivc_input (hc : s.env.calldata = cd.data.toList) (hl : 7876 ≤ cd.size) :
    bytesAt (fill s 13952 ivcOffsets) 13952 5440 =
      BatchMSM.frame (points cd ivcOffsets) := by
  have h := fill_input (dst := 13952) (ps := ivcOffsets)
    (by rw [ivc_length]; decide) hc (fun _ hp => (ivc_bound hp).trans hl)
  rw [ivc_length] at h
  exact h

theorem ivc_state (s : EvmState) :
    let t := fill s 13952 ivcOffsets
    t = {s with memory := t.memory, activeWords := t.activeWords} :=
  fill_state _ _ _

theorem ivc_outside (s : EvmState) : Opening.Outside s (fill s 13952 ivcOffsets) 13952 5440 := by
  have h := fill_outside (dst := 13952) (ps := ivcOffsets) (by rw [ivc_length]; decide) s
  rw [ivc_length] at h
  exact h

theorem touch_covered (s : EvmState) {p n base len : Nat}
    (small : p+n ≤ 2^256) (endLe : p+n ≤ base+len) (pos : 0 < len) :
    activeWordsAfter (touchMemory s p n).activeWords.toNat base len =
      activeWordsAfter s.activeWords.toNat base len := by
  have fit : activeWordsAfter s.activeWords.toNat p n < 2^256 := by
    have := s.activeWords.isLt
    simp only [activeWordsAfter,Nat.max_def]
    split_ifs <;> omega
  simp only [touchMemory,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  simp only [activeWordsAfter,Nat.max_def]
  split_ifs <;> omega

theorem fill_active (s : EvmState) {base len : Nat} (hd : dst + ps.length * 160 ≤ 2^256)
    (endLe : dst + ps.length * 160 ≤ base + len) (pos : 0 < len) :
    activeWordsAfter (fill s dst ps).activeWords.toNat base len =
      activeWordsAfter s.activeWords.toNat base len := by
  induction ps generalizing s dst with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons] at hd endLe
    rw [fill,ih (prepared s dst p) (by omega) (by omega)]
    exact (touch_covered (copied s dst p) (p := dst+128) (n := 32)
      (by omega) (by omega) pos).trans
      (touch_covered s (p := dst) (n := 128) (by omega) (by omega) pos)

theorem ivc_active (s : EvmState) {n : Nat} (hn : 5440 ≤ n) :
    activeWordsAfter (fill s 13952 ivcOffsets).activeWords.toNat 13952 n =
      activeWordsAfter s.activeWords.toNat 13952 n :=
  fill_active s (by rw [ivc_length]; decide) (by rw [ivc_length]; omega) (by omega)

theorem ivc_erased (s : EvmState) (pv : PlanView) (hd : scratch pv = 13952)
    (hn : 5440 ≤ pv.vk.len) :
    Solidity.copied pv (fill s 13952 ivcOffsets) = Solidity.copied pv s := by
  let t := fill s 13952 ivcOffsets
  have mem : copyInto t.memory 13952 1 pv.vk.len pv.vk.runtimeBytes.data.toList =
      copyInto s.memory 13952 1 pv.vk.len pv.vk.runtimeBytes.data.toList := by
    funext i
    by_cases hi : 13952 ≤ i ∧ i < 13952 + pv.vk.len
    · rw [copyInto,copyInto,ite_eq_left hi,ite_eq_left hi]
    · rw [copyInto,copyInto,ite_eq_right hi,ite_eq_right hi]
      exact ivc_outside s i (by omega)
  unfold scratch at hd
  simp only [Solidity.copied,hd,touchMemory]
  rw [mem,ivc_active s hn,ivc_state s]

#assert_axioms ivc_nonempty [propext] native []
#assert_axioms ivc_sizes [propext, Quot.sound] native []
#assert_axioms ivc_valid_iff [propext, Quot.sound] native []
#assert_axioms ivc_input [propext, Classical.choice, Quot.sound] native []
#assert_axioms ivc_state [propext] native []
#assert_axioms ivc_outside [propext, Quot.sound] native []
#assert_axioms ivc_active [propext, Quot.sound] native []
#assert_axioms ivc_erased [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck.BatchLayout
