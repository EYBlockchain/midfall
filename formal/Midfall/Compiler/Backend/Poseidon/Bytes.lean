import Midfall.Compiler.Backend.Poseidon.Prepare

/-!
List-based transport for the two byte operations in a transcript.
The equalities are unconditional, including short and invalid inputs.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1bytesModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1bytesModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

namespace Fast


/-- Expose a shared linked suffix every 32 bytes, so repeated reads
of a long proof do not walk each preceding byte from scratch. -/
def stride (xs : List UInt8) : Nat → List UInt8
  | 0 => xs
  | k+1 => (stride xs k).drop 32

theorem stride_eq (xs : List UInt8) (k : Nat) : stride xs k = xs.drop (32*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stride,ih,List.drop_drop,Nat.mul_succ]

def suffix : Bytes → Nat → List UInt8
  | ⟨⟨xs⟩⟩, i => (stride xs (i/32)).drop (i%32)

theorem suffix_eq (b : Bytes) (i : Nat) : suffix b i = b.data.toList.drop i := by
  obtain ⟨⟨xs⟩⟩ := b
  rw [suffix,stride_eq,List.drop_drop,Nat.div_add_mod]

def slice (b : Bytes) (i n : Nat) : Option Bytes :=
  if i+n ≤ b.size then some ⟨⟨(suffix b i).take n⟩⟩ else none

theorem slice_eq : bytesTake = slice := by
  funext b i n
  unfold bytesTake slice
  split
  · apply congrArg some
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [suffix_eq,Array.toList_extract,List.extract_eq_take_drop]
  · rfl

def append (b c : Bytes) : Bytes := ⟨⟨b.data.toList ++ c.data.toList⟩⟩

theorem append_eq : ByteArray.append = append := by
  funext b c
  apply ByteArray.ext
  apply Array.toList_inj.mp
  change (b ++ c).data.toList = b.data.toList ++ c.data.toList
  rw [ByteArray.data_append,Array.toList_append]

def readDef : {f // @Transcript.read = f} :=
  ⟨_,by
    delta Transcript.read Transcript.common
    rw [slice_eq,append_eq]⟩

def read : {v : Type} → Midfall.Halo2.Hashable v → Transcript → Except Fault (v × Transcript) :=
  readDef.val

theorem read_eq : @Transcript.read = @read := readDef.property

def reads {v : Type} (h : Midfall.Halo2.Hashable v) :
    Transcript → Array v → Nat → Except Fault (Array v × Transcript)
  | t,a,0 => .ok (a,t)
  | t,a,n+1 => do
    let (x,t') ← read h t
    reads h t' (a.push x) n

theorem readN_eq : @Transcript.readN = fun {v} h t n => @reads v h t #[] n := by
  funext v h t n
  unfold Transcript.readN
  generalize (#[] : Array v) = a
  induction n generalizing t a with
  | zero => rw [Transcript.readN.go,reads]
  | succ n ih =>
    rw [Transcript.readN.go,reads,read_eq]
    simp only [ih]

#assert_axioms readN_eq [propext, Classical.choice, Quot.sound] native []

end Fast

end F1
end Midfall.CheckedGenerator.Backend
