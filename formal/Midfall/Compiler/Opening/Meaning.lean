import Midfall.Compiler.Opening.Certificate
import Midfall.Compiler.Opening.Live

/-!
Denotations for a checked PCS program. Scalar slot zero is never an
address. Tokens one and two stand for the simple-selector unit and
public instance evaluation, neither of which is part of the spill.
The inverse bank depends only on the rotation grid and x3, so it is
evaluated in a separate, non-recursive memory.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Weights (Algebra Trace)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times resultSlot selectorSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open Direct.Structured (Bindings)

variable {G : Type}

def plainMemory (s : EvmState) (pub : FrR) (k : Tail G) : Memory
  | 0,p => if p = 1 then 1 else if p = 2 then pub else Weights.memory s 0 p
  | 1,i => k.qEvals[i]?.getD 0
  | 2,i => truncate 255 (k.x1^i)
  | 3,i => truncate 255 (k.x4^i)
  | _,_ => 0

def fullMemory (s : EvmState) (pub : FrR) (k : Tail G) (rs : List Row) (x3 : Term) :
    Memory := fun bank i =>
  if bank = 4 then inverseAt rs (plainMemory s pub k) x3 i else plainMemory s pub k bank i

def pointMemory [Group G] (codec : G1Codec G) (s : EvmState) (i : Nat) : G :=
  if i = 0 then 1 else (codec.ofEip? (bytesAt s i 128)).getD 1

def Program.inputs [Group G] (p : Program) (vk : VerifyingKey FrR G) (o : CertOut)
    (codec : G1Codec G) (s : EvmState) (pub : FrR) (k : Tail G) : Inputs G :=
  ⟨codec, fullMemory s pub k (p.rows vk o.out.plan) (x3At o.out.plan),pointMemory codec s⟩

def name (m : Memory) (a : FrR) := (scalarAt a).eval m

theorem name_zero (m : Memory) : name m 0 = 0 := by
  rw [name,scalarAt,ite_eq_left rfl,Term.eval]

def rename (ι : Inputs G) (vk : VerifyingKey FrR G) (o : CertOut) (x : FrR) :
    Rename G where
  x := x
  point := ι.point
  label := sourceLabel
  eval := name ι.scalar
  zero := name_zero ι.scalar
  bases := ((linPoint vk o).map fun e => ι.point e.1).toArray
  scalars := ((linPoint vk o).map fun e => e.2.eval ι.scalar).toArray
  labels := labels o.out.plan (readAlgebraQuotientCount Features.solidity vk)

structure ScalarMemory (m : Memory) (s : EvmState) (pub : FrR) (k : Tail G) : Prop where
  unit : m 0 1 = 1
  publicEval : m 0 2 = pub
  ordinary : ∀ p, 2 < p → m 0 p = Weights.memory s 0 p
  proof : Table m k.qEvals
  x1 : PowerTable m 2 k.x1
  x4 : PowerTable m 3 k.x4

variable {p : Program} {vk : VerifyingKey FrR G} {o : CertOut} {x pub : FrR}
    {k : Tail G} {codec : G1Codec G} {m : Memory} {s : EvmState}

theorem plain_memory (s : EvmState) (pub : FrR) (k : Tail G) :
    ScalarMemory (plainMemory s pub k) s pub k := by
  refine ⟨rfl,rfl,?_,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  intro q hq
  rw [plainMemory,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem full_memory (s : EvmState) (pub : FrR) (k : Tail G) (rs : List Row) (x3 : Term) :
    ScalarMemory (fullMemory s pub k rs x3) s pub k :=
  ⟨rfl,rfl,(plain_memory s pub k).ordinary,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem ScalarMemory.word (h : ScalarMemory m s pub k) {q : Nat} (hq : 2 < q)
    (hv : Direct.heap s q = frWord x) : (wordAt q).eval m = x :=
  (h.ordinary q hq).trans (Weights.memory_read hv)

theorem ScalarMemory.canonical (h : ScalarMemory m s pub k) {q : Nat} (hq : 2 < q)
    (hv : Direct.heap s q = frWord x) :
    Direct.heap s q = frWord ((wordAt q).eval m) := by rw [h.word hq hv,hv]

theorem name_cast (m : Memory) {q : Nat} (hq : 0 < q) (hb : q < r) :
    name m q = m 0 q := by
  have hv : (q : FrR).val = q := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hb]
  have hn : (q : FrR) ≠ 0 := by
    intro he
    rw [he,ZMod.val_zero] at hv
    omega
  rw [name,scalarAt,ite_eq_right hn,hv,Term.eval]

theorem ScalarMemory.one (h : ScalarMemory m s pub k) : name m 1 = 1 := by
  simpa using (name_cast m (q := 1) (by decide) (by decide)).trans h.unit

theorem ScalarMemory.two (h : ScalarMemory m s pub k) : name m 2 = pub := by
  simpa using (name_cast m (q := 2) (by decide) (by decide)).trans h.publicEval

variable [Group G]

theorem point_read (hc : G1CodecLaws codec) {q : Nat} (hq : 0 < q)
    {Q : G} (he : bytesAt s q 128 = codec.toEip Q) : pointMemory codec s q = Q := by
  rw [pointMemory,ite_eq_right (Nat.ne_of_gt hq),he,hc.ofEip_toEip,Option.getD_some]

variable [PrimeOrderWith G r]

theorem basis_inputs (p : Program) (vk : VerifyingKey FrR G) (o : CertOut)
    (codec : G1Codec G) (s : EvmState) (pub : FrR) (k : Tail G) (x : FrR) :
    let ι := p.inputs vk o codec s pub k
    Basis ι (rename ι vk o x) (linPoint vk o) := by
  refine ⟨rfl,?_,fun _ => rfl,_,Trim.refl _ _,rfl,rfl,?_⟩
  · change pointMemory codec s 0 = _
    rw [pointMemory,ite_eq_left rfl]
  simp [rename,linPoint,linear,labels]

#assert_axioms basis_inputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms ScalarMemory.word [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
