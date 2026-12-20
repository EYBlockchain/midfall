import Midfall.Compiler.Coverage.Data

/-! Separate the three layout passes and identify their exact data and addresses. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
namespace Layout
open WirePlan (words top)
open Allocation (Fresh)
variable {P : Type} {s : Streams} {n k off : Nat}
  {env : VkBuildEnv P} {key : Halo2VerifyingKey} {cfg : VerifierMemoryLayoutConfig}

def atOffset (off : Nat) := ptrMemory (valueFromNat off)

def config (s : Streams) (n k : Nat) (cfg : VerifierMemoryLayoutConfig) :=
  { cfg with transcriptWords := words s n k, numInstances := n }

def allocated (s : Streams) (n k : Nat) (key : Halo2VerifyingKey)
    (off : Nat) (cfg : VerifierMemoryLayoutConfig) :=
  VerifierMemoryLayout.new (s.metadata.setNumPointSets k) key (atOffset off) (config s n k cfg)

def initial (s : Streams) (n : Nat) (key : Halo2VerifyingKey) (off : Nat) :=
  allocated s n 0 key off verifierMemoryLayoutConfigDefault

def raw (s : Streams) (n : Nat) (key : Halo2VerifyingKey) (off : Nat) :=
  Allocation.result s key (initial s n key off)

def base (s : Streams) (n k : Nat) (key : Halo2VerifyingKey) (off : Nat) :=
  (s.metadata.setNumPointSets k,raw s n key off,
    allocated s n k key off verifierMemoryLayoutConfigDefault)

theorem as_size (off : Nat) : (atOffset off).value.asUsize = .ok off := by
  change (pure (if (off : Int) ≥ 0 then (off : Int).toNat else ((off : Int)+2^64).toNat) :
    Except Fault Nat) = _
  simp only [Int.natCast_nonneg,ite_true,Int.toNat_natCast]; rfl

theorem memory (s : Streams) (n k : Nat) (off : Nat) (key : Halo2VerifyingKey)
    (cfg : VerifierMemoryLayoutConfig)
    (henv : env.newVerifierMemoryLayout = VerifierMemoryLayout.new) :
    memoryLayoutFor env (s.metadata.setNumPointSets k) n key (atOffset off) cfg =
      .ok (allocated s n k key off cfg) := by
  rw [memoryLayoutFor,WirePlan.transcript s rfl rfl,henv]
  rfl

theorem memory0 (s : Streams) (n : Nat) (off : Nat) (key : Halo2VerifyingKey)
    (henv : env.newVerifierMemoryLayout = VerifierMemoryLayout.new) :
    memoryLayoutFor env s.metadata n key (atOffset off) verifierMemoryLayoutConfigDefault =
      .ok (initial s n key off) := memory s n 0 off key _ henv

theorem mk (hf : Fresh s) (henv : env.newVerifierMemoryLayout = VerifierMemoryLayout.new)
    (hsets : numPointSets s.metadata (raw s n key off) = .ok k) :
    metaDataForVk Features.solidity env s.metadata n key (atOffset off) =
      .ok (base s n k key off) := by
  have hd : Data.new s.metadata key (initial s n key off) = .ok (raw s n key off) :=
    Allocation.data_exact hf key _ 0
  have heq : s.metadata.setNumDummyEvals 0 = s.metadata := rfl
  simp only [metaDataForVk,memory0 s n off key henv,hd,heq,hsets,
    show Features.solidity.outerFewerPointSets = false from rfl,Bool.false_eq_true,
    ite_false,bind,Except.bind,Nat.lt_irrefl, memory s n k off key _ henv]
  rfl

end Layout


#assert_axioms Layout.as_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Layout.memory [propext, Classical.choice, Quot.sound] native []
#assert_axioms Layout.memory0 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Layout.mk [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
