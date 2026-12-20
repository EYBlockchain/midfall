import Midfall.Compiler.Coverage.Flow.BindImage

/-! Read the plan's symbolic input image in native permutation-column order. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open PlanNew (pn)
open Vm (Term)
open Direct (Slot)
open Direct.Structured (Inputs Bindings querySlots queryLayout load image bindings Bound)
open Allocation (tables)


namespace Bind

attribute [local instance] Allocation.columns_lawful

variable {m : VerifierMemoryLayout} {s : Streams} {l : Vm.Plan}
  {a n k : Nat} {v : Key} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig}

def sigmaStart (s : Streams) := s.committed.length+s.adviceQ.length+s.ordinary.length

def symbolic (l : Vm.Plan) (delta : Fr r)
    (sigma : List Vm.Term) (pe : List (Permutation.SetEvaluated Vm.Term))
    (le : List (Logup.Evals Vm.Term)) (te : List (Trash.Eval Vm.Term)) : Inputs :=
  let m := l.memory
  { read := fun slot => load ((queryLayout l).ptr slot), delta
    pe := pe.toArray, le := le.toArray, te := te.toArray, common := ⟨sigma.toArray⟩
    x := load (pn m.xMptr), xn := load (pn m.xNMptr), beta := load (pn m.betaMptr)
    gamma := load (pn m.gammaMptr), theta := load (pn m.thetaMptr)
    trash := load (pn m.trashChallengeMptr)
    tri := ⟨load (pn m.lLastMptr), load (pn m.lBlindMptr), load (pn m.l0Mptr)⟩ }

def readAt (s : Streams) (l : Vm.Plan) (delta : Fr r) : Inputs :=
  let f := term l.memory
  symbolic l delta
    (run f (sigmaStart s) s.columns.length)
    (zTerms f (Allocation.queries s).length s.sets)
    (lTerms f (Allocation.lStart s) s.chunks)
    (tTerms f (Allocation.tStart s) s.trash)

theorem inputs_read (hi : Initial v n a cs) (hm : Vk.Relative.Located l.memory)
    (hd : l.data = Allocation.result (schedule v a cs) l.vk l.memory) (delta : Fr r) :
    Direct.Structured.inputsAt v.cs delta l = some (readAt (schedule v a cs) l delta) := by
  let S := schedule v a cs
  have hr := segment_ok (Allocation.fresh_queries hi).permutation (read_ok hm) (sigmaStart S)
  unfold Direct.Structured.inputsAt
  rw [hd]
  exact Option.bind_eq_some_iff.mpr ⟨_,hr,Option.bind_eq_some_iff.mpr ⟨_,sets_ok hm S,
    Option.bind_eq_some_iff.mpr ⟨_,ls_ok hm (Allocation.lStart S) S.chunks,
    Option.bind_eq_some_iff.mpr ⟨_,ts_ok hm S,rfl⟩⟩⟩⟩

#assert_axioms inputs_read [propext, Classical.choice, Quot.sound] native []

end Bind

end Midfall.CheckedGenerator.Coverage.Flow
