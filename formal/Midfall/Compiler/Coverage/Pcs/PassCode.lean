import Midfall.Compiler.Coverage.Pcs.RotationMem

/-! Both commitment passes have the same control flow, term accounting and fixed-column obligations. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
namespace Render

variable {s : IntermediateSets} {m : ConstraintSystemMeta} {d : Data}
  {w : VerifierMemoryLayout} {bs : Grouping} {cs : List CommitmentEntry}
  {i j : Nat} {r : Int} {ps : List Int} {p : Pass} {a : Cursor} {tr : Bool}

def limb? (m : ConstraintSystemMeta) (p : Pass) (cur : String)
    (st : Cursor) (idx : Nat) : Except Fault Cursor := do
  let base := p.base + st.1 * g1MsmPairBytes
  let ls := ["mcopy(" ++ hashHex base
      ++ ", add(QUOTIENT_LIMB_COMMS_MPTR_BASE, " ++ hashHex (idx * g1Bytes)
      ++ "), " ++ hashHex g1Bytes ++ ")",
    "mstore(" ++ hashHex (base + g1Bytes) ++ ", " ++ cur ++ ")"]
  if idx + 1 != m.numQuotients then
    pure (st.1 + 1, st.2 ++ ls ++ [p.advance cur])
  else pure (st.1 + 1, st.2 ++ ls)

def selected? (dat : Data) (p : Pass) (q : String)
    (st : Cursor) : Nat × Nat → Except Fault Cursor := fun (j,col) => do
  let fixed ← listGetMut dat.fixedComms col p.fault
  pure (selector p q st j fixed)

def step? (m : ConstraintSystemMeta) (dat : Data) (p : Pass) (j : Nat)
    (st : Cursor) : Nat × CommitmentEntry → Except Fault Cursor := fun (i,c) => do
  if ecPointBeq c.comm g1Identity then pure st
  else do
    let (k,acc) := st
    let scalar := p.scalar j i
    if ecPointBeq c.comm (linearizationComm dat) then do
      let q := p.query j i k
      let cur := p.current j i k
      let limbs ← (List.range m.numQuotients).foldlM (limb? m p cur) (k,[])
      let sels ← (enumIdx m.simpleSelectorCols).foldlM (selected? dat p q) (limbs.1,[])
      pure (sels.1, acc ++ ["let " ++ q ++ " := " ++ scalar,p.scale cur q] ++ limbs.2 ++ sels.2)
    else do
      let base := p.base + k * g1MsmPairBytes
      pure (k + 1, acc ++ ["mcopy(" ++ hashHex base ++ ", "
          ++ printPtr c.comm.base.value ++ ", " ++ hashHex g1Bytes ++ ")",
        "mstore(" ++ hashHex (base + g1Bytes) ++ ", " ++ scalar ++ ")"])

def group? (m : ConstraintSystemMeta) (d : Data) (p : Pass)
    (acc : Cursor) : Nat × List CommitmentEntry → Except Fault Cursor :=
  fun (j,cs) => (enumIdx cs).foldlM (step? m d p j) acc

def materialize? (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout) (bs : Grouping) :=
  (enumIdx bs).foldlM (group? m d (finalPass w)) (0,[])

def Columns (m : ConstraintSystemMeta) (d : Data) : Prop :=
  ∀ col ∈ m.simpleSelectorCols, col < d.fixedComms.length

theorem limb_ok (m : ConstraintSystemMeta) (p : Pass) (q : String) (a : Cursor) (i : Nat) :
    limb? m p q a i = .ok (limb m p q a i) := by
  unfold limb? limb
  dsimp only
  split <;> rfl

theorem selected_ok (h : Columns m d) (q : String) (a : Cursor) (t : Nat × Nat)
    (ht : t ∈ enumIdx m.simpleSelectorCols) :
    selected? d p q a t = .ok (selected d p q a t) := by
  obtain ⟨i,col⟩ := t
  have hc := h col (List.of_mem_zip ht).2
  show (listGetMut d.fixedComms col p.fault >>= _) = _
  rw [listGetMut_eq_ok _ _ _ hc,selected,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hc]
  rfl

theorem step_ok (h : Columns m d) (a : Cursor) (c : Nat × CommitmentEntry) :
    step? m d p j a c = .ok (step m d p j a c) := by
  obtain ⟨i,c⟩ := c
  obtain ⟨k,ls⟩ := a
  simp only [step?, step]
  split
  · rfl
  split
  · refine consume (folded (f := limb m p _) (fun b i _ => limb_ok _ _ _ b i)) ?_
    refine consume (folded (f := selected d p _) (selected_ok h _)) ?_
    rfl
  · rfl

theorem group_ok (h : Columns m d) (a : Cursor) (row : Nat × List CommitmentEntry) :
    group? m d p a row = .ok (group m d p a row) := by
  rcases row with ⟨j,cs⟩
  exact folded (fun b c _ => step_ok h b c)

theorem materialize_ok (h : Columns m d) :
    materialize? m d w bs = .ok (materialize m d w bs) :=
  folded (fun b c _ => group_ok h b c)

end Render

end Pcs


#assert_axioms Pcs.Render.limb_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.selected_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.step_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.group_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.materialize_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
