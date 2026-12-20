import Midfall.Compiler.Coverage.Setup
import Midfall.Compiler.Delivery.Receipt

/-! The ordered identity manifest is total whenever the generator
obtained its identity parts. Every index is present exactly once and
every selector destination designates an actual sorted column. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.LoweringV2
open Midfall.Generator.QuotientBlocks Midfall.Generator.QuotientFold
open Midfall.Generator.QuotientEvaluator Midfall.Generator.PlanNew

local instance entriesG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance entriesG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))


namespace Manifest

variable {cols : List Nat} {q : QuotientIdentity}
  {base i n m : Nat} {xs ys : List QuotientIdentity}

def At (cols : List Nat) (q : QuotientIdentity) (i : Nat) : Prop :=
  ∃ e, Direct.entryOf cols q = .ok e ∧ e.globalIndex = i

def Ordered (cols : List Nat) (base n : Nat) (xs : List QuotientIdentity) : Prop :=
  xs.length = n ∧ ∃ es, xs.mapM (Direct.entryOf cols) = .ok es ∧
    es.map (·.globalIndex) = List.range' base n

theorem Ordered.append (h : Ordered cols base n xs) (k : Ordered cols (base + n) m ys) :
    Ordered cols base (n+m) (xs ++ ys) := by
  obtain ⟨l,a,ha,ra⟩ := h
  obtain ⟨r,b,hb,rb⟩ := k
  refine ⟨by rw [List.length_append,l,r],a ++ b,?_,?_⟩
  · rw [List.mapM_append,ha,hb]
    rfl
  · rw [List.map_append,ra,rb]
    simpa only [one_mul] using (List.range'_append (s := base) (m := n) (n := m) (step := 1))

theorem numbered {α : Type} {zs : List α}
    {f : α × Nat → Except Fault QuotientIdentity}
    (h : (zs.zipIdx i).mapM f = .ok xs)
    (hf : ∀ x k a, f (x,k) = .ok a → At cols a (base+k)) :
    Ordered cols (base+i) zs.length xs := by
  induction zs generalizing xs i with
  | nil =>
    cases h
    exact ⟨rfl,[],rfl,rfl⟩
  | cons z zs ih =>
    rw [List.zipIdx_cons,List.mapM_cons] at h
    obtain ⟨a,ha,h⟩ := Runs.bind.mp h
    obtain ⟨as,has,h⟩ := Runs.bind.mp h
    cases h
    obtain ⟨e,he,re⟩ := hf z i a ha
    obtain ⟨ls,es,hes,res⟩ := ih has
    refine ⟨congrArg Nat.succ ls,e :: es,?_,?_⟩
    · rw [List.mapM_cons,he,hes]
      rfl
    · rw [List.map_cons,re,res,List.length_cons,List.range'_succ,Nat.add_assoc]

theorem position {x : ℕ} (h : positionOf cols x = some i) : i < cols.length := by
  suffices ∀ xs j, positionOf.go xs x j = some i → i < j + xs.length by
    simpa using this cols 0 h
  intro xs
  induction xs with
  | nil => intros; contradiction
  | cons y ys ih =>
    intro j ok
    rw [positionOf.go] at ok
    split at ok
    · cases ok; simp
    · have k := ih (j+1) ok
      rw [List.length_cons]
      omega

theorem main (h : q.target = .main) (hi : q.meta_.globalIndex = i) :
    At cols q i := by
  refine ⟨⟨q.meta_.globalIndex,q.meta_.source,.main⟩,?_,hi⟩
  rw [Direct.entryOf,h]
  rfl

theorem selector (h : q.target = .selector n) (hn : n < cols.length)
    (hi : q.meta_.globalIndex = i) : At cols q i := by
  refine ⟨⟨q.meta_.globalIndex,q.meta_.source,.selector n cols[n]⟩,?_,hi⟩
  simp only [Direct.entryOf,h,List.getElem?_eq_getElem hn]
  rfl


variable {field : FieldCtx (Fr r)} {cs : ConstraintSystem (Fr r)}
  {a : ConstraintSystemMeta} {d : Data} {parts : QuotientIdentityParts}

theorem from_parts (h : quotientIdentityParts field cs a d = .ok parts) :
    parts.sortedSimple = sortedNats a.simpleSelectorCols ∧
    Ordered parts.sortedSimple 0 a.protocol.quotient.total parts.allIdentities := by
  unfold quotientIdentityParts at h
  obtain ⟨⟨items,ev⟩,_,h⟩ := Runs.bind.mp h
  obtain ⟨exprs,_,h⟩ := Runs.bind.mp h
  split at h
  case isFalse => contradiction
  rename_i he
  obtain ⟨⟨perm,ev'⟩,_,h⟩ := Runs.bind.mp h
  obtain ⟨⟨lookup,ev''⟩,_,h⟩ := Runs.bind.mp h
  obtain ⟨⟨trash,ev'''⟩,_,h⟩ := Runs.bind.mp h
  obtain ⟨gs,hg,h⟩ := Runs.bind.mp h
  obtain ⟨ps,hp,h⟩ := Runs.bind.mp h
  obtain ⟨ls,hl,h⟩ := Runs.bind.mp h
  obtain ⟨ts,ht,h⟩ := Runs.bind.mp h
  dsimp only at h
  split at h
  case isFalse => contradiction
  rename_i cg
  split at h
  case isFalse => contradiction
  rename_i cp
  split at h
  case isFalse => contradiction
  rename_i cl
  split at h
  case isFalse => contradiction
  rename_i ct
  cases h
  simp only [beq_iff_eq] at he cg cp cl ct
  let cols := sortedNats a.simpleSelectorCols
  have ga := numbered (cols := cols) (base := 0) hg (by
    rintro ⟨item,expr⟩ k q e
    dsimp only at e
    cases ht : item.simpleSelectorIndex with
    | none =>
      simp only [ht] at e
      cases e
      exact main rfl (Nat.zero_add k).symm
    | some x =>
      simp only [ht] at e
      cases hx : positionOf (sortedNats a.simpleSelectorCols) x with
      | none => simp only [hx] at e; contradiction
      | some ix =>
        simp only [hx] at e
        cases e
        exact selector rfl (position hx) (Nat.zero_add k).symm)
  have pe := numbered (cols := cols) (base := items.length) hp (by
    rintro ⟨lines,arg⟩ k q e
    obtain ⟨_,_,e⟩ := Runs.bind.mp e
    cases e
    exact main rfl rfl)
  have lo := numbered (cols := cols) (base := items.length + perm.length) hl (by
    rintro ⟨lines,arg⟩ k q e
    obtain ⟨_,_,e⟩ := Runs.bind.mp e
    obtain ⟨⟨_,_⟩,_,e⟩ := Runs.bind.mp e
    cases e
    exact main rfl rfl)
  have tr := numbered (cols := cols)
    (base := items.length + perm.length + lookup.length) ht (by
    rintro ⟨lines,arg⟩ k q e
    obtain ⟨_,_,e⟩ := Runs.bind.mp e
    cases e
    exact main rfl rfl)
  simp only [List.length_zip,← he,min_self,Nat.add_zero] at ga pe lo tr
  have all := ((ga.append (by simpa only [zero_add] using pe)).append
    (by simpa only [zero_add] using lo)).append (by simpa only [zero_add] using tr)
  refine ⟨rfl,?_⟩
  rw [QuotientIdentityPlan.total,← cg,← cp,← cl,← ct,ga.1,pe.1,lo.1,tr.1]
  exact all

theorem from_typed (h : Descriptor.parts field cs a d = .ok parts) :
    parts.sortedSimple = sortedNats a.simpleSelectorCols ∧
    Ordered parts.sortedSimple 0 a.protocol.quotient.total parts.allIdentities := by
  unfold Descriptor.parts at h
  obtain ⟨⟨items,ev⟩,_,h⟩ := Runs.bind.mp h
  obtain ⟨exprs,_,h⟩ := Runs.bind.mp h
  split at h
  case isFalse => contradiction
  rename_i he
  let perm := List.range a.protocol.quotient.permutation
  let lookup := Descriptor.lookupOrigins a.protocol.lookupChunks
  obtain ⟨gs,hg,h⟩ := Runs.bind.mp h
  obtain ⟨ps,hp,h⟩ := Runs.bind.mp h
  obtain ⟨ls,hl,h⟩ := Runs.bind.mp h
  obtain ⟨ts,ht,h⟩ := Runs.bind.mp h
  dsimp only at h
  split at h
  case isFalse => contradiction
  rename_i cg
  split at h
  case isFalse => contradiction
  rename_i cp
  split at h
  case isFalse => contradiction
  rename_i cl
  split at h
  case isFalse => contradiction
  rename_i ct
  cases h
  simp only [beq_iff_eq] at he cg cp cl ct
  let cols := sortedNats a.simpleSelectorCols
  have ga := numbered (cols := cols) (base := 0) hg (by
    rintro ⟨item,expr⟩ k q e
    dsimp only at e
    cases ht : item.simpleSelectorIndex with
    | none =>
      simp only [ht] at e
      cases e
      exact main rfl (Nat.zero_add k).symm
    | some x =>
      simp only [ht] at e
      cases hx : positionOf (sortedNats a.simpleSelectorCols) x with
      | none => simp only [hx] at e; contradiction
      | some ix =>
        simp only [hx] at e
        cases e
        exact selector rfl (position hx) (Nat.zero_add k).symm)
  have pe := numbered (cols := cols) (base := items.length) hp (by
    intro _ k q e
    cases e
    exact main rfl rfl)
  have lo := numbered (cols := cols) (base := items.length + perm.length) hl (by
    intro _ k q e
    cases e
    exact main rfl rfl)
  have tr := numbered (cols := cols)
    (base := items.length + perm.length + lookup.length) ht (by
    intro _ k q e
    cases e
    exact main rfl rfl)
  simp only [List.length_zip,← he,min_self,Nat.add_zero] at ga pe lo tr
  have all := ((ga.append (by simpa only [zero_add] using pe)).append
    (by simpa only [zero_add] using lo)).append (by simpa only [zero_add] using tr)
  refine ⟨rfl,?_⟩
  rw [QuotientIdentityPlan.total,← cg,← cp,← cl,← ct,ga.1,pe.1,lo.1,tr.1]
  exact all

def Ready (δ : Fr r) (cs : ConstraintSystem (Fr r)) (l : Vm.Plan) : Prop :=
  ∃ es, Codegen.Report.entries δ cs l = .ok es ∧
    es.map (·.globalIndex) = List.range l.meta_.protocol.quotient.total

variable {δ : Fr r} {l : Vm.Plan}

theorem ready (h : quotientIdentityParts (frFieldCtx δ) (Arithmetic.labels cs) l.meta_ l.data = .ok parts)
    (hc : l.sortedSimple = parts.sortedSimple) :
    Ready δ cs l := by
  simp only [Ready,Codegen.Report.entries]
  cases ht : Descriptor.parts (frFieldCtx δ) (Arithmetic.labels cs) l.meta_ l.data with
  | error _ =>
    obtain ⟨_,_,es,e,s⟩ := from_parts h
    refine ⟨es,?_,by rw [List.range_eq_range']; exact s⟩
    rw [h,hc]; exact e
  | ok p =>
    obtain ⟨hp,_,ys,hy,hs⟩ := from_typed ht
    have he : l.sortedSimple = p.sortedSimple := hc.trans ((from_parts h).1.trans hp.symm)
    refine ⟨ys,?_,by rw [List.range_eq_range']; exact hs⟩
    rw [he]
    -- Both traversals number the same rows, but the ABI may erase payloads.
    exact hy

theorem ready_typed (h : Descriptor.parts (frFieldCtx δ) (Arithmetic.labels cs) l.meta_ l.data = .ok parts)
    (hc : l.sortedSimple = parts.sortedSimple) :
    Ready δ cs l := by
  obtain ⟨_,_,es,e,s⟩ := from_typed h
  refine ⟨es,?_,by rw [List.range_eq_range']; exact s⟩
  unfold Codegen.Report.entries
  rw [h,hc]
  exact e

#assert_axioms from_typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms ready_typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ordered.append [propext, Quot.sound] native []
#assert_axioms numbered [propext, Quot.sound] native []
#assert_axioms position [propext, Classical.choice, Quot.sound] native []
#assert_axioms main [propext] native []
#assert_axioms selector [propext] native []
#assert_axioms from_parts [propext, Classical.choice, Quot.sound] native []
#assert_axioms ready [propext, Classical.choice, Quot.sound] native []

end Manifest
end Midfall.CheckedGenerator.Coverage
