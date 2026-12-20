import Midfall.Compiler.Coverage.SyntaxMapLine
import Midfall.Compiler.Coverage.SyntaxRawBlock

/-! The actual constant inliner agrees with structural substitution for any well-typed region. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {u x : String} {a sh xs ys : Names} {γ δ : Ctx} {cs : Table} {b : Body} {s : S}

variable {d n : Nat}

theorem map_seq (ih : MapScan d a) (h : Bridge a γ δ) (hl : Local sh)
    (hs : seq d a γ b = true) (n : Nat) :
    (inlineScan n δ.constants sh b).blks = mapRaw n δ.constants b := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold seq at hs
    induction b generalizing γ δ sh with
    | nil => rfl
    | cons s b ind =>
      rw [spine,Bool.and_eq_true] at hs
      have hline := (lift_line (nested d a) h hl hs.1).safe
      have ht := ind (h.after hline) (hl.append hline) hs.2
      have hc : (δ.after s).constants = δ.constants := by cases s <;> rfl
      rw [hc] at ht
      rw [scan_cons,raw_cons]
      exact congrArg₂ List.cons (map_line ih h hl hs.1 n) ht

theorem map_scan (d : Nat) (a : Names) : MapScan d a := by
  induction d with
  | zero =>
    intro _ _ _ _ _ _ _ hs
    cases hs
  | succ d ih =>
    intro γ δ sh b n h hl hs
    rw [region_eq] at hs
    exact map_seq ih (h.enter b) hl hs.2 n

theorem local_bridge (hs : Supply a cs) (hg : Local γ.vars) : Bridge a γ (put γ cs) := by
  refine ⟨hs,hg,fun _ => id,?_,fun _ _ => id,rfl,rfl,rfl⟩
  intro x hx
  simp only [put,Ctx.used,List.mem_append]
  exact fun hz => Or.inl (hz.resolve_right (hs.disjoint _ hx))

theorem raw_scan (hs : Supply a cs) (hg : Local γ.vars) (ht : region d a γ b = true)
    (hl : Local sh) (n : Nat) : (inlineScan n cs sh b).blks = mapRaw n cs b :=
  map_scan d a n (local_bridge hs hg) hl ht

theorem mapRaw_eq (hs : Supply a cs) (hg : Local γ.vars) (ht : region d a γ b = true) :
    Inline.inlineContractConstants cs b = mapRaw 64 cs b :=
  raw_scan hs hg ht (sh := []) rfl 64

theorem raw_seq (hs : Supply a cs) (hg : Local γ.vars) (ht : seq d a γ b = true)
    (hl : Local sh) (n : Nat) : (inlineScan n cs sh b).blks = mapRaw n cs b :=
  map_seq (map_scan d a) (local_bridge hs hg) hl ht n

theorem mapSeq_eq (hs : Supply a cs) (hg : Local γ.vars) (ht : seq d a γ b = true) :
    Inline.inlineContractConstants cs b = mapRaw 64 cs b :=
  raw_seq hs hg ht (sh := []) rfl 64

#assert_axioms map_seq [propext, Classical.choice, Quot.sound] native []
#assert_axioms map_scan [propext, Classical.choice, Quot.sound] native []
#assert_axioms local_bridge [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_scan [propext, Classical.choice, Quot.sound] native []
#assert_axioms mapRaw_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_seq [propext, Classical.choice, Quot.sound] native []
#assert_axioms mapSeq_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
