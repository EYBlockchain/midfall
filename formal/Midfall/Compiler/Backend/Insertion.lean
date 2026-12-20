import Midfall.Compiler.Backend.Roundtrip
import Midfall.Compiler.Stamp

/-!
Installing point preflight into a protected verifier. Disjoint names in
the original prefix let us move the insertion through the actual
constant inliner, with no re-evaluation of the full inlined AST.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Insertion

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM Midfall.Lowering.GenAst
open Source (Body Verifier bindVk)
open Solidity

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {a : Artifact} {v : Verifier} {m : Mode} {b : Bundle}

def head (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) (addr : U256) :=
  initial a.output addr ++ routines (viewOf gi a) ++ mainLocals

theorem headParts (h : Source.Linked a.output (target gi a) v) (addr : U256) :
    DisjointNames (constTableOf a.output.out.model) (head gi a addr) ∧
    closed a (head gi a addr) = (renderOf gi a.output).preBlock addr := by
  have hpre := pre_safe h addr
  rw [regroup] at hpre
  have e := (disjoint_append.mp (disjoint_append.mp (disjoint_append.mp hpre).1).1).1
  have f := (disjoint_append.mp e).1
  have g := (disjoint_append.mp f).1
  have ini : initial a.output addr = abiGuardBlock a.output.out.model ++
      wrapperLocals a.output.out.model addr 0 ++ mainGuardBlock := by
    rw [initial, h.wrapper]
  refine ⟨e,?_⟩
  rw [closed,head,cut f,cut g,ini]
  rfl

def rest (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Body :=
  let pv := viewOf gi b.base
  emitVkLoading pv ++ emitTranscriptParser pv ++ Weights.emit pv ++
    Direct.Structured.guardBody b.pieces ++ numerator b.base ++
    emitQuotientLin pv ++ remainder pv

variable [DecidableEq G₂]

theorem inlined (h : Protected gi m b)
    (pin : Source.pins b.base.output v)
    (hf : v.first = abiGuardBlock b.base.output.out.model) (hs : v.second = b.stampedMain gi)
    (addr : U256) : v.body addr = b.stampedProgram gi addr := by
  obtain ⟨w,hw⟩ := h.source.source
  obtain ⟨u,hu,up,uf,us⟩ := h.parsed
  obtain ⟨u',hu',hb⟩ := h.program addr
  cases Option.some.inj (hu.symm.trans hu')
  have eu : u.first ++ bindVk addr ++ u.second = head gi b.base addr ++ rest gi b := by
    simp only [uf,us,Bundle.main,Weights.before,head,initial,routines,rest,List.append_assoc]
  have ev : v.first ++ bindVk addr ++ v.second =
      head gi b.base addr ++ (PointCheck.body (viewOf gi b.base) ++ rest gi b) := by
    simp only [hf,hs,Bundle.stampedMain,head,initial,rest,List.append_assoc]
  obtain ⟨hd,he⟩ := headParts hw addr
  unfold closed at he
  have safe : DisjointNames (constTableOf b.base.output.out.model) (PointCheck.body (viewOf gi b.base)) := by
    intro x hx
    change x ∈ ([] : List String) at hx
    cases hx
  rw [Source.Verifier.body,eu,up.2.2.2.2.1,cut hd,he,Bundle.program] at hb
  have hu' := List.append_cancel_left hb
  rw [Source.Verifier.body,ev,pin.2.2.2.2.1,cut hd,he,cut safe,PointCheck.closed,hu']
  rfl

omit [DecidableEq G₂] in
private theorem agree {src : Bytes}
    (p : Source.verifier src = some v) (pin : Source.pins b.base.output v)
    (hf : v.first = abiGuardBlock b.base.output.out.model) (hs : v.second = b.stampedMain gi)
    (hb : v.body 0 = b.stampedProgram gi 0) : b.matchesStamp gi src = true := by
  simp only [Bundle.matchesStamp,p,Source.compare,decide_eq_true pin,hf,hs,hb,
    Lex.eq_body,Bool.and_self]

theorem verified (h : Protected gi m b) (slots : Slots b.base.output)
    (p : Source.verifier (b.stamped gi).1 = some v) (pin : Source.pins b.base.output v)
    (hf : v.first = abiGuardBlock b.base.output.out.model) (hs : v.second = b.stampedMain gi) :
    verifyStamp gi b = true := by
  have he := agree (b := b) (gi := gi) p pin hf hs (inlined h pin hf hs 0)
  rw [verifyStamp,he,decide_eq_true slots]
  rfl

#assert_axioms inlined [propext, Classical.choice, Quot.sound] native []
#assert_axioms verified [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Insertion
