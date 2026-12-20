import Midfall.Compiler.Coverage.Flow.Site

/-! Concrete fuel and cursor arithmetic for the complete generated proof parser. -/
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

namespace Site
variable {z : Site}

theorem Fits.bounds (h : z.Fits) :
    z.v < cap ∧ z.t+7040 < cap ∧ buf+z.beginN+128*z.s.adv < cap ∧
    buf+32+128*(z.s.commitments.length+2)+32*(z.s.evals.length+z.k) < cap := by
  have high := h.memory
  have hv := z.v_le
  have he := z.evals_le
  have hs := z.start_bound
  have hw := z.whole_bound
  unfold edge at high
  omega

theorem Fits.phase₁ (h : z.Fits) :
    Phase buf (30*z.s.commitments.length+128) z.pc z.beginN z.afterTrash 32 z.first z.trace := by
  obtain ⟨_,ht,ha,hb⟩ := h.bounds
  have hc := z.count
  have hp := h.abi
  have hm := h.memory
  simp only [stop,q,afterEval,afterCom] at hp
  simp only [edge] at hm
  have hz : z.afterTrash < cap := by have := z.afterCom_eq; unfold afterCom at this; omega
  simp only [afterTrash,afterGroups,afterPerm,afterMult,afterAdvice] at hz
  have h1 := Phase.g1 (x := "advice_walk") (tm := buf) (p := z.pc) (n := z.beginN)
    (k := z.s.adv) (d := z.a) (by decide) (by decide) (by omega) ha (by omega)
  have h2 := Phase.challenge (tm := buf) (n := z.beginN+128*z.s.adv)
    (a := z.t) z.afterAdvice (by decide) (by omega) (by omega)
  have h3 := Phase.optional_g1 (x := "lookup_m_walk") (tm := buf) (p := z.afterAdvice)
    (n := 32) (k := z.s.chunks.length) (a := z.mult) (by decide) (by decide)
    (by unfold afterAdvice; omega) (by omega) (by unfold mult; omega)
  have h4 := Phase.challenge (tm := buf) (n := 32+128*z.s.chunks.length)
    (a := z.t+32) z.afterMult (by decide) (by omega) (by omega)
  have h5 := Phase.challenge (tm := buf) (n := 32)
    (a := z.t+64) z.afterMult (by decide) (by decide) (by omega)
  have h6 := Phase.optional_g1 (x := "perm_z_walk") (tm := buf) (p := z.afterMult)
    (n := 32) (k := z.s.sets) (a := z.perm) (by decide) (by decide)
    (by unfold afterMult afterAdvice; omega) (by omega) (by unfold perm mult; omega)
  have h7 := Phase.lookups_run (tm := buf) (p := z.afterPerm)
    (n := 32+128*z.s.sets) (ns := z.s.chunks) (a := z.helper) (b := z.prod)
    (by unfold afterPerm afterMult afterAdvice; omega) (by omega)
    (by unfold helper perm mult; unfold helpers at hc; omega)
    (by unfold prod helper perm mult; unfold helpers at hc; omega)
  have h8 := Phase.challenge (tm := buf) (n := 32+128*z.s.sets+128*helpers z.s.chunks)
    (a := z.t+96) z.afterGroups (by decide) (by omega) (by omega)
  have h9 := Phase.optional_g1 (x := "trashcan_walk") (tm := buf) (p := z.afterGroups)
    (n := 32) (k := z.s.trash) (a := z.trash) (by decide) (by decide)
    (by unfold afterGroups afterPerm afterMult afterAdvice; omega) (by omega)
    (by unfold trash prod helper perm mult; unfold helpers at hc; omega)
  have h10 := Phase.challenge (tm := buf) (n := 32+128*z.s.trash)
    (a := z.t+128) z.afterTrash (by decide) (by omega) (by omega)
  have hr := ((((((((h1.join h2).join h3).join h4).join h5).join h6).join h7).join h8).join h9).join h10
  simp only [first,trace,List.append_assoc,List.cons_append,
    List.nil_append] at hr ⊢
  exact hr.more (by unfold helpers at hc; omega)

theorem Fits.phase₂ (h : z.Fits) :
    Phase buf (z.s.quotient+z.s.evals.length+50) z.afterTrash 32 z.afterEval
      (32+32*z.s.evals.length) z.second z.algebra := by
  obtain ⟨_,ht,_,hb⟩ := h.bounds
  have hc := z.count
  have hp := h.abi
  have hm := h.memory
  have he := z.evals_le
  have hq := z.edge_eq
  simp only [stop,q,afterEval] at hp
  have h1 := Phase.g1 (x := "quotient_walk") (tm := buf) (p := z.afterTrash)
    (n := 32) (k := z.s.quotient) (d := z.quotient) (by decide) (by decide)
    (by rw [z.afterCom_eq]; omega) (by omega) (by omega)
  rw [z.afterCom_eq] at h1
  have h2 := Phase.challenge (tm := buf) (n := 32+128*z.s.quotient)
    (a := z.t+160) z.afterCom (by decide) (by omega) (by omega)
  have h3 := Phase.fields (tm := buf) (p := z.afterCom) (n := 32) (d := z.evals)
    (k := z.s.evals.length) (by omega) (by omega) (by unfold evals; unfold edge at hm; omega)
  exact (h1.join (h2.join h3)).more (by omega)

theorem Fits.phase₃ (h : z.Fits) :
    Phase buf (z.k+55) z.afterEval (32+32*z.s.evals.length) z.stop 160 z.last z.pcs := by
  obtain ⟨_,ht,_,hb⟩ := h.bounds
  have hp := h.abi
  simp only [stop,q] at hp
  have h1 := Phase.challenge (tm := buf) (n := 32+32*z.s.evals.length)
    (a := z.t+192) z.afterEval (by decide) (by omega) (by omega)
  have h2 := Phase.challenge (tm := buf) (n := 32)
    (a := z.t+224) z.afterEval (by decide) (by decide) (by omega)
  have h3 := Phase.absorb (tm := buf) (n := 32) (d := z.t+320) (p := z.afterEval)
    (by decide) (by omega) (by omega)
  have h4 := Phase.cut (tm := buf) (n := 160) (d := z.t+256) (a := z.t+6432)
    (by decide) (by decide) (by omega) (by omega) z.q
  have h5 := Phase.qfields (tm := buf) (n := 32) (p := z.q) (k := z.k)
    (by unfold q; omega) (by omega)
  have h6 := Phase.challenge (tm := buf) (n := 32+32*z.k)
    (a := z.t+288) (z.q+32*z.k) (by decide) (by omega) (by omega)
  have h7 := Phase.absorb (tm := buf) (p := z.q+32*z.k) (n := 32) (d := z.t+448)
    (by decide) (by unfold q; omega) (by omega)
  exact (h1.join (h2.join (h3.join (h4.join (h5.join (h6.join h7)))))).more (by omega)

def cost (z : Site) := z.n + 31*z.s.commitments.length + z.s.evals.length + z.k + 260

theorem Fits.run (h : z.Fits) (acc : Bool) (err : Block) :
    ∃ ys : Vars, Clear ys ∧ Steps buf z.cost (base acc []) (z.code err)
      (frame buf z.stop 160 acc z.positions ys) z.events := by
  have h0 := intro_ok acc z.pc (tm := buf) (k := z.n)
    (by have := z.start_bound; have := h.bounds.1; unfold beginN at *; omega) h.bounds.1 h.abi
  have h1 := h.phase₁.join (h.phase₂.join h.phase₃)
  obtain ⟨ys,hy,hr⟩ := h1 acc z.positions [] clear_nil
  refine ⟨ys,hy,?_⟩
  have h2 := close_ok (tm := buf) (p := z.stop) (a := 160) (acc := acc) (ps := z.positions) hy err
  exact (append h0 (append hr.run h2)).change
    (by unfold cost; have := z.count; omega) rfl (by rw [events,List.append_assoc]; rfl)

end Site

#assert_axioms Site.Fits.run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
