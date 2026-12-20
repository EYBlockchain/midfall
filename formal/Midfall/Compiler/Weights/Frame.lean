import Midfall.Compiler.Weights.Save

/-! Output frame. All world fields, calldata and halt status persist.
Only the contiguous scratch range and the six output cells may change.
The byte-level result also transports arbitrary live VK and PCS slices. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun restore)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst (yop yvar ylit yexpr ylet yset ysetN yif yfor ycall)
open Direct (word num heap number_eval)
open Opening (store Frame)
open Source (Body)

variable {c : ExternalCalls} {gas : ExternalGas} {f : FunEnv (Dialect c gas)}
    {V : VEnv (Dialect c gas)} {s : EvmState} {w : Config} {p q i : Nat}
    {x xn omega base weight common value : FrR}

open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV3 (payloadWord)

variable {G : Type} {vk : VerifyingKey FrR G} {l : Vm.Plan} {pv : PlanView} {cs : Source.Table}
    {tr : Trace G} {alg : Algebra G} {inst : Array FrR} {t u : EvmState}

structure HeaderMemory (vk : VerifyingKey FrR G) (w : Config) (s : EvmState) : Prop where
  weight : heap s w.weight = frWord vk.domain.barycentricWeight
  omega : heap s w.omega = frWord vk.domain.omega
  first : heap s w.first = frWord (vk.domain.omegaInv ^ w.m)

theorem Checked.header_memory (h : Checked vk l pv cs)
    (hw : heap s (pn l.memory.vkMptr+96) = payloadWord pv 3)
    (ho : heap s (pn l.memory.vkMptr+128) = payloadWord pv 4)
    (hf : heap s (pn l.memory.vkMptr+192) = payloadWord pv 6) :
    HeaderMemory vk (config l pv) s :=
  ⟨hw.trans h.header.1,ho.trans h.header.2.1,hf.trans h.header.2.2⟩

structure Changed (w : Config) (s t : EvmState) : Prop extends Frame s t where
  outside : ∀ i, w.free i 1 → t.memory i = s.memory i

theorem Changed.combine (h1 : Writes s u w.scratch w.limit) (h2 : Writes u t w.out (w.out+192)) :
    Changed w s t := by
  refine ⟨h1.toFrame.trans h2.toFrame,?_⟩
  rintro i ⟨ho,hs⟩
  exact (h2.outside i (by omega)).trans (h1.outside i (by omega))

theorem Config.free.sub {len : Nat} (h : w.free p len) {q n : Nat}
    (hl : p ≤ q) (hh : q+n ≤ p+len) : w.free q n := by
  unfold Config.free at *
  omega

theorem Changed.word (h : Changed w s t) {a : Nat} (hd : w.free a 32) :
    heap t a = heap s a :=
  Yul.Word.loadWord_congr _ _ _ fun i hi => h.outside (a+i) (hd.sub (by omega) (by omega))

theorem Changed.bytes (h : Changed w s t) {a n : Nat} (hd : w.free a n) :
    bytesAt t a n = bytesAt s a n := by
  unfold bytesAt readBytes
  congr 2
  exact List.map_congr_left fun i hi =>
    h.outside (a+i) (hd.sub (by omega) (by have := List.mem_range.mp hi; omega))

theorem Changed.live (h : Changed (config l pv) s t) (hc : Checked vk l pv cs)
    {a n : Nat} (hm : (a,n) ∈ regions vk l pv) :
    bytesAt t a n = bytesAt s a n := h.bytes (hc.protect _ hm)

theorem Changed.transcript (h : Changed (config l pv) s t) (hc : Checked vk l pv cs)
    (hlen : (evaluations vk alg).length = NativeSchedule.evalCount vk)
    (hs : TranscriptMemory vk l tr alg s) : TranscriptMemory vk l tr alg t := by
  have keep (p : Nat) (hmem : (p,32) ∈ regions vk l pv) := h.word (a := p) (hc.protect _ hmem)
  refine ⟨(keep _ (by simp [regions])).trans hs.x,
    (keep _ (by simp [regions])).trans hs.beta,
    (keep _ (by simp [regions])).trans hs.gamma,
    (keep _ (by simp [regions])).trans hs.theta,
    (keep _ (by simp [regions])).trans hs.trash,
    (keep _ (by simp [regions])).trans hs.y,?_⟩
  intro i v hi
  have hpos := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hi',_⟩ := hpos
  rw [hlen] at hi'
  have hf : (config l pv).free (pn l.memory.reversedEvalsMptr) (32*NativeSchedule.evalCount vk) :=
    hc.protect (pn l.memory.reversedEvalsMptr,32*NativeSchedule.evalCount vk) (by simp [regions])
  exact (h.word (hf.sub (by omega) (by omega))).trans (hs.evals i v hi)

structure Written (w : Config) (x xn : FrR) (vk : VerifyingKey FrR G)
    (inst : Array FrR) (s t : EvmState) : Prop where
  frame : Changed w s t
  outputs : ∃ tri, lagrangeTriple vk x xn = .ok tri ∧
    stored t w.out (outputs xn tri (publicValue vk x xn inst))

theorem Written.algebra (h : Written (config l pv) alg.x alg.xn vk inst s t)
    (hc : Checked vk l pv cs)
    (hlen : (evaluations vk alg).length = NativeSchedule.evalCount vk)
    (hs : TranscriptMemory vk l tr alg s) : AlgebraMemory vk l tr alg inst t := by
  obtain ⟨tri,hn,hv⟩ := h.outputs
  have htr := h.frame.transcript hc hlen hs
  obtain ⟨hi,hl,hb,h0,hp⟩ := hc.outputs
  simp only [Weights.outputs,stored_cons] at hv
  obtain ⟨hx,hinv,hL,hB,hZ,hI,_⟩ := hv
  exact ⟨htr,hx,by rw [hi]; exact hinv,by rw [hp]; exact hI,
    tri,hn,by rw [hl]; exact hL,by rw [hb]; exact hB,by rw [h0]; exact hZ⟩

#assert_axioms Changed.word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Changed.bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Changed.transcript [propext, Classical.choice, Quot.sound] native []
#assert_axioms Written.algebra [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

