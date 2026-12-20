import Midfall.Compiler.Backend.Capture
import Midfall.Compiler.Backend.Spine

/-!
Kernel scope validation of the fixture through each of the source
rewrites. The three versions of each verifier have identical function
prototypes, so their checks can share proofs of unchanged sections.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Example

open Midfall Midfall.Generator


open Midfall.Lowering Midfall.Lowering.GenAst
open Source (Verifier Body)
open Midfall.LoweringV2 Midfall.CheckedGenerator.Backend.Lex

set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

private def helpers := mainGuardBlock ++ pieces.helpers
private def locals := emitAccumulatorHelpers ++ mainLocals
private def points (m : Edition) : Body := if m = .stamped then pieces.point else []
private def reads := pieces.load ++ pieces.transcript
private def lag (m : Edition) : Body :=
  if m = .base then pieces.lagrange else pieces.repaired ++ pieces.guard
private def numerator (z : Specific) := z.numerator ++ pieces.linear
private def finish := pieces.pairing ++ pieces.trace

private theorem unpack (z : Specific) (m : Edition) :
    z.second m = helpers ++ (locals ++ (points m ++ (reads ++
      (lag m ++ (numerator z ++ (pieces.pcs ++ finish)))))) := by
  simp only [Specific.second,helpers,locals,points,reads,lag,numerator,finish,List.append_assoc]

private def start (z : Specific) := initialFrame (z.verifier .base)
private def f1 (z : Specific) := (start z).after helpers
private def f2 (z : Specific) := (f1 z).after locals
private def f3 (z : Specific) := (f2 z).after reads
private def f4 (z : Specific) := (f3 z).after (lag .base)
private def f5 (z : Specific) := (f4 z).after (numerator z)
private def f6 (z : Specific) := (f5 z).after pieces.pcs

private theorem chain {f f₁ f₂ f₃ f₄ f₅ f₆ : Frame}
    {a b c d e r s t : Body}
    (h1 : quickChunk.val f a = true) (h2 : quickChunk.val f₁ b = true)
    (h3 : quickChunk.val f₂ c = true) (h4 : quickChunk.val f₂ d = true)
    (h5 : quickChunk.val f₃ e = true) (h6 : quickChunk.val f₄ r = true)
    (h7 : quickChunk.val f₅ s = true) (h8 : quickChunk.val f₆ t = true)
    (e1 : f.after a = f₁) (e2 : f₁.after b = f₂) (e3 : f₂.after c = f₂)
    (e4 : f₂.after d = f₃) (e5 : f₃.after e = f₄) (e6 : f₄.after r = f₅) (e7 : f₅.after s = f₆) :
    chunk f (a ++ (b ++ (c ++ (d ++ (e ++ (r ++ (s ++ t))))))) = true := by
  rw [← quickChunk.property] at h1 h2 h3 h4 h5 h6 h7 h8
  simp only [chunk_append,Bool.and_eq_true,e1,e2,e3,e4,e5,e6,e7]
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩

private theorem bridge {v : Verifier} {g : Frame} {b : Body}
    (e : initialFrame v = g) (hb : v.second = b) (hc : chunk g b = true) :
    chunk (initialFrame v) v.second = true := by rw [e,hb,hc]

private theorem explicitScope (x : Source.Header) (a b c : Body)
    (h : quickPrep.val ⟨x,a,b,c⟩ = true) (hp : quickClean.val x.constants a = true)
    (hf : quickClean.val x.constants b = true)
    (hc : chunk (initialFrame ⟨x,a,b,c⟩) c = true) :
    Source.wellScoped ⟨x,a,b,c⟩ = true := staged _ h hp hf hc

private theorem from_parts (z : Specific) (m : Edition)
    (same : initialFrame (z.verifier m) = start z)
    (same2 : (f2 z).after (points m) = f2 z)
    (same4 : (f3 z).after (lag m) = f4 z)
    (h0 : quickPrep.val (z.verifier m) = true)
    (hp : quickClean.val z.head.constants pieces.probe = true)
    (hf : quickClean.val z.head.constants pieces.first = true)
    (h1 : quickChunk.val (start z) helpers = true)
    (h2 : quickChunk.val (f1 z) locals = true)
    (h3 : quickChunk.val (f2 z) (points m) = true)
    (h4 : quickChunk.val (f2 z) reads = true)
    (h5 : quickChunk.val (f3 z) (lag m) = true)
    (h6 : quickChunk.val (f4 z) (numerator z) = true)
    (h7 : quickChunk.val (f5 z) pieces.pcs = true)
    (h8 : quickChunk.val (f6 z) finish = true) :
    Source.wellScoped (z.verifier m) = true := by
  exact explicitScope z.head pieces.probe pieces.first (z.second m) h0 hp hf (bridge same (unpack z m)
    (chain h1 h2 h3 h4 h5 h6 h7 h8 rfl rfl same2 rfl same4 rfl rfl))


private theorem q_start (m : Edition) :
    initialFrame (vm.verifier m) = start vm := by cases m <;> rfl

private theorem q_f2 (m : Edition) : (f2 vm).after (points m) = f2 vm := by cases m <;> rfl

private theorem q_f4 (m : Edition) : (f3 vm).after (lag m) = f4 vm := by cases m <;> rfl

private theorem q_base : quickPrep.val (vm.verifier .base) = true := by
  decide +kernel

private theorem q_guarded : quickPrep.val (vm.verifier .guarded) = true := by
  decide +kernel

private theorem q_stamped : quickPrep.val (vm.verifier .stamped) = true := by
  decide +kernel

private theorem q_probe : quickClean.val vm.head.constants pieces.probe = true := by
  decide +kernel

private theorem q_first : quickClean.val vm.head.constants pieces.first = true := by
  decide +kernel

private theorem q_helpers : quickChunk.val (start vm) helpers = true := by
  decide +kernel

private theorem q_locals : quickChunk.val (f1 vm) locals = true := by
  decide +kernel

private theorem q_points : quickChunk.val (f2 vm) (points .stamped) = true := by
  decide +kernel

private theorem q_reads : quickChunk.val (f2 vm) reads = true := by
  decide +kernel

private theorem q_lag : quickChunk.val (f3 vm) (lag .base) = true := by
  decide +kernel

private theorem q_repair : quickChunk.val (f3 vm) (lag .stamped) = true := by
  decide +kernel

private theorem q_numerator : quickChunk.val (f4 vm) (numerator vm) = true := by
  decide +kernel

private theorem q_pcs : quickChunk.val (f5 vm) pieces.pcs = true := by
  decide +kernel

private theorem q_finish : quickChunk.val (f6 vm) finish = true := by
  decide +kernel

set_option maxHeartbeats 130000 in
theorem q_scope (m : Edition) : Source.wellScoped (vm.verifier m) = true := by
  refine from_parts vm m (q_start m) (q_f2 m) (q_f4 m) ?_ q_probe q_first q_helpers
    q_locals ?_ q_reads ?_ q_numerator q_pcs q_finish
  · cases m
    · exact q_base
    · exact q_guarded
    · exact q_stamped
  · cases m
    · rfl
    · rfl
    · exact q_points
  · cases m
    · exact q_lag
    · exact q_repair
    · exact q_repair

#assert_axioms q_scope [propext, Classical.choice, Quot.sound] native []


private theorem d_start (m : Edition) :
    initialFrame (direct.verifier m) = start direct := by cases m <;> rfl

private theorem d_f2 (m : Edition) : (f2 direct).after (points m) = f2 direct := by cases m <;> rfl

private theorem d_f4 (m : Edition) : (f3 direct).after (lag m) = f4 direct := by cases m <;> rfl

private theorem d_base : quickPrep.val (direct.verifier .base) = true := by
  decide +kernel

private theorem d_guarded : quickPrep.val (direct.verifier .guarded) = true := by
  decide +kernel

private theorem d_stamped : quickPrep.val (direct.verifier .stamped) = true := by
  decide +kernel

private theorem d_probe : quickClean.val direct.head.constants pieces.probe = true := by
  decide +kernel

private theorem d_first : quickClean.val direct.head.constants pieces.first = true := by
  decide +kernel

private theorem d_helpers : quickChunk.val (start direct) helpers = true := by
  decide +kernel

private theorem d_locals : quickChunk.val (f1 direct) locals = true := by
  decide +kernel

private theorem d_points : quickChunk.val (f2 direct) (points .stamped) = true := by
  decide +kernel

private theorem d_reads : quickChunk.val (f2 direct) reads = true := by
  decide +kernel

private theorem d_lag : quickChunk.val (f3 direct) (lag .base) = true := by
  decide +kernel

private theorem d_repair : quickChunk.val (f3 direct) (lag .stamped) = true := by
  decide +kernel

private theorem d_numerator : quickChunk.val (f4 direct) (numerator direct) = true := by
  decide +kernel

private theorem d_pcs : quickChunk.val (f5 direct) pieces.pcs = true := by
  decide +kernel

private theorem d_finish : quickChunk.val (f6 direct) finish = true := by
  decide +kernel

set_option maxHeartbeats 130000 in
theorem d_scope (m : Edition) : Source.wellScoped (direct.verifier m) = true := by
  refine from_parts direct m (d_start m) (d_f2 m) (d_f4 m) ?_ d_probe d_first d_helpers
    d_locals ?_ d_reads ?_ d_numerator d_pcs d_finish
  · cases m
    · exact d_base
    · exact d_guarded
    · exact d_stamped
  · cases m
    · rfl
    · rfl
    · exact d_points
  · cases m
    · exact d_lag
    · exact d_repair
    · exact d_repair

#assert_axioms d_scope [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Example
