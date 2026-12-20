import Midfall.Compiler.Coverage.SyntaxParserRows
import Midfall.Compiler.Coverage.SyntaxBounds

/-! All interpolated parser counts fit a machine word, including each individual lookup row. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Parser
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
variable {ctx : PartialCtx} {pv : PlanView} {z : Flow.Site}
open Flow (headRaw endRaw squeezeRaw visitRaw optionalRaw rowRaw lookRaw fieldRaw cutRaw)
variable {n a k : Nat}

structure Fits (z : Flow.Site) : Prop where
  instances : z.n < 2^128
  advice : z.s.adv * 128 < 2^256
  multiplicities : z.s.chunks.length * 128 < 2^256
  perm : z.s.sets * 128 < 2^256
  rows : RowBounds z.offsets.lookups
  trash : z.s.trash * 128 < 2^256
  quotient : z.s.quotient * 128 < 2^256
  evals : z.s.evals.length * 32 < 2^256
  qevals : z.k * 32 < 2^256

theorem row_limits (ps : List (Nat × Nat)) (c : Nat)
    (hu : (ps.map Prod.snd).sum * 128 < 2^256) : RowBounds (WirePlan.rows ps c) := by
  induction ps generalizing c with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | cons p ps ih =>
    obtain ⟨i,n⟩ := p
    rw [List.map_cons,List.sum_cons] at hu
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hm
    · change n*128 < 2^256
      change (n + _)*128 < 2^256 at hu
      omega
    · exact ih _ (by omega) _ hm

theorem bounds (s : Small z) : Fits z := by
  have h := s.stop
  have hc := s.count
  unfold Flow.Site.stop Flow.Site.q Flow.Site.afterEval Flow.Site.afterCom at h
  rw [z.count,Flow.helpers] at h
  have hr (c : Nat) : RowBounds (WirePlan.rows z.s.indexed c) :=
    row_limits _ _ (by rw [Streams.indexed_snd]; omega)
  exact ⟨by omega,by omega,by omega,by omega,hr _,by omega,by omega,by omega,by omega⟩

structure Image (z : Flow.Site) (ctx : PartialCtx) : Prop where
  profile : Release ctx (z.s.adv * 128)
  instances : ctx.numInstances = z.n
  lookups : ctx.numLookups = z.s.chunks.length
  perm : ctx.numPermutationZs = z.s.sets
  grouped : ctx.lookupHPlusAcc = Flow.helpers z.s.chunks
  trash : ctx.numTrashcans = z.s.trash
  layout : ctx.proofLayout = z.offsets

#assert_axioms row_limits [propext, Classical.choice, Quot.sound] native []
#assert_axioms bounds [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Parser
