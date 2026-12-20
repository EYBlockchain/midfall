import Midfall.Compiler.Coverage.SyntaxParserSurface
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.Flow.Raw

/-! Separate the fixed transcript stages from optional families and the per-lookup loop. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Parser
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst
set_option maxRecDepth 32768
set_option maxHeartbeats 2300000
variable {ctx : PartialCtx} {pv : PlanView} {z : Flow.Site}
open Flow (headRaw endRaw squeezeRaw visitRaw optionalRaw rowRaw lookRaw fieldRaw cutRaw)
variable {n a k : Nat}

def opening := template_run% surface [0,19]
def count := template_run% surface [19,20]
def challenges := template_run% surface [20,21]
def permutation := template_run% surface [21,22]
def lookups := template_run% surface [22,23]
def trashValue := template_run% surface [23,24]
def trash := template_run% surface [24,25]
def late := template_run% surface [25,60]

private theorem group (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 : String) :
    x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ (x6 ++ x7 ++ x8 ++ x9 ++ x10 ++ x11 ++ x12 ++ x13 ++ x14 ++ x15 ++ x16 ++ x17) ++
      x18 ++ x19 ++ x20 ++ x21 ++ x22 ++ x23 ++ x24 ++ x25 ++ x26 ++ x27 ++ x28 ++ x29 ++ x30 ++ x31 ++ x32 ++ x33 ++ x34 ++ x35 ++ x36 ++ x37 ++
      x38 ++ x39 ++ x40 ++ x41 ++ x42 ++ x43 ++ x44 ++ x45 ++ x46 ++ x47 ++ x48 ++ x49 ++ x50 ++ x51 ++ x52 ++ x53 ++ x54 ++ x55 ++ x56 ++ x57 ++ x58 ++ x59 =
    (x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7 ++ x8 ++ x9 ++ x10 ++ x11 ++ x12 ++ x13 ++ x14 ++ x15 ++ x16 ++ x17 ++ x18) ++ x19 ++ x20 ++ x21 ++ x22 ++ x23 ++ x24 ++
      (x25 ++ x26 ++ x27 ++ x28 ++ x29 ++ x30 ++ x31 ++ x32 ++ x33 ++ x34 ++ x35 ++ x36 ++ x37 ++ x38 ++ x39 ++ x40 ++ x41 ++ x42 ++ x43 ++ x44 ++ x45 ++ x46 ++ x47 ++ x48 ++ x49 ++ x50 ++ x51 ++ x52 ++ x53 ++ x54 ++ x55 ++ x56 ++ x57 ++ x58 ++ x59) := by simp only [String.append_assoc]

theorem split_text (ctx : PartialCtx) (a : Nat) :
    surface.val ctx a = opening ctx a ++
      count ctx a ++
      challenges ctx a ++
      permutation ctx a ++
      lookups ctx a ++
      trashValue ctx a ++
      trash ctx a ++
      late ctx a := by
  exact group
    ((template_run% surface [0,1]) ctx a)
    ((template_run% surface [1,2]) ctx a)
    ((template_run% surface [2,3]) ctx a)
    ((template_run% surface [3,4]) ctx a)
    ((template_run% surface [4,5]) ctx a)
    ((template_run% surface [5,6]) ctx a)
    ((template_run% surface [6,7]) ctx a)
    ((template_run% surface [7,8]) ctx a)
    ((template_run% surface [8,9]) ctx a)
    ((template_run% surface [9,10]) ctx a)
    ((template_run% surface [10,11]) ctx a)
    ((template_run% surface [11,12]) ctx a)
    ((template_run% surface [12,13]) ctx a)
    ((template_run% surface [13,14]) ctx a)
    ((template_run% surface [14,15]) ctx a)
    ((template_run% surface [15,16]) ctx a)
    ((template_run% surface [16,17]) ctx a)
    ((template_run% surface [17,18]) ctx a)
    ((template_run% surface [18,19]) ctx a)
    ((template_run% surface [19,20]) ctx a)
    ((template_run% surface [20,21]) ctx a)
    ((template_run% surface [21,22]) ctx a)
    ((template_run% surface [22,23]) ctx a)
    ((template_run% surface [23,24]) ctx a)
    ((template_run% surface [24,25]) ctx a)
    ((template_run% surface [25,26]) ctx a)
    ((template_run% surface [26,27]) ctx a)
    ((template_run% surface [27,28]) ctx a)
    ((template_run% surface [28,29]) ctx a)
    ((template_run% surface [29,30]) ctx a)
    ((template_run% surface [30,31]) ctx a)
    ((template_run% surface [31,32]) ctx a)
    ((template_run% surface [32,33]) ctx a)
    ((template_run% surface [33,34]) ctx a)
    ((template_run% surface [34,35]) ctx a)
    ((template_run% surface [35,36]) ctx a)
    ((template_run% surface [36,37]) ctx a)
    ((template_run% surface [37,38]) ctx a)
    ((template_run% surface [38,39]) ctx a)
    ((template_run% surface [39,40]) ctx a)
    ((template_run% surface [40,41]) ctx a)
    ((template_run% surface [41,42]) ctx a)
    ((template_run% surface [42,43]) ctx a)
    ((template_run% surface [43,44]) ctx a)
    ((template_run% surface [44,45]) ctx a)
    ((template_run% surface [45,46]) ctx a)
    ((template_run% surface [46,47]) ctx a)
    ((template_run% surface [47,48]) ctx a)
    ((template_run% surface [48,49]) ctx a)
    ((template_run% surface [49,50]) ctx a)
    ((template_run% surface [50,51]) ctx a)
    ((template_run% surface [51,52]) ctx a)
    ((template_run% surface [52,53]) ctx a)
    ((template_run% surface [53,54]) ctx a)
    ((template_run% surface [54,55]) ctx a)
    ((template_run% surface [55,56]) ctx a)
    ((template_run% surface [56,57]) ctx a)
    ((template_run% surface [57,58]) ctx a)
    ((template_run% surface [58,59]) ctx a)
    ((template_run% surface [59,60]) ctx a)

#assert_axioms split_text [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Parser
