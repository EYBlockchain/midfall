import Midfall.Compiler.Coverage.SyntaxQvmSurface
import Midfall.Compiler.Coverage.SyntaxProject
import Midfall.Compiler.Coverage.SyntaxSpan

/-! Split the actual template into lexical regions. Every part is taken
from the same renderer and recomposed by the equation below. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Qvm

open Midfall Midfall.Generator Midfall.Lowering
open GenAst PlanNew
open Direct (Write)
open Source (Body Toks)
open YulSemantics (Stmt Literal)
open YulSemantics.EVM

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

namespace Surface

def start := template_run% surface [0,8]
def zeroing := template_run% surface [8,9]
def registers := template_run% surface [9,15]
def legend := template_run% surface [15,27]
def before := template_run% surface [27,29]
def pushConst := template_run% surface [29,30]
def pushMemLiteral := template_run% surface [30,31]
def pushMemToken := template_run% surface [31,32]
def pushMemTokenOffset := template_run% surface [32,33]
def add := template_run% surface [33,34]
def mul := template_run% surface [34,35]
def neg := template_run% surface [35,36]
def permutation := template_run% surface [36,37]
def lookup := template_run% surface [37,38]
def main := template_run% surface [38,39]
def selector := template_run% surface [39,40]
def after := template_run% surface [40,43]
def trash := template_run% surface [43,44]
def tail := template_run% surface [44,45]
def result := template_run% surface [45,49]

def prefixText (c : PartialCtx) (p : QuotientProgram) (a : Replies) :=
  start c p a ++ zeroing c p a ++ registers c p a ++ legend c p a ++ before c p a

def branchText (c : PartialCtx) (p : QuotientProgram) (a : Replies) :=
  pushConst c p a ++
  pushMemLiteral c p a ++
  pushMemToken c p a ++
  pushMemTokenOffset c p a ++
  add c p a ++
  mul c p a ++
  neg c p a ++
  permutation c p a ++
  lookup c p a ++
  main c p a ++
  selector c p a

def suffixText (c : PartialCtx) (p : QuotientProgram) (a : Replies) :=
  after c p a ++ trash c p a ++ tail c p a ++ result c p a

private theorem group (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 : String) :
    x0 ++ (x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7 ++ x8 ++ x9 ++ x10 ++ x11 ++ x12 ++ x13 ++ x14 ++ x15 ++ x16 ++ x17 ++ x18 ++ x19 ++ x20 ++ x21 ++ x22 ++ x23 ++ x24 ++ x25 ++ x26 ++ x27 ++ x28 ++ x29 ++ x30 ++ x31 ++ x32 ++ x33 ++ x34 ++ x35 ++ x36 ++ x37 ++ x38 ++ x39 ++ x40 ++ x41 ++ x42 ++ x43 ++ x44 ++ x45 ++ x46 ++ x47) ++ x48 =
      ((x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7) ++ (x8) ++ (x9 ++ x10 ++ x11 ++ x12 ++ x13 ++ x14) ++ (x15 ++ x16 ++ x17 ++ x18 ++ x19 ++ x20 ++ x21 ++ x22 ++ x23 ++ x24 ++ x25 ++ x26) ++ (x27 ++ x28)) ++
      ((x29) ++ (x30) ++ (x31) ++ (x32) ++ (x33) ++ (x34) ++ (x35) ++ (x36) ++ (x37) ++ (x38) ++ (x39)) ++
      ((x40 ++ x41 ++ x42) ++ (x43) ++ (x44) ++ (x45 ++ x46 ++ x47 ++ x48)) := by
  simp only [String.append_assoc]

theorem joined {c : PartialCtx} {p : QuotientProgram} {a : Replies} (h : Active c p a) :
    renderQuotientNumeratorBlock c =
      prefixText c p a ++ branchText c p a ++ suffixText c p a := by
  exact (surface.property c p a h).trans (group
    ((template_run% surface [0,1]) c p a)
    ((template_run% surface [1,2]) c p a)
    ((template_run% surface [2,3]) c p a)
    ((template_run% surface [3,4]) c p a)
    ((template_run% surface [4,5]) c p a)
    ((template_run% surface [5,6]) c p a)
    ((template_run% surface [6,7]) c p a)
    ((template_run% surface [7,8]) c p a)
    ((template_run% surface [8,9]) c p a)
    ((template_run% surface [9,10]) c p a)
    ((template_run% surface [10,11]) c p a)
    ((template_run% surface [11,12]) c p a)
    ((template_run% surface [12,13]) c p a)
    ((template_run% surface [13,14]) c p a)
    ((template_run% surface [14,15]) c p a)
    ((template_run% surface [15,16]) c p a)
    ((template_run% surface [16,17]) c p a)
    ((template_run% surface [17,18]) c p a)
    ((template_run% surface [18,19]) c p a)
    ((template_run% surface [19,20]) c p a)
    ((template_run% surface [20,21]) c p a)
    ((template_run% surface [21,22]) c p a)
    ((template_run% surface [22,23]) c p a)
    ((template_run% surface [23,24]) c p a)
    ((template_run% surface [24,25]) c p a)
    ((template_run% surface [25,26]) c p a)
    ((template_run% surface [26,27]) c p a)
    ((template_run% surface [27,28]) c p a)
    ((template_run% surface [28,29]) c p a)
    ((template_run% surface [29,30]) c p a)
    ((template_run% surface [30,31]) c p a)
    ((template_run% surface [31,32]) c p a)
    ((template_run% surface [32,33]) c p a)
    ((template_run% surface [33,34]) c p a)
    ((template_run% surface [34,35]) c p a)
    ((template_run% surface [35,36]) c p a)
    ((template_run% surface [36,37]) c p a)
    ((template_run% surface [37,38]) c p a)
    ((template_run% surface [38,39]) c p a)
    ((template_run% surface [39,40]) c p a)
    ((template_run% surface [40,41]) c p a)
    ((template_run% surface [41,42]) c p a)
    ((template_run% surface [42,43]) c p a)
    ((template_run% surface [43,44]) c p a)
    ((template_run% surface [44,45]) c p a)
    ((template_run% surface [45,46]) c p a)
    ((template_run% surface [46,47]) c p a)
    ((template_run% surface [47,48]) c p a)
    ((template_run% surface [48,49]) c p a))

#assert_axioms joined [propext, Classical.choice, Quot.sound] native []

end Surface

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
