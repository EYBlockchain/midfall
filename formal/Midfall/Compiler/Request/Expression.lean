import Midfall.Compiler.Request.Columns
import Midfall.Compiler.Request.Scalar

/-! Each outer expression is byte-length framed. Inside a frame the ten
constructor tags form a preorder traversal, with subexpressions written
inline. Recursive decoding is bounded by the length of its own frame. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Request

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

namespace Codec

private abbrev E := Expression (Fr r)

private def nodes : E → Octets
  | .constant x => 0 :: scalar.put x
  | .selector x => 1 :: selector.put x
  | .fixed x => 2 :: fixedQuery.put x
  | .advice x => 3 :: adviceQuery.put x
  | .instance x => 4 :: instanceQuery.put x
  | .challenge x => 5 :: challenge.put x
  | .negated e => 6 :: nodes e
  | .sum a b => 7 :: (nodes a ++ nodes b)
  | .product a b => 8 :: (nodes a ++ nodes b)
  | .scaled a k => 9 :: (nodes a ++ scalar.put k)

private def parseNodes : Nat → Octets → Option (E × Octets)
  | 0,_ => none
  | _+1,0::s => (scalar.get s).map fun (x,t) => (.constant x,t)
  | _+1,1::s => (selector.get s).map fun (x,t) => (.selector x,t)
  | _+1,2::s => (fixedQuery.get s).map fun (x,t) => (.fixed x,t)
  | _+1,3::s => (adviceQuery.get s).map fun (x,t) => (.advice x,t)
  | _+1,4::s => (instanceQuery.get s).map fun (x,t) => (.instance x,t)
  | _+1,5::s => (challenge.get s).map fun (x,t) => (.challenge x,t)
  | n+1,6::s => (parseNodes n s).map fun (e,t) => (.negated e,t)
  | n+1,7::s => do
    let (a,t) ← parseNodes n s
    let (b,u) ← parseNodes n t
    return (.sum a b,u)
  | n+1,8::s => do
    let (a,t) ← parseNodes n s
    let (b,u) ← parseNodes n t
    return (.product a b,u)
  | n+1,9::s => do
    let (a,t) ← parseNodes n s
    let (k,u) ← scalar.get t
    return (.scaled a k,u)
  | _+1,_ => none

private theorem parseNodes_write (e : E) (tail : Octets) {fuel : Nat}
    (h : (nodes e).length ≤ fuel) : parseNodes fuel (nodes e ++ tail) = some (e,tail) := by
  induction e generalizing tail fuel with
  | constant | selector | fixed | advice | «instance» | challenge =>
    cases fuel with
    | zero => simp [nodes] at h
    | succ fuel => simp [nodes,parseNodes,read]
  | negated e ih =>
    cases fuel with
    | zero => simp [nodes] at h
    | succ fuel =>
      simp only [nodes,List.length_cons,Nat.succ_le_succ_iff] at h
      simp [nodes,parseNodes,ih _ h]
  | sum a b ha hb | product a b ha hb =>
    cases fuel with
    | zero => simp [nodes] at h
    | succ fuel =>
      simp only [nodes,List.length_cons,List.length_append,Nat.succ_le_succ_iff] at h
      have ia := ha (nodes b ++ tail) (fuel := fuel) (by omega)
      have ib := hb tail (fuel := fuel) (by omega)
      simp [nodes,parseNodes,List.append_assoc,ia,ib]
  | scaled a k ha =>
    cases fuel with
    | zero => simp [nodes] at h
    | succ fuel =>
      simp only [nodes,List.length_cons,List.length_append,Nat.succ_le_succ_iff] at h
      have ia := ha (scalar.put k ++ tail) (fuel := fuel) (by omega)
      simp [nodes,parseNodes,List.append_assoc,ia,read]

def parseExpression (bs : Bytes) : Option (Expression (Fr r)) := do
  let (x,[]) ← parseNodes bs.size (unpack bs) | none
  return x

def expression : Codec (Expression (Fr r)) :=
  bytes.partialMap (fun e => pack (nodes e)) parseExpression (by
    intro e
    have h := parseNodes_write e [] (Nat.le_refl _)
    simp only [List.append_nil] at h
    simp [parseExpression,h])

theorem unknown_expression {b : UInt8} (hb : 10 ≤ b.toNat) (s : Octets) :
    parseExpression (pack (b::s)) = none := by
  simp [parseExpression,parseNodes,
    show b ≠ 0 by rintro rfl; contradiction,
    show b ≠ 1 by rintro rfl; contradiction,
    show b ≠ 2 by rintro rfl; contradiction,
    show b ≠ 3 by rintro rfl; contradiction,
    show b ≠ 4 by rintro rfl; contradiction,
    show b ≠ 5 by rintro rfl; contradiction,
    show b ≠ 6 by rintro rfl; contradiction,
    show b ≠ 7 by rintro rfl; contradiction,
    show b ≠ 8 by rintro rfl; contradiction,
    show b ≠ 9 by rintro rfl; contradiction]

end Codec

#assert_axioms Codec.expression [propext, Classical.choice, Quot.sound] native []
#assert_axioms Codec.unknown_expression [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Request

