import Midfall.Compiler.Trace

/-!
An untrusted decoder supplies witnesses to the verified checker. Changing the
decoder can affect which segments pass, never what their success guarantees.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

def decodeOp (bs : List Nat) (cs : List Word256) (pc : Nat) : Option Op := do
  let c ← (byteAt bs pc).toOption
  if c = qOpPushConst then
    let slot ← (readU16 bs (pc + 1)).toOption
    let v ← (constAt cs slot pc).toOption
    some (.pushConst slot v)
  else if c = qOpPushConstU8 then
    let slot ← (byteAt bs (pc + 1)).toOption
    let v ← (constAt cs slot pc).toOption
    some (.pushConstU8 slot v)
  else if c = qOpPushMemLiteral then
    let p ← (readU32 bs (pc + 1)).toOption
    some (.pushMemLiteral p)
  else if c = qOpPushMemU16 then
    let p ← (readU16 bs (pc + 1)).toOption
    some (.pushMemU16 p)
  else if c = qOpPushMemToken then
    let t ← (byteAt bs (pc + 1)).toOption
    some (.pushMemToken t)
  else if c = qOpPushMemTokenOffset then
    let t ← (byteAt bs (pc + 1)).toOption
    let p ← (readU32 bs (pc + 2)).toOption
    some (.pushMemTokenOffset t p)
  else if c = qOpAdd then
    some (.add)
  else if c = qOpMul then
    some (.mul)
  else if c = qOpNeg then
    some (.neg)
  else if c = qOpPow5 then
    some (.pow5)
  else if c = qOpAddConstU8 then
    let slot ← (byteAt bs (pc + 1)).toOption
    let v ← (constAt cs slot pc).toOption
    some (.addConstU8 slot v)
  else if c = qOpMulConstU8 then
    let slot ← (byteAt bs (pc + 1)).toOption
    let v ← (constAt cs slot pc).toOption
    some (.mulConstU8 slot v)
  else if c = qOpAddConst then
    let slot ← (readU16 bs (pc + 1)).toOption
    let v ← (constAt cs slot pc).toOption
    some (.addConst slot v)
  else if c = qOpMulConst then
    let slot ← (readU16 bs (pc + 1)).toOption
    let v ← (constAt cs slot pc).toOption
    some (.mulConst slot v)
  else if c = qOpAddMemU16 then
    let p ← (readU16 bs (pc + 1)).toOption
    some (.addMemU16 p)
  else if c = qOpMulMemU16 then
    let p ← (readU16 bs (pc + 1)).toOption
    some (.mulMemU16 p)
  else none

def decode (bs : List Nat) (cs : List Word256) : Nat → Nat → Option (List Op)
  | 0, pc => if pc = bs.length then some [] else none
  | n + 1, pc =>
    if pc = bs.length then some []
    else do
      let o ← decodeOp bs cs pc
      let rest ← decode bs cs n (pc + o.width)
      return o :: rest

def readKeys : Op → Keys
  | .pushMemLiteral p | .pushMemU16 p | .addMemU16 p | .mulMemU16 p => [memKey (.literal p)]
  | .pushMemToken t => [memKey (.tokenOffset t 0)]
  | .pushMemTokenOffset t p => [memKey (.tokenOffset t p)]
  | _ => []

/-- The verified interpreter is given a snapshot containing *all* the keys in
    the ambient frame. The decoder cannot choose any of their values. -/
def execute (bs : List Nat) (cs : List Word256) (keys : Keys) : Option Term := do
  if bs.all (· < 256) then
    let ops ← decode bs cs bs.length 0
    result bs cs keys ops
  else none

theorem execute_correct {bs : List Nat} {cs : List Word256} {keys : Keys} {v : Term}
    (ok : execute bs cs keys = some v) (m : Memory) :
    (∀ b ∈ bs, b < 256) ∧
    evalQuotientIdentity bs cs (memOfρ (raw m) keys) =
      .ok (v.word m, memOfρ (raw m) keys) := by
  unfold execute at ok
  split at ok
  · rename_i h
    obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨by simpa using h, result_correct hr m⟩
  · contradiction

#assert_axioms execute_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
