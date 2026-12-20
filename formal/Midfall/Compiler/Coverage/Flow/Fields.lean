import Midfall.Compiler.Coverage.Flow.G1

/-! Scalar loops write exactly the reversed evaluation array and the Q transcript words. -/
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

variable {tm p n d k : Nat} {acc : Bool} {ps : List Nat} {xs : Vars}

def fieldBody (spill : Bool) : Block :=
  [ ylet "eval" (yop .calldataload [yvar "proof_cptr"])
  , zero_guard (in_range "eval") ] ++
  (if spill then [] else
    [ yexpr (yop .mstore [yvar "eval_buf", yvar "eval"])
    , yset "eval_buf" (yop .add [yvar "eval_buf", ylit 32]) ]) ++
  [ yset "buf_len" (ycall "common_word" [yvar "buf_len", yvar "eval"])
  , yset "proof_cptr" (yop .add [yvar "proof_cptr", ylit 32]) ]

def readFields (d k : Nat) :=
  yblock [ylet "eval_buf" (ylit d),repeatAt (32*k) (fieldBody false)]

theorem evalWord (h : Clear xs) (ht : tm+n < cap) :
    Steps tm 5 (frame tm p n acc ps (("eval",.input p)::xs))
      [ yset "buf_len" (ycall "common_word" [yvar "buf_len",yvar "eval"])
      , yset "proof_cptr" (yop .add [yvar "proof_cptr", ylit 32]) ]
      (frame tm (p+32) (n+32) acc ps (("eval",.input p)::xs)) [.store (tm+n) (.atom (.input p))] := by
  have hc := Clear.push (x := "eval") (u := .input p) (by decide) h
  exact cons (common_word hc.buf ht hc.inc_buf (fun f => variable_eq (find.front ..) (f+1)))
    (single (hc.inc_proof 32))

theorem q_band (tm : Nat) (acc : Bool) (ps : List Nat) (h : Clear xs) :
    Band tm 32 (fieldBody true) (fun p n _ => frame tm p n acc ps xs)
      .qeval (fieldSlots .qeval) := by
  refine ⟨by decide,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ _ => h.proof,fun _ _ _ => by simp [frame_length],?_⟩
  intro p n d stop hp ht hd
  have g := Clear.push (x := "end") (u := lit stop) (by decide) h
  have u := Clear.push (x := "eval") (u := .input p) (by decide) g
  have body := cons (let_calldata tm g.proof (a := p) (by omega) "eval")
    (cons (guard_range tm (x := "eval") (p := p) (find.front ..) u.fr)
      (evalWord (p := p) (ps := ps) (acc := acc) g ht))
  exact (scope (b := fieldBody true) body rfl (pop_frame_cons (ys := ("end",lit stop)::xs)
    (xs := ("end",lit stop)::xs) rfl)).more (by decide)

theorem eval_band (tm : Nat) (acc : Bool) (ps : List Nat) (h : Clear xs) :
    Band tm 32 (fieldBody false) (atWalk tm acc ps "eval_buf" xs [])
      .eval (fieldSlots .eval) := by
  refine ⟨by decide,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ d => (Clear.push (x := "eval_buf") (u := lit d) (by decide) h).proof,
    fun _ _ _ => by simp [atWalk,frame_length,active],?_⟩
  intro p n d stop hp ht hd
  let before : Vars := [("eval",.input p),("end",lit stop)]
  have g (a : Nat) := Clear.push (x := "end") (u := lit stop) (by decide)
    (Clear.push (x := "eval_buf") (u := lit a) (by decide) h)
  have u := Clear.push (x := "eval") (u := .input p) (by decide) (g d)
  have hf : free "eval_buf" before := ((free.nil _).push (by decide)).push (by decide)
  have body := cons (let_calldata tm (g d).proof (a := p) (by omega) "eval")
    (cons (guard_range tm (x := "eval") (p := p) (find.front ..) u.fr)
      (cons (store tm hd (fun f => variable_eq (read_walk hf) (f+2))
        (fun f => variable_eq (find.front "eval" (.input p) _) (f+2)))
        (cons (advance_walk hf 32)
          (evalWord (p := p) (ps := ps) (acc := acc) (g (d+32)) ht))))
  exact (scope (b := fieldBody false) body rfl (pop_frame_cons
    (ys := ("end",lit stop)::("eval_buf",lit (d+32))::xs)
    (xs := ("end",lit stop)::("eval_buf",lit d)::xs) rfl)).more (by decide)

theorem Phase.fields (hp : p+32*k < cap) (ht : tm+n+32*k < cap) (hd : d+32*k < cap) :
    Phase tm (k+21) p n (p+32*k) (n+32*k) [readFields d k] (fieldSlots .eval d k) := by
  intro acc ps xs h
  have hc := (eval_band tm acc ps h).walk hp ht hd
  have hz := hc.prepend (let_var tm (frame tm p n acc ps xs) "eval_buf" d)
  refine ⟨xs,h,?_,hc.ends⟩
  exact (single (scope hz.run rfl (pop_frame_cons (ys := xs) (xs := xs) rfl))).more (by omega)

theorem Phase.qfields (hp : p+32*k < cap) (ht : tm+n+32*k < cap) :
    Phase tm (k+18) p n (p+32*k) (n+32*k) [repeatAt (32*k) (fieldBody true)]
      (fieldSlots .qeval p k) := by
  intro acc ps xs h
  exact ⟨xs,h,(q_band tm acc ps h).walk hp ht hp⟩

#assert_axioms Phase.fields [propext, Classical.choice, Quot.sound] native []
#assert_axioms Phase.qfields [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
