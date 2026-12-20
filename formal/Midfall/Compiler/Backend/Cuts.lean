import Midfall.Compiler.Backend.Header

/-!
Split the lexical certificate at checked line boundaries. The
corresponding cut of the token list is arbitrary. Both scans must
validate on each side of a proposed split for the check to succeed.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex

open Midfall Midfall.Generator


theorem join_assoc (a b c : Chars) :
    join (join a b) c = join a (join b c) := by
  simp only [join,List.append_assoc,List.cons_append]

theorem split_line (cs : Chars) (n : Nat) (h : cs[n]? = some '\n') :
    join (cs.take n) (cs.drop (n+1)) = cs := by
  obtain ⟨hn,he⟩ := List.getElem?_eq_some_iff.mp h
  rw [join,←he,List.getElem_cons_drop hn,List.take_append_drop]

theorem cutting {P : Chars → Source.Toks → Prop}
    (op : ∀ {x y : Chars} {a b : Source.Toks}, P x a → P y b → P (join x y) (a ++ b))
    {cs : Chars} {ws : Source.Toks} (n k : Nat) (h : cs[n]? = some '\n')
    (a : P (cs.take n) (ws.take k)) (b : P (cs.drop (n+1)) (ws.drop k)) : P cs ws := by
  have hp := op a b
  rw [split_line cs n h,List.take_append_drop] at hp
  exact hp

theorem cut {cs : Chars} {ws : Source.Toks} (n k : Nat) (h : cs[n]? = some '\n')
    (a : Segment (cs.take n) (ws.take k)) (b : Segment (cs.drop (n+1)) (ws.drop k)) :
    Segment cs ws := cutting Segment.join n k h a b

theorem earlyCut {cs : Chars} {ws : Source.Toks} (n k : Nat) (h : cs[n]? = some '\n')
    (a : Rich Before (cs.take n) (ws.take k)) (b : Rich Before (cs.drop (n+1)) (ws.drop k)) :
    Rich Before cs ws := cutting Rich.before n k h a b

#assert_axioms cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms earlyCut [propext, Classical.choice, Quot.sound] native []


open Scope Scope.Grammar
open Source (Header)

def constantWords (h : Header) : Source.Toks :=
  ["address","public","immutable","AUTHORIZED_VK",";"] ++
  declaration ("EXPECTED_VK_PAYLOAD_LENGTH",h.payload) ++
  declaration ("EXPECTED_VK_LENGTH",h.runtime) ++
  declaration ("EXPECTED_VK_CODEHASH_WORD",h.codehash) ++
  ["bytes32","internal","constant","EXPECTED_VK_CODEHASH","=",
   "bytes32","(","EXPECTED_VK_CODEHASH_WORD",")",";"] ++
  (h.params.takeWhile beforeID).flatMap declaration ++
  ["bytes32","public","constant","BUILD_ID","=",toString h.buildId,";"] ++
  (h.params.dropWhile beforeID).flatMap declaration

theorem header_words (h : Header) : header h = openingWords ++ constantWords h := by
  simp only [header,openingWords,constantWords,List.append_assoc]

def Entry (hd : Header) (cs : Chars) : Prop :=
  ∀ {xs : Chars} {ws : Source.Toks}, Rich First xs ws →
    Front hd (join (join lead.val cs) xs) (header hd ++ ws)

theorem entry {hd : Header} {cs : Chars} (n k : Nat) (h : cs[n]? = some '\n')
    (a : Rich Before (cs.take n) ((constantWords hd).take k))
    (b : Rich (Last hd) (cs.drop (n+1)) ((constantWords hd).drop k)) : Entry hd cs := by
  intro xs ws hf
  have g := finish_header a b hf
  rw [join_assoc lead.val _ (cs.drop _),split_line _ n h,
    List.append_assoc openingWords _ ((constantWords hd).drop _),
    List.take_append_drop,←header_words] at g
  exact g

theorem Entry.smoke {hd : Header} {cs xs : Chars} {ws : Source.Toks}
    (e : Entry hd cs) (n k : Nat) (h : xs[n]? = some '\n')
    (a : Rich First (xs.take n) (ws.take k))
    (b : Segment (xs.drop (n+1)) (ws.drop k)) :
    Front hd (join (join lead.val cs) xs) (header hd ++ ws) := by
  have g := (e a).join b
  rw [join_assoc,split_line _ n h,List.append_assoc,List.take_append_drop] at g
  exact g

#assert_axioms entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Entry.smoke [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Lex
