import Midfall.Compiler.Backend.Roundtrip
import Midfall.Compiler.Decider.Shell
import Midfall.Compiler.Evaluator.Source

/-!
Parser completeness for the emitted verifier shells and evaluator. The
starting conditions concern unparsed tokens and scope derivations, so
recovery of a specific Yul program is a consequence of this theorem.
-/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend Decider
open Source (Toks Table Header Body Verifier)
open YulSemantics.EVM


open Backend.Parse (Name NoStart name_of_safe decimal_option)

def PinFields : Shell.Pin → Header → Prop
  | none, _ => True
  | some p, h => Shell.constants p ++ h.params.drop 2 = h.params

theorem unique {h : Header} (hc : Constants h.constants) :
    (Shell.publicNames ++ h.constants.map Prod.fst).Nodup := by
  rw [List.nodup_append]
  refine ⟨by decide,hc.1,?_⟩
  intro x hx y hm eq
  subst y
  obtain ⟨⟨x,n⟩,hp,rfl⟩ := List.mem_map.mp hm
  have hd := hc.2 _ hp
  change x ∈ Shell.publicNames at hx
  simp only [Shell.publicNames,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hd.1.2.2.1 (by change "BUILD_ID" ∈ forbidden; decide +kernel)
  · exact hd.1.2.2.1 (by change "EXPECTED_VK_CODEHASH" ∈ forbidden; decide +kernel)
  · exact hd.1.2.2.1 (by change "AUTHORIZED_VK" ∈ forbidden; decide +kernel)
  · exact hd.1.2.2.1 (by change "vk" ∈ forbidden; decide +kernel)
  · exact Bool.false_ne_true ((by decide +kernel :
      "success".front.isUpper = false).symm.trans hd.2.1)
  · exact hd.1.2.2.1 (by change "EXPECTED_QUOTIENT_CODEHASH" ∈ forbidden; decide +kernel)
  · exact hd.1.2.2.1 (by change "AUTHORIZED_QUOTIENT" ∈ forbidden; decide +kernel)
  · exact hd.1.2.2.1 (by change "quotientEvaluator" ∈ forbidden; decide +kernel)

private def idBytes : Toks := ["bytes32","public","constant","BUILD_ID","="]

theorem readHeader {pin : Shell.Pin} {h : Header} (hp : PinFields pin h)
    (hc : Constants h.constants) (rest : Toks) (hr : NoStart "uint256" rest) :
    Shell.readHeader pin (Shell.header pin h ++ rest) = some (h,rest) := by
  cases pin with
  | none => exact Parse.header hc rest hr
  | some p =>
    let a := (h.params.drop 2).takeWhile beforeID
    let b := (h.params.drop 2).dropWhile beforeID
    have he : Shell.constants p ++ a ++ b = h.params := by
      rw [List.append_assoc]
      exact (congrArg (Shell.constants p ++ ·) List.takeWhile_append_dropWhile).trans hp
    have names : ∀ q ∈ Shell.constants p ++ a ++ b, Name q.1 := by
      rw [he]
      intro q hq
      exact name_of_safe (hc.2 _ (List.mem_append_right _ hq)).1
    have ha : ∀ q ∈ a, Name q.1 := fun _ hq => names _
      (List.mem_append_left _ (List.mem_append_right _ hq))
    have hb : ∀ q ∈ b, Name q.1 := fun _ hq => names _ (List.mem_append_right _ hq)
    have e : Shell.header (some p) h ++ rest = Shell.start ++
        (declaration ("EXPECTED_VK_PAYLOAD_LENGTH",h.payload) ++
        (declaration ("EXPECTED_VK_LENGTH",h.runtime) ++
        (declaration ("EXPECTED_VK_CODEHASH_WORD",h.codehash) ++
        ((Shell.hashDecl ++ Shell.pinDecl p) ++ (a.flatMap declaration ++
        (idBytes ++ (toString h.buildId :: ";" :: (b.flatMap declaration ++ rest)))))))) := by
      simp only [Shell.header,List.append_assoc,idBytes,a,b]
      rfl
    have hi (ts : Toks) : NoStart "uint256" (idBytes ++ ts) :=
      NoStart.cons (by decide : "bytes32" ≠ "uint256")
    rw [Shell.readHeader,e,Parse.eat_prefix]
    unfold idBytes at hi ⊢
    simp only [Option.bind_eq_bind,Option.bind_some,Parse.uint,Parse.eat_prefix,
      Parse.uints ha _ (hi _),Parse.uints hb _ hr,decimal_option,he,unique hc,decide_true]
    rfl

theorem read {pin : Shell.Pin} {v : Verifier} (hp : PinFields pin v.head)
    (hv : Shell.Valid pin v) : Shell.read pin (Shell.spell pin v) = some v := by
  have shape : Shell.spell pin v = Shell.header pin v.head ++
      (Source.probeOpen ++ (braces (body v.probe) ++
      ((["}"] ++ Shell.deploy pin ++ Source.entry) ++
      (braces (body v.first) ++ (Shell.addresses pin ++
      (braces (body v.second) ++ ["}","}"])))))) := by
    simp only [Shell.spell,List.append_assoc]
  have hs (rest : Toks) : NoStart "uint256" (Source.probeOpen ++ rest) :=
    NoStart.cons (by decide : "function" ≠ "uint256")
  rw [Shell.read,shape,readHeader hp hv.probe.table _ (hs _)]
  simp only [Option.bind_eq_bind,Option.bind_some,Parse.eat_prefix,
    (Parse.resolved hv.probe.toResolved).readBlock,(Parse.resolved hv.first.toResolved).readBlock,
    (Parse.resolved hv.second.toResolved).readBlock]
  rfl

/-- The two-address scanner has one additional message literal and one
additional doc tag. Neither addition changes the token projection. -/
def Front (pin : Shell.Pin) (v : Verifier) (cs : List Char) : Prop :=
  ∃ ts, Shell.readTokens cs false [] [] = some ts ∧ Shell.Stream ts ∧
    HeaderOK v.head ts ∧ Parity.project ts = Shell.spell pin v

theorem verifier {pin : Shell.Pin} {v : Verifier} {s : String}
    (hp : PinFields pin v.head) (hv : Shell.wellScoped pin v = true)
    (hl : Front pin v s.toList) :
    Shell.verifier pin s.toUTF8 = some v ∧ Shell.check pin s.toUTF8 = true := by
  obtain ⟨ts,hs,hw,hh,he⟩ := hl
  have scan : Shell.scan s.toUTF8 = some ts := by
    unfold Shell.scan String.fromUTF8?
    rw [dite_eq_left (show s.toUTF8.IsValidUTF8 from s.isValidUTF8)]
    exact hs
  rw [Shell.verifier,Shell.check,scan]
  simp only [Option.bind_eq_bind,Option.bind_some,he,read hp (Shell.valid hv),
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨trivial,⟨⟨hw,hh⟩,trivial⟩,hv⟩

theorem parse {v : Evaluator.Parsed} {src : Bytes}
    (hl : Source.lex src = some v.tokens) (hv : Inlined v.constants [] v.raw) :
    Evaluator.parse src = some v := by
  have hn : ∀ q ∈ v.constants, Name q.1 := fun _ h => name_of_safe (hv.table.2 _ h).1
  have shape : v.tokens = Source.start Evaluator.contractName ++
      (v.constants.flatMap declaration ++ (Evaluator.introTokens ++
      (braces (body v.raw) ++ ["}","}"]))) := by
    simp only [Evaluator.Parsed.tokens,Evaluator.Parsed.members,List.append_assoc]
  have hs (rest : Toks) : NoStart "uint256" (Evaluator.introTokens ++ rest) :=
    NoStart.cons (by decide : "fallback" ≠ "uint256")
  rw [Evaluator.parse,hl,shape]
  simp only [Option.bind_eq_bind,Option.bind_some,Parse.eat_prefix,Parse.uints hn _ (hs _),
    (Parse.resolved hv.toResolved).readBlock]
  rfl

def Fallback (v : Evaluator.Parsed) (cs : List Char) : Prop :=
  ∃ ts, Lex.Both cs v.tokens ts ∧ Stream ts ∧ v.Unambiguous ts

theorem fallback {v : Evaluator.Parsed} {s : String}
    (hv : clean v.constants v.raw = true) (hl : Fallback v s.toList) :
    Evaluator.parse s.toUTF8 = some v ∧ Evaluator.checkSource s.toUTF8 v.body = true := by
  obtain ⟨ts,ht,hw,hu⟩ := hl
  have lex := ht.spelled hw
  have parsed := parse lex.original.2 (clean_sound hv)
  refine ⟨parsed,?_⟩
  rw [Evaluator.checkSource,parsed,Parity.lex_iff.mpr lex.scanned]
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Lex.eq_body]
  exact ⟨⟨⟨hv,hw,hu⟩,ht.agreement⟩,trivial⟩

#assert_axioms readHeader [propext, Classical.choice, Quot.sound] native []
#assert_axioms read [propext, Classical.choice, Quot.sound] native []
#assert_axioms verifier [propext, Classical.choice, Quot.sound] native []
#assert_axioms parse [propext, Classical.choice, Quot.sound] native []
#assert_axioms fallback [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
