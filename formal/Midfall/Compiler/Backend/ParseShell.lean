import Midfall.Compiler.Backend.ParseBlock

/-!
The shell parser accepts the exact tokens of every resolved key or
verifier. This reduces complete-file parsing to lexical projections.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Parse

open Midfall Midfall.Lowering YulParse Scope Scope.Grammar
open YulSemantics (Expr Stmt Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table)


open Midfall.CheckedGenerator.Source (Header Verifier)

theorem resolved {cs : Table} {vs : Names} {a b : Body} (h : Resolved cs vs a b) :
    Statements a := inline_region h.table h.locals h.derivation

theorem eat_prefix (xs ys : Toks) : Source.eat xs (xs ++ ys) = some ys :=
  (Source.eat_iff _ _ _).2 rfl

theorem uint (x : String) (n : Nat) (rest : Toks) :
    Source.uint x (declaration (x,n) ++ rest) = some (n,rest) := by
  have eq : declaration (x,n) ++ rest =
      ["uint256","internal","constant",x,"="] ++ (toString n :: ";" :: rest) := rfl
  rw [Source.uint,eq,eat_prefix]
  simp only [Option.bind_eq_bind,Option.bind_some,decimal_option]
  rfl

theorem uints {cs : Table} (h : ∀ p ∈ cs, Name p.1)
    (rest : Toks) (hr : NoStart "uint256" rest) :
    Source.uints (cs.flatMap declaration ++ rest) = some (cs,rest) := by
  induction cs with
  | nil =>
    rw [List.flatMap_nil,List.nil_append,Source.uints.eq_2]
    intros
    exact hr _ (by assumption)
  | cons p cs ih =>
    obtain ⟨x,n⟩ := p
    have hn : isIdentTok x = true := (h _ List.mem_cons_self).1
    have ht := ih (fun _ hp => h _ (List.mem_cons_of_mem _ hp))
    rw [List.flatMap_cons,List.append_assoc]
    change Source.uints ("uint256" :: "internal" :: "constant" :: x :: "=" :: toString n ::
      ";" :: (cs.flatMap declaration ++ rest)) = _
    rw [Source.uints.eq_1,hn,decimal_option,ht]
    rfl


def reserves : Toks := ["BUILD_ID","EXPECTED_VK_CODEHASH","AUTHORIZED_VK","vk","success"]

theorem unique {h : Header} (hc : Constants h.constants) :
    (reserves ++ h.constants.map Prod.fst).Nodup := by
  rw [List.nodup_append]
  refine ⟨by decide,hc.1,?_⟩
  intro x hx y hm eq
  subst y
  obtain ⟨⟨x,n⟩,hp,rfl⟩ := List.mem_map.mp hm
  have hd := hc.2 _ hp
  change x ∈ reserves at hx
  simp only [reserves,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact hd.1.2.2.1 (by change "BUILD_ID" ∈ forbidden; decide +kernel)
  · exact hd.1.2.2.1 (by change "EXPECTED_VK_CODEHASH" ∈ forbidden; decide +kernel)
  · exact hd.1.2.2.1 (by change "AUTHORIZED_VK" ∈ forbidden; decide +kernel)
  · exact hd.1.2.2.1 (by change "vk" ∈ forbidden; decide +kernel)
  · exact Bool.false_ne_true ((by decide +kernel :
      "success".front.isUpper = false).symm.trans hd.2.1)

private def lead : Toks :=
  Source.start "Halo2Verifier" ++ Source.failures ++
    ["address","public","immutable","AUTHORIZED_VK",";"]
private def hashWord : Toks := ["bytes32","internal","constant","EXPECTED_VK_CODEHASH","=",
    "bytes32","(","EXPECTED_VK_CODEHASH_WORD",")",";"]
private def idBytes : Toks := ["bytes32","public","constant","BUILD_ID","="]

theorem header {h : Header} (hc : Constants h.constants)
    (rest : Toks) (hr : NoStart "uint256" rest) :
    Source.header (Grammar.header h ++ rest) = some (h,rest) := by
  let a := h.params.takeWhile beforeID
  let b := h.params.dropWhile beforeID
  have he : a ++ b = h.params := params h
  have names : ∀ p ∈ a ++ b, Name p.1 := by
    rw [he]
    intro p hp
    exact name_of_safe (hc.2 _ (List.mem_append_right _ hp)).1
  have ha : ∀ p ∈ a, Name p.1 := fun _ hp => names _ (List.mem_append_left _ hp)
  have hb : ∀ p ∈ b, Name p.1 := fun _ hp => names _ (List.mem_append_right _ hp)
  have e : Grammar.header h ++ rest = lead ++
      (declaration ("EXPECTED_VK_PAYLOAD_LENGTH",h.payload) ++
      (declaration ("EXPECTED_VK_LENGTH",h.runtime) ++
      (declaration ("EXPECTED_VK_CODEHASH_WORD",h.codehash) ++
      (hashWord ++ (a.flatMap declaration ++
      (idBytes ++ (toString h.buildId :: ";" :: (b.flatMap declaration ++ rest)))))))) := by
    simp only [Grammar.header,List.append_assoc,lead,hashWord,idBytes,a,b]
    rfl
  have hp (ts : Toks) : NoStart "uint256" (idBytes ++ ts) :=
    NoStart.cons (by decide : "bytes32" ≠ "uint256")
  rw [Source.header,e,lead,eat_prefix]
  unfold idBytes at hp ⊢
  unfold hashWord
  simp only [Option.bind_eq_bind,Option.bind_some,uint,eat_prefix,uints ha _ (hp _),uints hb _ hr,
    decimal_option,he]
  have hu := unique hc
  unfold reserves at hu
  simp only [hu,decide_true]
  rfl


theorem verifier {v : Verifier} {src : ByteArray}
    (lex : Source.lex src = some (Grammar.verifier v))
    (table : Constants v.head.constants) (probe : Statements v.probe)
    (first : Statements v.first) (second : Statements v.second) :
    Source.verifier src = some v := by
  have shape : Grammar.verifier v = Grammar.header v.head ++
      (Source.probeOpen ++ (braces (body v.probe) ++
      ((["}"] ++ Source.deploy ++ Source.entry) ++
      (braces (body v.first) ++ (Source.localVk ++
      (braces (body v.second) ++ ["}","}"])))))) := by
    simp only [Grammar.verifier,List.append_assoc]
  have hs (rest : Toks) : NoStart "uint256" (Source.probeOpen ++ rest) :=
    NoStart.cons (by decide : "function" ≠ "uint256")
  rw [Source.verifier,lex,shape]
  simp only [Option.bind_eq_bind,Option.bind_some,header table _ (hs _),eat_prefix,
    probe.readBlock,first.readBlock,second.readBlock]
  rfl

theorem key {a : Body} {src : ByteArray}
    (lex : Source.lex src = some (Grammar.key a)) (ha : Statements a) :
    Source.key src = some a := by
  rw [Source.key,lex,Grammar.key,
    List.append_assoc (Source.start "Halo2VerifyingKey" ++ ["constructor","(",")","{","assembly"])]
  simp only [Option.bind_eq_bind,Option.bind_some,eat_prefix,ha.readBlock]
  rfl

#assert_axioms verifier [propext, Classical.choice, Quot.sound] native []
#assert_axioms key [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Parse
