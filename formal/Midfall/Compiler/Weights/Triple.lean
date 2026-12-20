import Midfall.Compiler.Weights.Domain

/-! Split the generated sweep exactly where the native verifier switches
from negative rotations to the public input polynomial. The first
public weight is also the native current-row selector. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


variable {G : Type} {vk : VerifyingKey FrR G} {w : Config}
    {x xn : FrR} {bf : Nat}

private theorem triple_eq (hbf : vk.cs.blindingFactors = .ok bf)
    (h : vk.domain.omegaInv * vk.domain.omega = 1)
    {last : FrR} {blind : List FrR} (hlen : blind.length = bf)
    (hneg : negativeWeights vk x xn (bf+1) = last::blind) :
    lagrangeTriple vk x xn = .ok
      ⟨last, blind.foldl (·+·) 0, slot x xn vk.domain.barycentricWeight 1⟩ := by
  let es := vk.domain.lIRange x xn (rotations (bf+1))
  let z := slot x xn vk.domain.barycentricWeight 1
  have he : es.toList = last :: (blind ++ [z]) := by
    rw [negative_nodes vk x xn _ h, hneg, List.cons_append]
  have hl : es.size = bf + 2 := by
    rw [← Array.length_toList, he]
    simp [hlen, Nat.add_assoc]
  have hread (i : Nat) (q : FrR) (h : es.toList[i]? = some q) : es[i]! = q := by
    rw [getElem!_def, ← Array.getElem?_toList, h]
  have hlast : es[0]! = last := hread _ _ (by rw [he]; rfl)
  have hzero : es[bf+1]! = z := hread _ _ (by
    rw [he,List.getElem?_cons_succ,List.getElem?_append_right hlen.le,hlen,Nat.sub_self]; rfl)
  have hs : (es.toList.drop 1).take bf = blind := by
    rw [he,← hlen]
    exact List.take_left
  unfold lagrangeTriple
  rw [hbf]
  dsimp only [Bind.bind, Except.bind]
  simp only [flatMap_pure, List.map_map, Function.comp_def]
  split
  case isFalse hfalse => exact False.elim (hfalse (beq_iff_eq.mpr hl))
  change Except.ok (LagrangeTriple.mk es[0]! (((es.toList.drop 1).take bf).foldl (·+·) 0)
    es[bf+1]!) = _
  rw [hlast, hzero, hs]

structure Split (vk : VerifyingKey FrR G) (w : Config) (x xn : FrR)
    (t : LagrangeTriple FrR) (v : FrR) (rest : List FrR) : Prop where
  native : lagrangeTriple vk x xn = .ok t
  length : rest.length + 2 = w.m
  sum : rest.foldl (·+·) v = t.lBlind
  first : (publicWeights vk x xn (max w.n 1)).toList[0]? = some t.l0
  values : (nodes vk w).map (slot x xn vk.domain.barycentricWeight) =
    t.lLast :: v :: (rest ++ (publicWeights vk x xn (max w.n 1)).toList)

theorem native_split (hf : Fits w) (hd : Domain vk w)
    (hbf : vk.cs.blindingFactors = .ok bf) (hm : w.m = bf+1) (x xn : FrR) :
    ∃ t v rest, Split vk w x xn t v rest := by
  have hlen := negative_length vk x xn w.m
  have hm2 := hf.m
  cases he : negativeWeights vk x xn w.m with
  | nil => rw [he,List.length_nil] at hlen; omega
  | cons last blind =>
    rw [he,List.length_cons] at hlen
    have he' : negativeWeights vk x xn (bf+1) = last::blind := hm ▸ he
    have ht := triple_eq hbf hd.2.2.1 (by omega : blind.length = bf) he'
    have hp : (publicWeights vk x xn (max w.n 1)).toList[0]? =
        some (slot x xn vk.domain.barycentricWeight 1) := by
      rw [public_nodes]
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show max w.n 1 ≠ 0 by omega)
      rw [hn,powers_cons]
      rfl
    have hw := nodes_split hd x xn
    rw [he] at hw
    cases blind with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons v vs =>
      simp only [List.length_cons] at hlen
      refine ⟨_,v,vs,ht,hlen,?_,hp,hw⟩
      simp

#assert_axioms native_split [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

