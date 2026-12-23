import Midfall.Proofs.Coverage.Blocks.Quotient.CLoop

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.Mid: loops that move the program counter

## Purpose
Some arms read their operands in a loop: `modarith7` (template 888–1045), `lin7` (771–801), the run
of fused products (659–683). Each iteration moves the program counter past one record; the loop
has a counter, or runs until the program counter reaches an end. This file states what the code
around such a loop keeps (`Mid`), and proves both loop rules once for any such code. Layer:
coverage (SPEC §3).

## Main definitions
* `Mid`: what the surrounding code knows at every program byte; `SB`: the bound it stands for.
* `decls`: the state after `let`s of known values.

## Main statements
* `Acc1.block_to`: closing a block into a given bound.
* `Acc1.letE_known`, `Acc1.assign_known`: a `let` and an assignment of a known value.
* `Mid.cons`, `Mid.name`: one more name of the surrounding code, known or not; `Mid.newAcc`: a new
  accumulator.
* `counted_ok`, `cursor_ok`: the two loop rules.

## Proof strategy
`Acc1.cloop` and `Acc1.forN`, with the bound at iteration `j` having `q_pc` at byte `k0 + w j`.

## Assumptions
None beyond each statement's.

## References
`CLoop.lean` (`Acc1.cloop`), `Triples.lean` (`Acc1.forN`), SPEC §18.10.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient

/-! ### Any code -/

/-- **Closing a block into a given bound** `U` of the same scope: the names the body declared (`ys`)
    are dropped; every known value of `U` is one of a name in scope, known at the body's end. -/
theorem Acc1.block_to {C : Ctx} {fs : Option (List String)} {T T' U : SState} {b : List ACode}
    (ys : List String) (h : Acc C fs T b T') (hns : T'.ns = ys ++ T.ns) (hU : U.ns = T.ns)
    (hc : U.clean = false) (hf : U.flags = [])
    (hK : ∀ p ∈ U.K, p.1 ∈ T.ns ∧ look T'.K p.1 = some p.2) (hD : DLe C.L U.D T'.D) :
    Acc1 C fs T (.block b) U := by
  refine Acc1.weaken (Acc1.block h (exitTo_cons hns))
    ⟨hU.symm, fun x v hx => ?_, hD, FLe.of_bot hc hf⟩
  obtain ⟨h1, h2⟩ := hK _ (look_mem hx)
  simp only [look_scopeK, h1, ite_true]
  exact h2

/-- **The state after `let`s of known values**: the names and values `ds`, innermost first, over
    `T`; then `x` holds `v`. -/
def decls (ds : List (String × U256)) (x : String) (v : U256) (T : SState) : SState :=
  { ns := ds.map Prod.fst ++ T.ns, K := (x, v) :: ds ++ T.K, D := T.D, clean := false, flags := [] }

/-- **`let x := e` with `e` known**: `x` is known. -/
theorem Acc1.letE_known {C : Ctx} {fs : Option (List String)} {T : SState} {x : String}
    {e : AExpr} {v : U256} (he : e.ok C.L T = true) (hv : e.stat T.K = some v)
    (hx : x ∉ T.ns) (hf : C.L.varFree x = true) :
    Acc1 C fs T (.letE x e)
      { ns := x :: T.ns, K := (x, v) :: T.K, D := T.D, clean := false, flags := [] } :=
  Acc1.letE_low he hx hf (kle_front hv)

/-- **`x := e` with `e` known**: `x` is known. -/
theorem Acc1.assign_known {C : Ctx} {fs : Option (List String)} {T : SState} {x : String}
    {e : AExpr} {v : U256} (he : e.ok C.L T = true) (hv : e.stat T.K = some v)
    (hx : x ∈ T.ns) (hf : C.L.varFree x = true) :
    Acc1 C fs T (.assign x e)
      { ns := T.ns, K := (x, v) :: T.K, D := T.D, clean := false, flags := [] } :=
  Acc1.assign_low he hx hf (kle_front hv)

/-! ### The surrounding code -/

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {F : Fns}

variable (L cfg prog) in
/-- **The bound at program byte `pc`** in code with the names `ns` in scope, the values `K pc` known
    and `d` words spilled. -/
def SB (S0 : SState) (ns : List String) (K : Nat → List (String × U256)) (d pc : Nat) : SState :=
  { ns := ns, K := K pc, D := Dh L cfg prog S0 d, clean := false, flags := [] }

/-- **What code around records and loops keeps**: the names `ns` in scope and, when `q_pc` is at
    program byte `pc`, the known values `K pc`; `acc` is the accumulator. -/
structure Mid (cfg : QCfg) (prog : List QInstr) (acc : String) (ns : List String)
    (K : Nat → List (String × U256)) : Prop where
  /-- Each known value is that of a name in scope, not the accumulator, given once. -/
  keys : ∀ pc, ∀ p ∈ K pc, p.1 ∈ ns ∧ p.1 ≠ acc ∧ look (K pc) p.1 = some p.2
  /-- Only `q_pc` depends on the program byte. -/
  only : ∀ pc pc' x, x ≠ "q_pc" → look (K pc') x = look (K pc) x
  /-- `q_pc` is at the program byte. -/
  pcv : ∀ pc, look (K pc) "q_pc" = some (BitVec.ofNat 256 (cfg.progAddr + pc))
  /-- The constant table's address is known. -/
  cst : ∀ pc, look (K pc) "q_const_mptr" = some (BitVec.ofNat 256 cfg.constAddr)
  /-- The modulus and the accumulator are in scope; the accumulator is not the key's address. -/
  scope : "r" ∈ ns ∧ acc ∈ ns ∧ acc ≠ "vk"

section
variable {acc : String} {ns : List String} {K : Nat → List (String × U256)}

/-- A known name is in scope. -/
theorem Mid.mem (M : Mid cfg prog acc ns K) {pc : Nat} {x : String} {v : U256}
    (h : look (K pc) x = some v) : x ∈ ns ∧ x ≠ acc :=
  have := M.keys pc _ (look_mem h)
  ⟨this.1, this.2.1⟩

/-- The accumulator's value is not known. -/
theorem Mid.acc_none (M : Mid cfg prog acc ns K) (pc : Nat) : look (K pc) acc = none := by
  cases h : look (K pc) acc with
  | none => rfl
  | some v => exact absurd rfl (M.mem h).2

/-- **One more name, its value known.** -/
theorem Mid.cons (M : Mid cfg prog acc ns K) {x : String} (v : U256) (hx : x ∉ ns) :
    Mid cfg prog acc (x :: ns) (fun pc => (x, v) :: K pc) := by
  have hne : ∀ {pc y w}, look (K pc) y = some w → x ≠ y := fun h e => hx (e ▸ (M.mem h).1)
  refine ⟨fun pc p hp => ?_, fun pc pc' y hy => ?_, fun pc => ?_, fun pc => ?_,
    ⟨List.mem_cons_of_mem _ M.scope.1, List.mem_cons_of_mem _ M.scope.2.1, M.scope.2.2⟩⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨List.mem_cons_self, fun e => hx (by rw [show x = acc from e]; exact M.scope.2.1),
        by simp [look_cons]⟩
    · obtain ⟨h1, h2, h3⟩ := M.keys pc p hp
      exact ⟨List.mem_cons_of_mem _ h1, h2, by rw [look_cons, ite_eq_right (hne h3)]; exact h3⟩
  · simp only [look_cons, M.only pc pc' y hy]
  · rw [look_cons, ite_eq_right (hne (M.pcv pc))]; exact M.pcv pc
  · rw [look_cons, ite_eq_right (hne (M.cst pc))]; exact M.cst pc

/-- **One more name, its value not known.** -/
theorem Mid.name (M : Mid cfg prog acc ns K) (x : String) : Mid cfg prog acc (x :: ns) K :=
  ⟨fun pc p hp => ⟨List.mem_cons_of_mem _ (M.keys pc p hp).1, (M.keys pc p hp).2⟩, M.only, M.pcv,
    M.cst, ⟨List.mem_cons_of_mem _ M.scope.1, List.mem_cons_of_mem _ M.scope.2.1, M.scope.2.2⟩⟩

/-- **A new accumulator**: a fresh name takes the place of `acc`. -/
theorem Mid.newAcc (M : Mid cfg prog acc ns K) {x : String} (hx : x ∉ ns) (hv : x ≠ "vk") :
    Mid cfg prog x (x :: ns) K :=
  ⟨fun pc p hp => have h := M.keys pc p hp
    ⟨List.mem_cons_of_mem _ h.1, fun e => hx (e ▸ h.1), h.2.2⟩, M.only, M.pcv, M.cst,
    ⟨List.mem_cons_of_mem _ M.scope.1, List.mem_cons_self, hv⟩⟩

/-- Leaving a block back to the bound's own scope. -/
theorem Mid.exit (M : Mid cfg prog acc ns K) {S0 : SState} {d pc : Nat} :
    ∀ p ∈ (SB L cfg prog S0 ns K d pc).K, p.1 ∈ (SB L cfg prog S0 ns K d pc).ns ∧
      look (SB L cfg prog S0 ns K d pc).K p.1 = some p.2 :=
  fun p hp => ⟨(M.keys pc p hp).1, (M.keys pc p hp).2.2⟩

/-! ### The loops -/

open YulSemantics.SyntaxEq in
/-- **The rule for a counted loop over records**: the counter `i` is a fresh name, the bound is
    known to be `n`, every iteration erases to the same Yul and moves `q_pc` by `w` bytes. Then the
    loop moves it from `k0` to `k0 + w n`. -/
theorem counted_ok (M : Mid cfg prog acc ns K) (h : Fit L cfg prog) {S0 : SState} {d n : Nat}
    (w k0 : Nat) {i : String}
    {bound : PExpr} {body : Nat → List PCode} (hi : i ∉ ns) (hv : i ≠ "vk") (hn : n < 256)
    (hbnd : bound = pd n ∨ ∃ x, bound = pv x ∧
      ∀ pc, look (K pc) x = some (BitVec.ofNat 256 n))
    (herase : ∀ j, stmtsBeq (emitL (toACodeL (body j))) (emitL (toACodeL (body 0))) = true)
    (hbody : ∀ j, j < n → Acc1 (qC L F) none
      (SB L cfg prog S0 (i :: ns) (fun pc => (i, BitVec.ofNat 256 j) :: K pc) d (k0 + w * j))
      (.block (toACodeL (body j)))
      (SB L cfg prog S0 (i :: ns) (fun pc => (i, BitVec.ofNat 256 j) :: K pc) d
        (k0 + w * (j + 1)))) :
    Acc1 (qC L F) none (SB L cfg prog S0 ns K d k0) (cloopPC n i bound body).toACode
      (SB L cfg prog S0 ns K d (k0 + w * n)) := by
  refine Acc1.cloop (fun j => SB L cfg prog S0 ns K d (k0 + w * j)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun j p hp => (M.exit p hp).1) (SLe.refl _ _) hi
    (h.varFree hv) (by omega) ?_ herase hbody
  intro j _
  rcases hbnd with rfl | ⟨x, rfl, hl⟩
  · exact ⟨rfl, rfl⟩
  · have hxs := (M.mem (hl 0)).1
    refine ⟨by simp [PExpr.toAExpr, AExpr.ok, cnt, SB, hxs], ?_⟩
    simp only [PExpr.toAExpr, AExpr.stat, cnt, SB, look_cons, ite_eq_right (fun e => hi (e ▸ hxs) :
      i ≠ x)]
    exact hl _

open YulSemantics.SyntaxEq in
/-- **The rule for a cursor loop over records** (`for { } lt(q_pc, end) { } { … }`): the variable
    `e` is known to hold the address of program byte `k0 + w n`, every iteration erases to the same
    Yul and moves `q_pc` by `w` bytes. Then the loop moves it from `k0` to `k0 + w n`. -/
theorem cursor_ok (M : Mid cfg prog acc ns K) {S0 : SState} {d n : Nat} (w k0 : Nat) {e : String}
    {body : Nat → List PCode} {fmt : ForLayout} (hw : 0 < w)
    (hb : cfg.progAddr + (k0 + w * n) < 2 ^ 256)
    (hend : ∀ pc, look (K pc) e = some (BitVec.ofNat 256 (cfg.progAddr + (k0 + w * n))))
    (herase : ∀ j, stmtsBeq (emitL (toACodeL (body j))) (emitL (toACodeL (body 0))) = true)
    (hbody : ∀ j, j < n → Acc1 (qC L F) none (SB L cfg prog S0 ns K d (k0 + w * j))
      (.block (toACodeL (body j))) (SB L cfg prog S0 ns K d (k0 + w * (j + 1)))) :
    Acc1 (qC L F) none (SB L cfg prog S0 ns K d k0)
      (PCode.forN n [] (.op2 .lt (pv "q_pc") (pv e)) (fun _ => []) body fmt).toACode
      (SB L cfg prog S0 ns K d (k0 + w * n)) := by
  -- Strategy: `Acc1.forN` with the bound at iteration `j` having `q_pc` at `k0 + w j`; the
  -- condition compares two known addresses below `2^256`.
  have hex : ∀ pc, exitTo ns (SB L cfg prog S0 ns K d pc) = .ok
    { ns := ns, K := scopeK ns (K pc), D := Dh L cfg prog S0 d, clean := false, flags := [] } := fun
    pc => exitTo_same rfl
  have hle : ∀ pc, SLe L (SB L cfg prog S0 ns K d pc)
      { ns := ns, K := scopeK ns (K pc), D := Dh L cfg prog S0 d, clean := false, flags := [] } :=
        fun pc =>
    ⟨rfl, fun x v hx => by rw [look_scopeK, ite_eq_left (M.mem hx).1]; exact hx, DLe.refl _ _,
      FLe.of_bot rfl rfl⟩
  have hcond : ∀ j, j ≤ n → (AExpr.op2 .lt (av "q_pc") (av e)).ok L
      (SB L cfg prog S0 ns K d (k0 + w * j)) = true ∧
      (AExpr.op2 .lt (av "q_pc") (av e)).stat (SB L cfg prog S0 ns K d (k0 + w * j)).K =
        some (b2w (decide (j < n))) := fun j hj => by
    have hm : w * j ≤ w * n := Nat.mul_le_mul_left w hj
    refine ⟨by simp [AExpr.ok, SB, (M.mem (M.pcv 0)).1, (M.mem (hend 0)).1], ?_⟩
    simp only [AExpr.stat, SB, M.pcv, hend]
    rw [lt_eval_ofNat _ _ (by omega) hb]
    have : (cfg.progAddr + (k0 + w * j) < cfg.progAddr + (k0 + w * n)) ↔ j < n := by
      rw [Nat.add_lt_add_iff_left, Nat.add_lt_add_iff_left]
      exact Nat.mul_lt_mul_left hw
    simp only [this]
  refine Acc1.weaken (Acc1.forN (fun j => SB L cfg prog S0 ns K d (k0 + w * j))
    (fun j => SB L cfg prog S0 ns K d (k0 + w * (j + 1))) (fun j => ?_) (Acc.nil (SLe.refl _ _))
    (fun j hj => ⟨(hcond j (Nat.le_of_lt hj)).1, _, (hcond j (Nat.le_of_lt hj)).2, by
      simp [hj, b2w]⟩) ⟨(hcond n (Nat.le_refl n)).1, (hcond n (Nat.le_refl n)).2.trans (by
      simp [b2w])⟩ hbody
    (fun j _ => Acc1.weaken (Acc1.block (Acc.nil (SLe.refl _ _)) (hex _)) (hle _)) (hex _)) (hle _)
  simp only [herase j, Bool.true_and]
  exact stmtsBeq_refl _

end

end

end Midfall.Proofs.Coverage.Qvm
