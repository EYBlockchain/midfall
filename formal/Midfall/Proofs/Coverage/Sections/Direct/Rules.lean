import Midfall.Proofs.Coverage.Blocks.Quotient.Mid
import Midfall.Proofs.Coverage.Sections.Lin
import Midfall.Proofs.Coverage.Sections.Rules

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Rules: the statement forms of the direct quotient

## Purpose
The direct quotient uses two forms of statements that no other section has: `let x` without a value
(`ACode.let0`) and an assignment whose value contains the call of a helper (`ACode.withCall`). Its
functions return at once if the modulus is 0, so their bodies may leave. This file has one
acceptance rule for each, and a triple whose slots are described by a property instead of a list of
writes. Layer: coverage (SPEC §3, §11).

## Main definitions
* `AccM C fs ns K cs ns' K' P Q`: from every state with the names `ns`, the known values `K` and
  slots that satisfy `P`, the check accepts `cs` and ends with `ns'`, `K'` and slots that satisfy
  `Q`.

## Main statements
* `check_withCall_ok`, `Acc1.withCall`: **an assignment with a call in its value.**
* `Acc1.let0`: a declaration without a value.
* `AccM.nil`, `AccM.cons`, `AccM.append`, `AccM.flatMap`, `AccM.range`: composition.
* `call_ok`: a call without results of a function that never leaves.
* `leaveCall_ok`: **a call of a function whose first line may leave.**
* `pureOk_low`: a line of a helper that is called inside an expression.

## Proof strategy
The rules for one statement are one exact evaluation of the check at the bound (`Acc1.of_check`), as
in `Triples`. The two calls are instances of the call rule `Acc1.call`. A function that may leave
has two ends; the slots after the call are those that are meaningful at both (`DSet.join`).

A property of the slots is easier to carry through a section than a list of writes: the section of
the direct quotient writes one range for each vector and table of the circuit, and each statement
needs only that certain words were written.

## Assumptions
None.

## Not covered
Nothing.

## References
`Midfall/Ir/Check.lean` (`ACode.check`, `pureOk`); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

variable {C : Ctx} {fs : Option (List String)}

/-! ### `let x` -/

/-- **`let x`**, without a value, from a bound without flag information: `x` is a new name. That its
    value is 0 is not recorded. -/
theorem Acc1.let0 {ns : List String} {K : List (String × U256)} {D : DSet} {x : String}
    (hx : x ∉ ns) (hf : C.L.varFree x = true) (hK : look K x = none) :
    Acc1 C fs (lb ns K D) (.let0 x) (lb (x :: ns) K D) :=
  Acc1.of_check ⟨⟨some ((lb ns K D).letS x (.lit 0)), none⟩, by simp [ACode.check, hx, hf], rfl,
    rfl, KLe.kset_fresh (some 0) hK, DLe.refl _ _, FLe.of_bot rfl rfl⟩

/-! ### An assignment with a call in its value -/

/-- **The check of `[let] x := e`, where `h` in `e` is the value of the call `f(args)`.**
    Hypotheses, in the order of the check:
    * `hl`: the helper is in the table. `ha`: the arguments are accepted. `hn`, `h1`, `hnd`, `hvf`:
      as many arguments as parameters, one result, names that are distinct and free.
    * `he`: the instance `inst` prints the helper's body.
    * `hp`: from the state in which the helper starts, `inst` is a list of `let`s, assignments and
      `if`s that never run, all accepted.
    * `hh`, `hvh`, `hok`: `h` is a name that is not in scope, and `e` is accepted with it.
    * `hvx`, `hx`: `x` is free; it is new exactly when the statement declares it. -/
theorem check_withCall_ok {S : SState} {decl : Bool} {x h f : String} {e : AExpr}
    {args : List AExpr} {inst : List ACode} {sig : FnSig} (hl : C.F.lookup f = some sig)
    (ha : args.all (AExpr.ok C.L S) = true) (hn : args.length = sig.params.length)
    (h1 : sig.rets.length = 1) (hnd : (sig.params ++ sig.rets).Nodup)
    (hvf : (sig.params ++ sig.rets).all C.L.varFree = true)
    (he : SyntaxEq.stmtsBeq (emitL inst) sig.body = true)
    (hp : pureOk C.L (fnStart sig (args.map (AExpr.stat S.K)) S.D S.clean
      (paramFlags S sig.params args)) inst = true)
    (hh : h ∉ S.ns) (hvh : C.L.varFree h = true)
    (hok : e.ok C.L { S with ns := h :: S.ns } = true) (hvx : C.L.varFree x = true)
    (hx : x ∈ S.ns ↔ decl = false) :
    (ACode.withCall decl x h e f args inst).check C fs S =
      .ok
        ⟨some
          { ns := if decl then x :: S.ns else S.ns, K := kset S.K x none, D := S.D,
            clean := S.clean, flags := setFlag S x false }, none⟩ := by
  simp only [ACode.check, hl]
  rw [ite_eq_right (by simp [ha]),
    ite_eq_right (by simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
      decide_eq_true_eq]; exact ⟨⟨⟨hn, h1⟩, hnd⟩, hvf⟩),
    ite_eq_right (by simp [he]), ite_eq_right (by simp [hp]),
    ite_eq_right (by simp [hh, hvh, hok]), ite_eq_right (by simp [hvx])]
  cases decl
  · simp only [Bool.false_eq_true, ite_false]
    rw [ite_eq_left (hx.mpr rfl)]
  · simp only [ite_true]
    rw [ite_eq_left (fun hm => by cases hx.mp hm)]

/-- **An assignment with a call in its value**, from a bound without flag information: `x` is in
    scope afterwards, and nothing else changes. The hypotheses are those of `check_withCall_ok`; in
    `hp` the start of the helper may be any bound `lb ps K0 D` that knows no more of the parameters
    than the caller does of the arguments. -/
theorem Acc1.withCall {ns : List String} {K K0 : List (String × U256)} {D : DSet} {decl : Bool}
    {x h f : String} {e : AExpr} {args : List AExpr} {inst : List ACode} {sig : FnSig}
    (hl : C.F.lookup f = some sig) (ha : ∀ a ∈ args, a.ok C.L (lb ns K D) = true)
    (hn : args.length = sig.params.length) (h1 : sig.rets.length = 1)
    (hnd : (sig.params ++ sig.rets).Nodup)
    (hvf : ∀ y ∈ sig.params ++ sig.rets, C.L.varFree y = true)
    (he : SyntaxEq.stmtsBeq (emitL inst) sig.body = true)
    (hK0 : KLe K0 (known (sig.params.zip (args.map (AExpr.stat K))) ++ sig.rets.map (·, 0)))
    (hp : pureOk C.L (lb (sig.params ++ sig.rets) K0 D) inst = true)
    (hh : h ∉ ns) (hvh : C.L.varFree h = true) (hok : e.ok C.L (lb (h :: ns) K D) = true)
    (hvx : C.L.varFree x = true) (hx : x ∈ ns ↔ decl = false) (hK : look K x = none) :
    Acc1 C fs (lb ns K D) (.withCall decl x h e f args inst)
      (lb (if decl then x :: ns else ns) K D) :=
  Acc1.of_check ⟨_, check_withCall_ok hl (List.all_eq_true.mpr ha) hn h1 hnd
    (List.all_eq_true.mpr hvf) he
    (pureOk_mono C.L inst (S := lb (sig.params ++ sig.rets) K0 D)
      ⟨rfl, hK0, DLe.refl _ _, FLe.of_bot rfl rfl⟩ hp) hh hvh hok hvx hx, rfl,
    rfl, KLe.kset_fresh none hK, DLe.refl _ _, FLe.of_bot rfl rfl⟩

/-! ### Lines of a helper that writes nothing -/

/-- **An assignment to a name without a known value**, in a helper that is called inside an
    expression: the rest is accepted if it is accepted from the same bound. -/
theorem pureOk_low {L : Layout} {ns : List String} {K : List (String × U256)} {D : DSet}
    {x : String} {e : AExpr} {cs : List ACode} (he : e.ok L (lb ns K D) = true) (hx : x ∈ ns)
    (hf : L.varFree x = true) (hK : look K x = none) (h : pureOk L (lb ns K D) cs = true) :
    pureOk L (lb ns K D) (.assign x e :: cs) = true := by
  simp only [pureOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨he, hx⟩, hf⟩, pureOk_mono L cs (S := lb ns K D)
    ⟨rfl, KLe.kset_fresh _ hK, DLe.refl _ _, FLe.of_bot rfl rfl⟩ h⟩

/-- The same for a declaration: the rest is accepted if it is with the new name. -/
theorem pureOk_let {L : Layout} {ns : List String} {K : List (String × U256)} {D : DSet}
    {x : String} {e : AExpr} {cs : List ACode} (he : e.ok L (lb ns K D) = true) (hx : x ∉ ns)
    (hf : L.varFree x = true) (hK : look K x = none) (h : pureOk L (lb (x :: ns) K D) cs = true) :
    pureOk L (lb ns K D) (.letE x e :: cs) = true := by
  simp only [pureOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨he, hx⟩, hf⟩, pureOk_mono L cs (S := lb (x :: ns) K D)
    ⟨rfl, KLe.kset_fresh _ hK, DLe.refl _ _, FLe.of_bot rfl rfl⟩ h⟩

/-! ### Triples with a property of the slots -/

/-- **The triple with a property of the slots.** From every state with the names `ns`, the known
    values `K` and slots that satisfy `P`, the check accepts `cs`; it ends with the names `ns'`, the
    known values `K'` and slots that satisfy `Q`. Nothing is said of flags. -/
def AccM (C : Ctx) (fs : Option (List String)) (ns : List String) (K : List (String × U256))
    (cs : List ACode) (ns' : List String) (K' : List (String × U256)) (P Q : DSet → Prop) : Prop :=
  ∀ D, P D → ∃ D', Acc C fs (lb ns K D) cs (lb ns' K' D') ∧ Q D'

section
variable {ns ns' ns'' : List String} {K K' K'' : List (String × U256)} {P Q R : DSet → Prop}

/-- No statement. -/
theorem AccM.nil (h : ∀ D, P D → Q D) : AccM C fs ns K [] ns K P Q :=
  fun D hD => ⟨D, Acc.nil (SLe.refl _ _), h D hD⟩

/-- **One statement, then the others.** The statement is given by an ordinary triple for each set of
    slots. -/
theorem AccM.cons {x : ACode} {cs : List ACode}
    (h1 : ∀ D, P D → ∃ D', Acc1 C fs (lb ns K D) x (lb ns' K' D') ∧ Q D')
    (h2 : AccM C fs ns' K' cs ns'' K'' Q R) : AccM C fs ns K (x :: cs) ns'' K'' P R := by
  intro D hD
  obtain ⟨D1, a1, q1⟩ := h1 D hD
  obtain ⟨D2, a2, q2⟩ := h2 D1 q1
  exact ⟨D2, Acc.cons a1 a2, q2⟩

/-- A list of one statement. -/
theorem AccM.one {x : ACode}
    (h1 : ∀ D, P D → ∃ D', Acc1 C fs (lb ns K D) x (lb ns' K' D') ∧ Q D') :
    AccM C fs ns K [x] ns' K' P Q := AccM.cons h1 (AccM.nil fun _ h => h)

/-- **One list after the other.** -/
theorem AccM.append {xs ys : List ACode} (h1 : AccM C fs ns K xs ns' K' P Q)
    (h2 : AccM C fs ns' K' ys ns'' K'' Q R) : AccM C fs ns K (xs ++ ys) ns'' K'' P R := by
  intro D hD
  obtain ⟨D1, a1, q1⟩ := h1 D hD
  obtain ⟨D2, a2, q2⟩ := h2 D1 q1
  exact ⟨D2, Acc.append a1 a2, q2⟩

/-- A stronger condition before, a weaker one after. -/
theorem AccM.imp {P' Q' : DSet → Prop} {cs : List ACode} (h : AccM C fs ns K cs ns' K' P Q)
    (hP : ∀ D, P' D → P D) (hQ : ∀ D, Q D → Q' D) : AccM C fs ns K cs ns' K' P' Q' := by
  intro D hD
  obtain ⟨D1, a1, q1⟩ := h D (hP D hD)
  exact ⟨D1, a1, hQ _ q1⟩

/-- **One group of statements for each element of a list.** `P l` is what holds when the groups of
    the elements `l` are done, in the order of the list. -/
theorem AccM.flatMap {α : Type} (g : α → List ACode) (P : List α → DSet → Prop) :
    ∀ (l done : List α), (∀ a rest pre, l = pre ++ a :: rest →
        AccM C fs ns K (g a) ns K (P (done ++ pre)) (P (done ++ pre ++ [a]))) →
      AccM C fs ns K (l.flatMap g) ns K (P done) (P (done ++ l))
  | [], done, _ => by simpa using AccM.nil fun _ h => h
  | a :: l, done, h => by
      have h1 : AccM C fs ns K (g a) ns K (P done) (P (done ++ [a])) := by
        simpa using h a l [] rfl
      have h2 := AccM.flatMap g P l (done ++ [a]) fun b rest pre e => by
        simpa [List.append_assoc] using h b rest (a :: pre) (by simp [e])
      simpa [List.flatMap_cons, List.append_assoc] using h1.append h2

/-- The same for one statement for each element. -/
theorem AccM.map {α : Type} (g : α → ACode) (P : List α → DSet → Prop) (l done : List α)
    (h : ∀ a rest pre, l = pre ++ a :: rest → AccM C fs ns K [g a] ns K (P (done ++ pre))
      (P (done ++ pre ++ [a]))) : AccM C fs ns K (l.map g) ns K (P done) (P (done ++ l)) := by
  have := AccM.flatMap (fun a => [g a]) P l done h
  rwa [← List.map_eq_flatMap] at this

/-- **One group of statements for each `k < n`.** `P k` holds when `k` groups are done. -/
theorem AccM.range (g : Nat → List ACode) (P : Nat → DSet → Prop) : ∀ n,
    (∀ k < n, AccM C fs ns K (g k) ns K (P k) (P (k + 1))) →
      AccM C fs ns K ((List.range n).flatMap g) ns K (P 0) (P n)
  | 0, _ => AccM.nil fun _ h => h
  | n + 1, h => by
      rw [List.range_succ, List.flatMap_append]
      exact (AccM.range g P n fun k hk => h k (by omega)).append
        (by simpa using h n (Nat.lt_succ_self n))

end

/-! ### Calls -/

/-- **A call without results**, `f(args)`, from a bound without flag information.
    * `hl`, `he`: the function is in the table, and the instance prints its body.
    * `ha`, `hn`, `hnd`, `hvf`: the conditions on the arguments and the names.
    * `hK0`: what the body's bound knows of the parameters, the caller knows of the arguments.
    * `hb`: the body's triple; a normal end has the slots `D1`, and `V` are slots that are
      meaningful there and wherever the body leaves. -/
theorem call_ok {ns : List String} {K K0 K1 : List (String × U256)} {D D1 V : DSet} {f : String}
    {args : List AExpr} {inst : List ACode} {sig : FnSig} (xs : List String)
    (hl : C.F.lookup f = some sig) (he : SyntaxEq.stmtsBeq (emitL inst) sig.body = true)
    (ha : ∀ a ∈ args, a.ok C.L (lb ns K D) = true) (hn : args.length = sig.params.length)
    (hr : sig.rets = []) (hnd : sig.params.Nodup) (hvf : ∀ y ∈ sig.params, C.L.varFree y = true)
    (hK0 : KLe K0 (known (sig.params.zip (args.map (AExpr.stat K)))))
    (hb : AccV C (some sig.params) (lb sig.params K0 D) inst (lb (xs ++ sig.params) K1 D1)
      (lb sig.params [] V)) (hV : DLe C.L V D1) :
    Acc1 C fs (lb ns K D) (.call false [] f args inst) (lb ns K V) := by
  -- Strategy: `Acc1.call` with a bound at the exit that knows no value; the caller's names and
  -- values do not change, because there is no result.
  refine (Acc1.call (S0 := lb sig.params K0 D) (T := lb (xs ++ sig.params) K1 D1)
    (V := lb sig.params [] V)
    (T' :=
        { ns := sig.params, K := scopeK sig.params K1, D := D1, clean := false,
          flags := scopeF sig.params [] }) hl
    (List.all_eq_true.mpr ha) hn (by simpa [hr] using hnd)
    (List.all_eq_true.mpr (by simpa [hr] using hvf)) he (by simp [hr]) List.nodup_nil (by simp)
    ⟨by simp [fnStart, hr], by simpa [fnStart, hr] using hK0, DLe.refl _ _, FLe.of_bot rfl rfl⟩
    (by simpa [hr] using hb) (by simpa [hr] using exitTo_cons rfl)
    ⟨rfl, fun _ _ h => (by cases h), hV, FLe.of_bot rfl rfl⟩).weaken ?_
  exact ⟨rfl, by simpa [callPost, hr, ksetMany] using KLe.refl K, DLe.refl _ _, FLe.of_bot rfl rfl⟩

/-- **A call of a function of `r` that returns at once if `r = 0`.** Its value is not known to the
    check, so both ends count: a word is meaningful afterwards if it is at the start (`D`) and at
    the end of the other lines (`D1`). -/
theorem leaveCall_ok {ns : List String} {K K1 : List (String × U256)} {D D1 : DSet} {f q : String}
    {b : List ACode} {sig : FnSig} (xs : List String) (hl : C.F.lookup f = some sig)
    (he : SyntaxEq.stmtsBeq (emitL (.ifNZ (.op1 .iszero (.var "r")) [.leave] :: b)) sig.body = true)
    (hq : q ∈ ns) (hp : sig.params = ["r"]) (hr : sig.rets = []) (hv : C.L.varFree "r" = true)
    (hb : Acc C (some ["r"]) (lb ["r"] [] D) b (lb (xs ++ ["r"]) K1 D1)) :
    Acc1 C fs (lb ns K D)
      (.call false [] f [.var q] (.ifNZ (.op1 .iszero (.var "r")) [.leave] :: b))
      (lb ns K (D.join D1)) := by
  -- Strategy: `call_ok`; the first line leaves with the slots `D` (`Acc1V.ifLeave`), the others end
  -- with `D1`; the join is below both.
  have hj : ∀ r i, (D.join D1).has C.L r i = true → D.has C.L r i = true ∧ D1.has C.L r i = true :=
    fun r i h => (DSet.has_join_iff ..).mp h
  refine call_ok (K0 := []) (K1 := K1) xs hl he (by simpa using ok_var (S := lb ns K D) hq)
    (by simp [hp]) hr (by simp [hp]) (by simpa [hp] using hv) (fun _ _ h => by cases h) ?_
    fun r i h => (hj r i h).2
  rw [hp]
  refine AccV.cons (T1 := lb ["r"] [] D) (Acc1V.ifLeave (ok_op1 (ok_var (by simp))) fun T => ?_)
    (hb.toV _)
  exact AccV.cons (T1 := T) (Acc1V.leave (xs := []) rfl ⟨rfl, fun _ _ h => (by cases h),
    fun r i h => (hj r i h).1, FLe.of_bot rfl rfl⟩) (AccV.nil (SLe.refl _ _))

end Midfall.Proofs.Coverage.Direct
