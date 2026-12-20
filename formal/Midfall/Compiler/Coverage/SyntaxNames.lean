import Midfall.Compiler.Coverage.SyntaxUpper

/-! Every compiler-selected constant table has unique names. Decimal
indices distinguish the unbounded Direct power and selector families. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Constants
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note words)
open YulSemantics.EVM
open Midfall.LoweringV3 (cAddr)
open Midfall.LoweringV2 (Model constTableOf)

open Decider
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def Titles (ns : List String) : Prop := ns.Nodup ∧ ∀ x ∈ ns, Capital x

instance (ns : List String) : Decidable (Titles ns) := by unfold Titles; infer_instance

def base : List String := ["EXPECTED_VK_PAYLOAD_LENGTH","EXPECTED_VK_LENGTH",
  "EXPECTED_VK_CODEHASH_WORD"]
def optionNames : List String := ["EXPECTED_QUOTIENT_LENGTH","EXPECTED_QUOTIENT_CODEHASH_WORD"]
def gasName : List String := ["ACC_RHS_MSM_GAS"]
def directNames : List String := ["Q_MAIN_ACC","Q_R_MPTR","Y_POW_MPTR"]

def fixed (pin carry : Bool) : List String :=
  base ++ (if pin then optionNames else []) ++ fixedNames.val ++
    (if carry then gasName else []) ++ errorsTable.map Prod.fst

def mandatory := fixed true true ++ directNames

theorem fixed_ok : Titles mandatory ∧
    Distinct "YP_" mandatory ∧ Distinct "Q_BUCKET_" mandatory := by decide +kernel

theorem optional (b : Bool) (xs : List String) : (if b then xs else []).Sublist xs := by
  cases b
  · exact List.nil_sublist _
  · exact List.Sublist.refl _

theorem included (p c : Bool) : (fixed p c).Sublist (fixed true true) :=
  (((optional p optionNames).append_left base).append
    (List.Sublist.refl fixedNames.val) |>.append (optional c gasName)).append
    (List.Sublist.refl (errorsTable.map Prod.fst))

def family (x : String) (n : Nat) := (List.range n).map (series x)

theorem family_ok {x : String} (h : Capital x) (d : Distinct x reserved) (n : Nat) :
    Titles (family x n) := by
  refine ⟨List.nodup_range.map (series_injective _),?_⟩
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact h.series_name d i

theorem apart (i j : Nat) : series "YP_" i ≠ series "Q_BUCKET_" j := by
  intro h
  have hp := congrArg String.front h
  rw [series_front (by decide +kernel),series_front (by decide +kernel)] at hp
  contradiction

theorem pairs (a b : Nat) : Titles (family "YP_" a ++ family "Q_BUCKET_" b) := by
  have hp := family_ok (x := "YP_") (by decide +kernel) (by decide +kernel) a
  have hb := family_ok (x := "Q_BUCKET_") (by decide +kernel) (by decide +kernel) b
  refine ⟨List.nodup_append.mpr ⟨hp.1,hb.1,?_⟩,List.forall_mem_append.mpr ⟨hp.2,hb.2⟩⟩
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  exact apart i j

theorem complete (a b : Nat) : Titles (mandatory ++
    (family "YP_" a ++ family "Q_BUCKET_" b)) := by
  obtain ⟨h,u,v⟩ := fixed_ok
  have e := pairs a b
  refine ⟨List.nodup_append.mpr ⟨h.1,e.1,?_⟩,List.forall_mem_append.mpr ⟨h.2,e.2⟩⟩
  intro x hx y hy
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact (u.excludes hx i).symm
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact (v.excludes hx i).symm

theorem Titles.sub {a b : List String} (h : Titles b) (g : a.Sublist b) : Titles a :=
  ⟨g.nodup h.1,fun _ hm => h.2 _ (g.subset hm)⟩

theorem fixed_titles (p c : Bool) : Titles (fixed p c) :=
  fixed_ok.1.sub ((included p c).trans (List.sublist_append_left _ _))

theorem direct_names (l : Direct.Layout) :
    (directTable l).map Prod.fst = directNames ++
      (family "YP_" l.count ++ family "Q_BUCKET_" l.columns.length) := by
  simp only [directTable,List.map_append,List.map_map,List.map_cons,List.map_nil,
    List.append_assoc,family,Function.comp_def,directNames]
  rfl

theorem direct_titles (p c : Bool) (l : Direct.Layout) :
    Titles (fixed p c ++ (directTable l).map Prod.fst) := by
  rw [direct_names,←List.append_assoc]
  exact (complete _ _).sub (((included p c).append (List.Sublist.refl _)).append
    (List.Sublist.refl _))

#assert_axioms fixed_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_titles [propext, Classical.choice, Quot.sound] native []

variable {ctx : PartialCtx} {p : Shell.Pin} {hash : Word256} {xs : Table}

theorem titles (ctx : PartialCtx) (hash : Word256) (p : Shell.Pin) (xs : Table) :
    (head ctx hash p xs).constants.map Prod.fst =
      fixed p.isSome ctx.expectedHasAccumulator ++ xs.map Prod.fst := by
  have he : (pinTable p).map Prod.fst = if p.isSome then optionNames else [] :=
    by cases p <;> rfl
  have hg : (costs ctx).map Prod.fst = if ctx.expectedHasAccumulator then gasName else [] :=
    by rw [costs]; split <;> rfl
  simp only [table,List.map_append,positions,fixedNames.property,he,hg,fixed,List.append_assoc]
  rfl

def Width (xs : Table) : Prop := ∀ p ∈ xs, p.2 < 2^256

theorem attach {xs ys : Table} (f : Width xs) (g : Width ys) : Width (xs ++ ys) :=
  List.forall_mem_append.mpr ⟨f,g⟩

theorem closed (h : Titles (xs.map Prod.fst)) (b : Width xs) : Scope.Constants xs := by
  exact ⟨h.1,fun p hp => (h.2 _ (List.mem_map_of_mem hp)).constant (b _ hp)⟩

structure Space (l : Direct.Layout) : Prop where
  main : l.power l.count < 2^256
  buckets : l.selector + 32*l.columns.length < 2^256

theorem Space.width {l : Direct.Layout} (h : Space l) : Width (directTable l) := by
  have a := h.main
  have b := h.buckets
  unfold Direct.Layout.power at a
  simp only [Width,directTable,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,forall_const,and_true,Direct.Layout.power,Direct.Layout.prime]
  refine ⟨⟨⟨by omega,by omega,by omega⟩,?_⟩,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp hi
    change l.state + 64 + 32*i < 2^256
    omega
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp hi
    change l.selector + 32*i < 2^256
    omega

theorem Space.valid {l : Direct.Layout} (h : Space l) : Scope.Constants (directTable l) :=
  closed ((direct_titles false false l).sub (List.sublist_append_right ..)) h.width

theorem empty_width : Width [] := by simp [Width]

#assert_axioms titles [propext] native []
#assert_axioms Space.valid [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Constants
