import Midfall.Compiler.CompactDirect.Families

/-! Optional compact candidate for the existing Direct validator. Setup,
helpers, calls, memory views, argument families and final store are one Yul
program. Failure to reserve the shared views can fall back to the ordinary
optimized emitter, and the validator checks the selected program as a whole. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.CompactDirect

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)
open YulSemantics.EVM
open Direct (Build num)
open Optimized


open Optimized.Emit (plus mul load put letOne modulusAt)

def gateName (j : Nat) := s!"qo_identity_{j}"

def gate (b : Build) (opts : Options) (cat : Catalog)
    (g : Direct.Identity FrR) (j : Nat) : Lower Stmt := do
  let dst := num (b.layout.bucket g.1)
  let weight := load (num (b.layout.power (b.layout.count-1-j)))
  let e ← lower b opts cat (depth g.2) g.2
  return .funDef (gateName j) ["qc_temp"] []
    [modulusAt b.layout,letOne "qo_e" e,put dst (plus (load dst) (mul weight (.var "qo_e")))]

structure Generated where
  body : Block
  stats : Emit.Stats
  convolutions : Nat

def generate (b : Build) (opts : Options) (arguments : Stmt) : Option Generated := do
  let cat ← prepare b opts
  let (defs,stats) ← (b.gs.zipIdx.mapM fun (g,j) => gate b opts cat g j).run cat.draft.stats
  let helpers : Block := [Emit.zeroWords] ++
    (if 0 < stats.powers then [Emit.powerHelper b.layout] else []) ++
    (if 0 < stats.dots then [Emit.sumHelper b.layout] else []) ++
    (if 0 < cat.count then [convolution b.layout] else [])
  let calls : Block := (List.range b.gs.length).map fun j =>
    .exprStmt (.call (gateName j) [.var "qc_base"])
  let body := helpers ++ defs ++ [Families.compact b arguments] ++ setup b ++ cat.draft.prepare ++ calls ++
    [.exprStmt (.call "qo_arguments" []),Emit.finish b]
  return ⟨body,stats,cat.count⟩

end Midfall.CheckedGenerator.CompactDirect

