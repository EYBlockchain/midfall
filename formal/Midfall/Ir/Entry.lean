import Midfall.Ir.Layout

/-!
# Midfall.Ir.Entry: what the check may assume of memory when a block starts

## Purpose
The check starts from a set of slots that count as meaningful: those whose word in memory is the
one the meaning's store has. When solc's shell hands over to a generated block, that is every slot,
with three exceptions. The generator runs the check from this state, and the lowering theorems use
it. Layer: annotated code (SPEC §5.6).

## Main definitions
* `Layout.entryD`: the slots meaningful when a block starts.

## Main statements
None. Its three facts are `entryD_window`, `entryD_rom` and `entryD_tab`
(`Midfall.Proofs.Lowering.Window`).

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
What the slots contain when a block starts: `Midfall.Spec.Shell.entryStore`.

## References
SPEC §5.6, §7.1; PLAN §3, decisions 38, 62.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- **The slots meaningful when a block starts**: every slot, except those touching the window
    `[lo, hi)` (solc may keep anything there; PLAN §3 decision 38), those of the read-only
    region (memory holds the payload only after the load) and those of the fixed tables (memory
    holds a table only once the code has stored it). An empty window (`hi ≤ lo`) removes nothing.

    The main block starts with the window `[0x80, base)`, where `base` is the layout's base; the
    first block starts with an empty one. -/
def Layout.entryD (L : Layout) (lo hi : Nat) : DSet :=
  L.tabs.foldl (fun D t => D.kill (L.addr t.1 0) (L.addr t.1 t.2.length))
    (match L.rom with
    | none    => DSet.all.kill lo hi
    | some ro =>
        (DSet.all.kill lo hi).kill (L.addr ro.name 0) (L.addr ro.name (L.region ro.name).words))

end Midfall.Ir
