#!/bin/zsh
# Repeats the prototype from the Rust sources to the checked theorems.
#
#   T=<unpacked aeneas release> RUSTUP_HOME=<rustup home with nightly-2026-09-17> \
#   CARGO_HOME=<cargo home with the crate sources> run.sh <empty work folder>
#
# It copies the Rust workspace into the work folder and changes the copy only.
# Exit 0: the generated Lean equals the stored files, and every file here compiles.
set -e
D=${0:A:h}; F=$D/..; W=${1:?work folder}; mkdir -p $W/rust; W=${W:A}
export CARGO_NET_OFFLINE=true CARGO_TARGET_DIR=$W/target PATH=$PATH:$HOME/.cargo/bin

echo "1. copy the workspace and apply rust/"
git -C $F/.. archive HEAD Cargo.toml LICENSE README.md aggregation circuits curves proofs zk_stdlib zkir third_party | tar x -C $W/rust
cp $F/corpus/pin-outputs/Cargo.lock.pin-workspace $W/rust/Cargo.lock
patch -s -d $W/rust -p1 < $D/rust/changes.patch
cp $D/rust/extract.rs $W/rust/proofs/src/; cp $D/rust/ex2.rs $W/rust/proofs/src/plonk/
mkdir -p $W/rust/cmp/src; cp $D/rust/compare/Cargo.toml $W/rust/cmp/; cp $D/rust/compare/main.rs $W/rust/cmp/src/

echo "2. Charon"
X=crate::extract
( cd $W/rust/proofs && $T/charon cargo --preset=aeneas \
  --start-from crate::utils::arithmetic::compute_inner_product --start-from $X::read_n_loop \
  --start-from $X::rotate_omega_w --start-from $X::degree_w --start-from $X::evaluate_w \
  --start-from $X::insert_ones --start-from $X::construct_intermediate_sets_x \
  --start-from $X::l_i_range_loop --opaque $X::batch_invert_in_place \
  --include ff::Field::pow_vartime --dest-file $W/proto.llbc \
  -- --offline --features truncated-challenges,keccak-transcript --lib ) > $W/charon.log 2>&1

echo "3. Aeneas"
$T/aeneas -backend lean -use-lean-modules false -no-progress-bar -namespace Extracted -split-files \
  -dest $W/gen $W/proto.llbc > $W/aeneas.log 2>&1
for f in Types Funs; do diff -q <(grep -v '^import' $W/gen/$f.lean) <(grep -v '^import' $D/lean/Proto/$f.lean); done

echo "4. Lean"
P=""; for p in $F/.lake/packages/*(/) $F/vendor/*(/) $F $T/backends/lean; do [ -d $p/.lake/build/lib/lean ] && P=$P:$p/.lake/build/lib/lean; done
export LEAN_PATH=$W/lean$P PATH=$(echo $F/.toolchain/lean-*/bin):$PATH; mkdir -p $W/lean; cp -R $D/lean/Proto $W/lean/; cd $W/lean
for m in TypesExternal Types FunsExternal Funs Rel InnerProduct RotateOmega ReadN InsertOnes Grouping; do
  lean -o Proto/$m.olean Proto/$m.lean > $W/$m.log 2>&1 || { cat $W/$m.log; exit 1; }
  grep -q "sorry" $W/$m.log && { echo "$m contains sorry"; exit 1; }; cat $W/$m.log
done
echo ok
