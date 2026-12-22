#!/bin/zsh
# Copies the pinned Rust workspace, adds the test code to the copy, and writes the runs.
#
#   make.sh <work folder> [seed] [runs per function]
#
# Without a seed it writes runs.txt again, with the numbers of runs.args. With a seed it writes
# <work folder>/runs-<seed>.txt. Rust 1.90.0. The repository's own crates are not changed.
set -e
D=${0:A:h}; W=${1:?work folder}; mkdir -p $W; W=${W:A}; R=$W/rust; export PATH=$PATH:$HOME/.cargo/bin
if [ ! -d $R ]; then
  mkdir $R
  git -C $D/../../.. archive 33281c58 Cargo.toml LICENSE README.md \
    aggregation circuits curves proofs zk_stdlib zkir third_party | tar x -C $R
  cp $D/../pin-outputs/Cargo.lock.pin-workspace $R/Cargo.lock
  patch -s -d $R -p1 < $D/rust/visible.patch
fi
mkdir -p $R/function-runs $R/proofs/src/plonk/circuit
cp $D/rust/Cargo.toml $D/rust/main.rs $R/function-runs/
cp $D/rust/function_runs.rs $R/proofs/src/plonk/circuit/
( cd $R && cargo build --offline --release -p function-runs --target-dir $W/target )
if [ -z "$2" ]; then
  $W/target/release/function-runs $(<$D/runs.args) > $D/runs.txt
else
  $W/target/release/function-runs $2 ${3:-2500} > $W/runs-$2.txt
fi
