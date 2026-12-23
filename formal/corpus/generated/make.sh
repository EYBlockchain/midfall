#!/bin/zsh
# Makes the generated keys again, in a work folder outside the repository.
#
#   make.sh <work folder> [first seed] [number of seeds]
#
# Copies the pin 33281c58 with ../direct-outputs/pin-to-direct.patch, and the helper of
# ../pin-outputs with ../direct-outputs/helper.patch and main.patch; builds it; writes into
# <work folder>/out the keys of the seeds (default: 0 to 119), the changed shapes, the reduced key
# of seed 65, and the probes (keys made by hand for the findings). Rust 1.90.0 with the crates in
# Cargo's cache, and solc 0.8.30 named `solc` in PATH. The repository's own crates are not changed.
# Four jobs build; set JOBS for another number.
set -e
D=${0:A:h}; W=${1:?work folder}; mkdir -p $W; W=${W:A}; T=$W/tree; H=$W/helper; O=$W/out
if [ ! -d $T ]; then
  mkdir $T
  git -C $D/../../.. archive 33281c58 Cargo.toml LICENSE README.md \
    aggregation circuits curves proofs zk_stdlib zkir third_party | tar x -C $T
  patch -s -d $T -p1 < $D/../direct-outputs/pin-to-direct.patch
  cp $D/../pin-outputs/Cargo.lock.pin-workspace $T/Cargo.lock
fi
if [ ! -d $H ]; then
  cp -R $D/../pin-outputs/helper $H
  mv $H/Cargo.toml.txt $H/Cargo.toml; mv $H/Cargo.lock.txt $H/Cargo.lock
  patch -s -d $H -p1 < $D/../direct-outputs/helper.patch
  patch -s -d $H -p1 < $D/main.patch
  perl -pi -e "s|PIN_TREE|$T|g" $H/Cargo.toml
fi
( cd $H && cargo build --release --locked --offline -j ${JOBS:-4} --target-dir $W/target )
B=$W/target/release/pin-corpus
$B generated $O ${2:-0} ${3:-120}
$B variants $O
$B reduce $O 65
$B probes $O
