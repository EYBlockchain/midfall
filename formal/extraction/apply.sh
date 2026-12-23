#!/bin/zsh
# apply.sh <work folder>: the patched crate of docs/EXTRACTION-PLAN.md.
#
# Copies the Rust workspace at the pin into <work folder>/rust, makes it a git repository with the
# pinned text as its first commit, and applies patches/*.patch in the order of their names, one commit
# each. A patch that does not apply exactly stops the script. The real crates are not changed.
set -e
D=${0:A:h}; F=$D/..; W=${1:?work folder}; mkdir -p $W; W=${W:A}
PIN=33281c58
[ -e $W/rust ] && { echo "$W/rust exists; give an empty folder"; exit 1; }
mkdir -p $W/rust
git -C $F/.. archive $PIN Cargo.toml LICENSE README.md aggregation circuits curves proofs zk_stdlib zkir \
  third_party | tar x -C $W/rust
cp $F/corpus/pin-outputs/Cargo.lock.pin-workspace $W/rust/Cargo.lock
cd $W/rust
git init -q; git add -A; git -c user.name=apply -c user.email=apply@localhost commit -qm "pin $PIN"
P=($D/patches/*.patch(N))
for p in $P; do
  git apply --whitespace=nowarn $p || { echo "does not apply: ${p:t}"; exit 1; }
  git add -A; git -c user.name=apply -c user.email=apply@localhost commit -qm "${p:t:r}"
done
echo "$W/rust: pin $PIN and ${#P} patches"
