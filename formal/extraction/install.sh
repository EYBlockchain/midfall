#!/bin/zsh
# install.sh OUT: puts the Lean that extract.sh wrote to OUT into the package `lean/`.
#
#   * `Types.lean` and `Funs.lean` go to `lean/Extracted/`, as Aeneas wrote them.
#   * The two templates go to `lean/templates/`. `lean/Extracted/FunsExternal.lean` is the functions'
#     template as it is: its axioms stay axioms (none is used by a theorem of `Equivalence`, as
#     `#print axioms` shows). `lean/Extracted/TypesExternal.lean` is written by hand, a model for each
#     type of the template: the script does not touch it, and says so when the types' template
#     changed, since the models must then be checked again.
#
# Then `lake build` in `lean/` compiles the extraction and the proofs (build the main package first).
set -e
OUT=${1:?usage: install.sh OUT}; OUT=${OUT:A}
L=${0:A:h}/lean
[ -f $OUT/Funs.lean ] || { echo "no Funs.lean in $OUT"; exit 1; }
mkdir -p $L/templates
cp $OUT/Types.lean $OUT/Funs.lean $L/Extracted/
cp $OUT/FunsExternal_Template.lean $L/Extracted/FunsExternal.lean
if ! cmp -s $OUT/TypesExternal_Template.lean $L/templates/TypesExternal_Template.lean; then
  echo "The types' template changed: check Extracted/TypesExternal.lean against it."
  diff <(grep '^axiom' $L/templates/TypesExternal_Template.lean) <(grep '^axiom' $OUT/TypesExternal_Template.lean) || true
fi
cp $OUT/TypesExternal_Template.lean $OUT/FunsExternal_Template.lean $L/templates/
echo "installed $OUT into $L"
