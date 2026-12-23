#!/bin/zsh
# install.sh OUT: puts the Lean that extract.sh wrote to OUT into the package `lean/`.
#
#   * `Types.lean` and `Funs.lean` go to `lean/Extracted/`, as Aeneas wrote them.
#   * The two templates go to `lean/templates/`. The script does not touch the two files made from
#     them by hand: `lean/Extracted/TypesExternal.lean`, a model for each type of the types'
#     template, and `lean/Extracted/FunsExternal.lean`, the functions' template with the tuple's
#     `eq` and `ne` given as models. It says so when a template changed, and shows the change in its
#     axioms, since the file made from it must then be redone.
#
# Then `lake build` in `lean/` compiles the extraction and the proofs (build the main package first).
set -e
OUT=${1:?usage: install.sh OUT}; OUT=${OUT:A}
L=${0:A:h}/lean
[ -f $OUT/Funs.lean ] || { echo "no Funs.lean in $OUT"; exit 1; }
mkdir -p $L/templates
cp $OUT/Types.lean $OUT/Funs.lean $L/Extracted/
for k in Types Funs; do
  if ! cmp -s $OUT/${k}External_Template.lean $L/templates/${k}External_Template.lean; then
    echo "The template ${k}External_Template.lean changed: redo Extracted/${k}External.lean from it."
    diff <(grep -A1 '^axiom' $L/templates/${k}External_Template.lean) \
      <(grep -A1 '^axiom' $OUT/${k}External_Template.lean) || true
  fi
done
cp $OUT/TypesExternal_Template.lean $OUT/FunsExternal_Template.lean $L/templates/
echo "installed $OUT into $L"
