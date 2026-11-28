#!/bin/bash
# Full build of the formalization on top of OpenAI's Lean library.
#
#   1. Build github.com/openai/math at commit 3344da59991ed94f9ba711217b29c1d760badfa6
#      following its lean/README (run `lake update` in lean/ so that the bundled
#      compatibility patches are applied; then build at least
#      OAI.LinearAlgebra.FiniteFourier.CharacterSaturation, .RadialPlaneLaws, .RectangleWidth,
#      .PhaseRegroup, .PhaseValueLaws, .Transfer and OAI.LinearAlgebra.SpectralBooks.EveryField).
#   2. OAI_LEAN=/path/to/openai/math/lean ./build-with-oai.sh
#
# The modules are compiled one by one with `lean` against the library's LEAN_PATH,
# so the library itself is not rebuilt. Output: .build/ and the axiom report on stdout.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
OAI=${OAI_LEAN:?set OAI_LEAN to the lean/ directory of github.com/openai/math}
BASE=$(cd "$OAI" && lake env printenv LEAN_PATH 2>/dev/null)
export LEAN_PATH="$BASE:$HERE/.build"
mkdir -p "$HERE/.build/DLin"
cd "$HERE"
for m in Basic Circuit Group Bounds Paths Kronecker Spectral Depth2 DepthD DepthDLogFree; do
  echo "== DLin.$m"
  lean --root="$HERE" -o "$HERE/.build/DLin/$m.olean" "DLin/$m.lean"
done
echo "== Axioms"
lean --root="$HERE" Axioms.lean
