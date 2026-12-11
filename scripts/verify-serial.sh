#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake
fresh="$(mktemp -d "$PWD/.lake/verify-olean.XXXXXX")"
# Reuse only pinned external package artifacts and core Lean; never import any
# already built library, Challenge, or Solution from this project.
dep_path="$(lake env printenv LEAN_PATH | python3 -c 'import os,sys; excluded=os.path.realpath(".lake/build/lib/lean"); print(":".join(os.path.abspath(x) for x in sys.stdin.read().strip().split(":") if x and os.path.realpath(x)!=excluded))')"
export LEAN_PATH="$fresh:$dep_path"
lean --version
echo 'Fresh project output; only external pinned package artifacts reused.'
i=0
n="$(wc -l < verification/module-order.txt)"
while IFS= read -r f; do
  i=$((i+1))
  printf '[%d/%d] %s\n' "$i" "$n" "$f"
  out="$fresh/${f%.lean}.olean"
  mkdir -p "$(dirname "$out")"
  lean -o "$out" "$f"
done < verification/module-order.txt
for f in QuantumFormalizations Challenge Solution; do
  lean -o "$fresh/$f.olean" "$f.lean"
done
lean verification/axioms.lean
printf '%s\n' 'import Solution' '#print axioms WernerPalomar.singleCopy' '#print axioms WernerPalomar.twoCopies' | lean --stdin
echo 'FRESH WERNER SOURCE AND WRAPPERS VERIFIED'
