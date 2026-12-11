#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Run after installing the exact project toolchain and Mathlib cache.
# These two independent kernels match the registry verifier's replay plan.
test -x "$(command -v bwrap)"
config="$(mktemp)"
trap 'rm -f "$config"' EXIT
python3 - "$config" "$(lean --print-prefix)" <<'PY'
import json, pathlib, sys
path, prefix = sys.argv[1:]
data = json.loads(pathlib.Path("comparator.json").read_text())
for field in ("enable_nanoda", "external_kernels"):
    data.pop(field, None)
data["external_kernels"] = {"nanoda": [prefix + "/bin/nanoda_bin"],
                            "con-ron": [prefix + "/bin/con-ron"]}
pathlib.Path(path).write_text(json.dumps(data))
PY
lake comparator --config "$config"
