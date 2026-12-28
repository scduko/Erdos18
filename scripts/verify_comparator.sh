#!/bin/sh
# Judge Solution.lean against Challenge.lean with `lake comparator`, as Palomar does: the
# solution is replayed through Lean's kernel and through the independent kernels con-ron and
# NanoDa that ship with the toolchain. Needs `bwrap` (bubblewrap) for the sandbox.
# Run from the project root after fetching the Mathlib cache.
set -eu
for input in comparator.json lean-toolchain; do
  if [ ! -r "$input" ]; then
    echo "Cannot read $input. Run from the project root." >&2
    exit 2
  fi
done
for tool in bwrap lake lean python3; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "$tool is required." >&2
    exit 2
  fi
done
prefix=$(lean --print-prefix)
config=$(mktemp "${TMPDIR:-/tmp}/comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 -I - comparator.json "$config" "$prefix" <<'PY'
import json
import sys

source, destination, prefix = sys.argv[1:]
with open(source, encoding="utf-8") as handle:
    config = json.load(handle)
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
with open(destination, "w", encoding="utf-8") as handle:
    json.dump(config, handle, indent=2)
PY
lake comparator --config "$config"
