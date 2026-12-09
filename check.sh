#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build GLC1Coarse
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cat > "$tmp/Audit.lean" <<'LEAN'
import GLC1Coarse
open CategoryTheory
set_option warningAsError true
#print axioms GLC1.coarse
#print axioms GLC1.coarseAdjunction
#print axioms GLC1.whittakerNormalization

example : (𝟭 (Type)) ⋙ CategoryTheory.coyoneda.obj (Opposite.op (Fin 2)) ≅
    CategoryTheory.coyoneda.obj (Opposite.op (Fin 2)) :=
  GLC1.whittakerNormalization CategoryTheory.Adjunction.id (Fin 2) (CategoryTheory.Iso.refl _)
LEAN
lake env lean "$tmp/Audit.lean" > "$tmp/result" 2>&1 || {
    cat "$tmp/result"
    exit 1
}
cat "$tmp/result"
python3 - "$tmp/result" <<'PY'
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {"GLC1.coarse", "GLC1.coarseAdjunction", "GLC1.whittakerNormalization"}
seen = {}
for line in open(sys.argv[1]):
    line = line.strip()
    message = re.fullmatch(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[(.*)\])", line)
    if message:
        name, _, deps = message.groups()
        seen[name] = {d.strip() for d in (deps or "").split(",") if d.strip()}
if set(seen) != expected:
    sys.exit(f"Missing or unexpected audit output: {set(seen) ^ expected}")
for name, deps in seen.items():
    if deps - allowed:
        sys.exit(f"{name}: unexpected axioms {deps - allowed}")
PY
