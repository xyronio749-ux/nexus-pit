#!/bin/bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
export PATH="$root/toolchain/bin:$PATH"
export LEAN_NUM_THREADS=2
O="$root/logs"
cd "$root/project"
printf 'step\texit\tseconds\n' > "$O/linux-status.tsv"
run() {
  local name=$1 start=$SECONDS rc=0
  shift
  "$@" > "$O/$name.log" 2>&1 || rc=$?
  printf '%s\t%s\t%s\n' "$name" "$rc" "$((SECONDS-start))" | tee -a "$O/linux-status.tsv"
  return "$rc"
}
test ! -e .lake/build/lib/lean/NexusPit.olean
run source-before sha256sum --strict -c "$O/source.before.sha256"
while IFS= read -r m; do run "build-$m" lake build --fail-fast "+$m"; done < "$O/modules.txt"
run build-root lake build --fail-fast +NexusPit
run lake-build lake build --fail-fast
run signatures lake env lean Signatures.lean
run audit lake env lean Audit.lean
run axioms lake env lean Export.lean
errors=0
run fresh lake env leanchecker --fresh NexusPit || errors=1
start=$SECONDS
rc=0
lake env leanexport NexusPit -- NexusPit.Formula.pitStd_correct NexusPit.Formula.readK_iff_kStd NexusPit.Formula.representation_hardness_set NexusPit.Formula.representation_hardness_read5 NexusPit.Formula.pitOrig_correct NexusPit.Formula.length_pts_le "NexusPit.Formula.bStd_le'" NexusPit.Formula.satNK_eq NexusPit.Formula.pitK_read5 > "$O/nexus_export.ndjson" 2> "$O/leanexport.log" || rc=$?
printf 'leanexport\t%s\t%s\n' "$rc" "$((SECONDS-start))" | tee -a "$O/linux-status.tsv"
if [ "$rc" = 0 ]; then
 run export-sha sha256sum "$O/nexus_export.ndjson"
 run export-kernel lake env leanchecker --from-export "$O/nexus_export.ndjson" || errors=1
 run nanoda lake env nanoda_bin "$O/nanoda.json" || errors=1
else
 errors=1
fi
run source-after sha256sum --strict -c "$O/source.before.sha256"
exit "$errors"
