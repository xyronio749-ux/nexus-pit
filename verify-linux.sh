#!/usr/bin/env bash
# NX-097, standalone Linux x86-64 verifier. No project source is overwritten.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")" && pwd)
if [ ! -f "$root/SHA256SUMS" ]; then echo 'Extract the complete artifact first.' >&2; exit 2; fi
(cd "$root" && sha256sum --strict -c SHA256SUMS)
if [ "$#" -eq 1 ] && [ "$1" = "--check-inputs" ]; then
  echo 'Input manifest passed. No Lean checks were run.'
  exit 0
fi
if [ "$#" -ne 1 ] || [[ "$1" == -* ]]; then
  echo 'Usage: bash verify-linux.sh --check-inputs OR bash verify-linux.sh NEW_OUTPUT_DIRECTORY' >&2
  exit 2
fi
if [[ "$(uname -s):$(uname -m)" != Linux:x86_64 ]]; then
  echo 'This installer is for Linux x86-64.' >&2; exit 2
fi
for program in bash sha256sum curl git tar zstd python3; do command -v "$program" >/dev/null; done
mkdir -- "$1"
run=$(cd -- "$1" && pwd)
mkdir -p "$run"/{project,logs,cache}
echo "Run directory: $run"
cp -R "$root/NexusPit" "$run/project/"
cp "$root/"{NexusPit.lean,lean-toolchain,lake-manifest.json,lakefile.toml} "$run/project/"
cp "$root/verify/"{Signatures.lean,Audit.lean,Export.lean} "$run/project/"
cp "$root/reference/"{modules.txt,source.before.sha256} "$run/logs/"
cp "$root/verify/run-linux-core.sh" "$run/run-linux.sh"
if [ -n "${NEXUSPIT_LEAN_ROOT:-}" ]; then
  ln -s "$(cd -- "$NEXUSPIT_LEAN_ROOT" && pwd)" "$run/toolchain"
else
  mkdir "$run/toolchain"
  url='https://github.com/leanprover/lean4/releases/download/v4.37.0-rc1/lean-4.37.0-rc1-linux.tar.zst'
  pin='2e1bbb832870bb81b7131cb70b13aec2cc7ed9f22e2bdbb236b86076ae20382d'
  curl -fL --retry 2 "$url" -o "$run/lean.tar.zst"
  printf '%s  %s\n' "$pin" "$run/lean.tar.zst" | sha256sum --strict -c -
  tar --zstd -xf "$run/lean.tar.zst" -C "$run/toolchain" --strip-components=1
fi
export PATH="$run/toolchain/bin:$PATH" MATHLIB_CACHE_DIR="$run/cache"
lean --version | tee "$run/logs/toolchain.txt"
grep -F '0b77e12952ad39077d80d8bd6b66d601f225c321' "$run/logs/toolchain.txt" >/dev/null
python3 - "$root" "$run" <<'PY'
import json,sys
from pathlib import Path
root,run=map(Path,sys.argv[1:])
cfg=json.loads((root/'verify/nanoda.json').read_text())
cfg['export_file_path']=str(run/'logs/nexus_export.ndjson')
cfg['pp_output_path']=str(run/'logs/nanoda_pp.txt')
(run/'logs/nanoda.json').write_text(json.dumps(cfg,indent=2))
(run/'logs/nanoda_pp.txt').touch()
PY
echo 'Fetching the pinned Mathlib cache.'
(cd "$run/project" && lake exe cache get) 2>&1 | tee "$run/logs/cache.log"
test "$(git -C "$run/project/.lake/packages/mathlib" rev-parse HEAD)" = 31ce06eaadf4a200c0e1407c5f10953cf606b8f8
test ! -d "$run/project/.lake/build"
bash "$run/run-linux.sh"
python3 "$root/verify/check-results.py" "$run/logs"
echo "Verification passed. Logs: $run/logs"

