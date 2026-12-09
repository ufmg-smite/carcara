#!/usr/bin/env bash
# Builds Carcara for WebAssembly (target wasm32-unknown-emscripten). See wasm/README.md.
#
# Needs emcc and node on PATH (e.g. `source /path/to/emsdk/emsdk_env.sh`), the Rust target
# (`rustup target add wasm32-unknown-emscripten`), and GMP_WASM_PREFIX: a prefix with include/gmp.h
# and lib/libgmp.a built with emcc.
#
# Env:
#   GMP_WASM_PREFIX  required, see above
#   PROFILE          cargo profile, default release-lto
#   OUT              if set, carcara.js and carcara.wasm are copied to this directory
#   STACK_SIZE       emscripten stack size, default 8MB
#   EXTRA_LINK       extra emcc link arguments, space separated
# Other arguments are passed to `cargo build`.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/.."
: "${GMP_WASM_PREFIX:?set GMP_WASM_PREFIX to a prefix with a GMP built with emcc}"
: "${PROFILE:=release-lto}"
export GMP_WASM_PREFIX
command -v emcc >/dev/null || { echo "emcc not found: source emsdk_env.sh first" >&2; exit 1; }
command -v node >/dev/null || { echo "node not found" >&2; exit 1; }

# The gmp-mpfr-sys build script compiles and runs a C program with `$CC` (it ignores the per-target
# variable), so both are set to the wrapper.
export CC_wasm32_unknown_emscripten="$here/emcc-run.sh"
export CC="$CC_wasm32_unknown_emscripten"

# The default emscripten stack (64 KB) is far too small for the recursive parser, and an overflow
# corrupts memory silently. 8 MB is the Linux main-thread default; STACK_OVERFLOW_CHECK=1 catches some
# of the remaining overflows. The module is modularized: `createCarcara()` returns a fresh instance
# with `FS` and `callMain`, usable in browsers, web workers and node.
LINK=(-sSTACK_SIZE="${STACK_SIZE:-8MB}" -sSTACK_OVERFLOW_CHECK=1 -sALLOW_MEMORY_GROWTH=1
      -sMAXIMUM_MEMORY=4GB -sMODULARIZE=1 -sEXPORT_NAME=createCarcara -sINVOKE_RUN=0
      -sEXIT_RUNTIME=1 -sEXPORTED_RUNTIME_METHODS=FS,callMain -sENVIRONMENT=web,worker,node)
# shellcheck disable=SC2206
LINK+=(${EXTRA_LINK:-})
flags="-L native=$GMP_WASM_PREFIX/lib"
for f in "${LINK[@]}"; do flags+=" -C link-arg=$f"; done
export RUSTFLAGS="$flags ${RUSTFLAGS:-}"

cargo build --profile "$PROFILE" --target wasm32-unknown-emscripten "$@"

dir="target/wasm32-unknown-emscripten/$PROFILE"
if [ -n "${OUT:-}" ]; then
  mkdir -p "$OUT"
  cp "$dir/carcara.js" "$dir/carcara.wasm" "$OUT/"
  echo "Wrote $OUT/carcara.js and $OUT/carcara.wasm"
else
  echo "Wrote $dir/carcara.js and $dir/carcara.wasm"
fi
