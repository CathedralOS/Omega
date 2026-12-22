#!/usr/bin/env sh

# Developer wrapper for `xtask rust-producer-omission --require omitted`.
#
# When called with no arguments, we enumerate every bootstrap `*.sources`
# manifest and every `tools/bootstrap` step script (excluding
# `check-chain-hygiene.sh`) in `LC_ALL=C` sorted order and pass them explicitly
# as `--manifest` and `--steps` flags so the verifier's own build-time checkout
# never decides the input root under review. Override the verifier binary path
# via `OMEGA_XTASK_BIN` (defaults to `target/release/xtask`).

# Scope boundary: Rust builds this verifier, not a bootstrap stage; the
# source-construction invocation never calls this script.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
OMEGA_REPO_ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd -P)
AUDITOR=${OMEGA_XTASK_BIN:-"$OMEGA_REPO_ROOT/target/release/xtask"}
[ -x "$AUDITOR" ] || {
    echo "Rust producer omission audit: build pure-Omega xtask with: omega build --build-dir target/release/omega-xtask-build tools/xtask/build.omg" >&2
    exit 2
}

# Explicit declarations serve source-archive fixtures too: the verifier's
# build-time checkout must not choose the input root under review.
if [ "$#" -eq 0 ]; then
    cd "$OMEGA_REPO_ROOT"
    manifests=$(find bootstrap/alpha bootstrap/beta bootstrap/gamma/interpreter bootstrap/gamma/compiler \
        bootstrap/delta/compiler bootstrap/epsilon/interpreter bootstrap/epsilon/compiler bootstrap/omega/compiler \
        -type f -name '*.sources')
    manifests=$(printf '%s\n' "$manifests" | LC_ALL=C sort)
    steps=$(find tools/bootstrap -type f -name '*.sh' \
        ! -name 'check-chain-hygiene.sh')
    steps=$(printf '%s\n' "$steps" | LC_ALL=C sort)
    [ -n "$manifests" ] && [ -n "$steps" ] || {
        echo "Rust producer omission audit: empty manifest or step inventory" >&2
        exit 2
    }
    for manifest in $manifests; do
        set -- "$@" --manifest "$manifest"
    done
    for step in $steps; do
        set -- "$@" --steps "$step"
    done
fi
exec "$AUDITOR" rust-producer-omission --root "$OMEGA_REPO_ROOT" "$@" --require omitted
