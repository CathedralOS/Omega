#!/usr/bin/env sh
set -eu

GATE_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
GATE_LABEL="Derivation substitution"
GATE_ENVS="alpha/seed_env.sh gamma/evaluator_env.sh"
. "$GATE_DIR/../../support/gate_env.sh"
. "$GATE_DIR/../sources_env.sh"
require_seed_execution_host "$GATE_LABEL"

OMEGA_CLI=${OMEGA_BIN:-$(command -v omega || true)}
if [ -z "$OMEGA_CLI" ] && [ -x "$OMEGA_REPO_ROOT/target/release/omega" ]; then
    OMEGA_CLI="$OMEGA_REPO_ROOT/target/release/omega"
fi
if [ -z "$OMEGA_CLI" ] && [ -x "$OMEGA_REPO_ROOT/target/release/omega.exe" ]; then
    OMEGA_CLI="$OMEGA_REPO_ROOT/target/release/omega.exe"
fi
[ -n "$OMEGA_CLI" ] || {
    echo "$GATE_LABEL: skipped (omega absent)"
    exit 0
}

to_host_path() {
    if command -v cygpath >/dev/null 2>&1; then
        cygpath -w "$1"
    else
        printf '%s' "$1"
    fi
}

if [ -z "${OMEGA_LIBRARY_ROOT:-}" ]; then
    OMEGA_LIBRARY_ROOT=$(to_host_path "$OMEGA_REPO_ROOT/source/library")
    export OMEGA_LIBRARY_ROOT
fi

SUBSTITUTION_TMP=$(mktemp -d)
trap 'rm -rf -- "$SUBSTITUTION_TMP"' EXIT HUP INT TERM
# The bound materializer refuses before writing when the canonical manifest,
# members, or packed member closure differ from the audited proof record.
# The gate's bound diagnostic prefix and per-vector entries pack on top of
# those bound members.
materialize_derivation_checker "$SUBSTITUTION_TMP/implementation.gamma"
require_derivation_substitution_prefixes_identity
materialize_gamma_evaluator "$SUBSTITUTION_TMP/gamma.tape" >/dev/null
OMEGA_ALPHA_SEED=$(to_host_path "$OMEGA_PATH_ALPHA/$ALPHA_SEED")
export OMEGA_ALPHA_SEED

GATE_BUILD_DIR="$SUBSTITUTION_TMP/gate-build"
GATE_BUILD_HOST=$(to_host_path "$GATE_BUILD_DIR")
GATE_MANIFEST_HOST=$(to_host_path "$GATE_DIR/runner/build.omg")
if ! "$OMEGA_CLI" build --build-dir "$GATE_BUILD_HOST" "$GATE_MANIFEST_HOST" >/dev/null 2>&1; then
    "$OMEGA_CLI" build --no-opt --build-dir "$GATE_BUILD_HOST" "$GATE_MANIFEST_HOST" >/dev/null
fi
GATE_EXE="$GATE_BUILD_DIR/omega-program"
if [ -x "$GATE_BUILD_DIR/omega-program.exe" ]; then
    GATE_EXE="$GATE_BUILD_DIR/omega-program.exe"
fi

trap '' PIPE
"$GATE_EXE" "$(to_host_path "$SUBSTITUTION_TMP")" "$(to_host_path "$GATE_DIR")"
