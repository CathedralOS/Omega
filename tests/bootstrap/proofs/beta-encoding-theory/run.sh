#!/usr/bin/env sh
set -eu

GATE_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
GATE_ENVS="gamma/evaluator_env.sh"
. "$GATE_DIR/../../support/gate_env.sh"
. "$GATE_DIR/../sources_env.sh"

MODE=
ENCODING_OUT=
case "${1:-}" in
    '') MODE=--gate ;;
    --subject-shape) MODE=--subject-shape ;;
    --counter-cost) MODE=--counter-cost ;;
    --full-subject) MODE=--full-subject ;;
    --mutations) MODE=--mutations ;;
    --mutations-self-test) MODE=--mutations-self-test ;;
    --produce-request)
        MODE=--produce-request
        ENCODING_OUT=${2:-}
        [ "$ENCODING_OUT" != "" ] || { echo "run.sh --produce-request requires an output path" >&2; exit 2; }
        ;;
    *) echo "usage: run.sh [--subject-shape|--counter-cost|--full-subject|--mutations|--mutations-self-test|--produce-request PATH]" >&2; exit 2 ;;
esac
[ "$#" -le 1 ] || [ "$1" = "--produce-request" -a "$#" -eq 2 ] || {
    echo "usage: run.sh [--subject-shape|--counter-cost|--full-subject|--mutations|--mutations-self-test|--produce-request PATH]" >&2
    exit 2
}

OMEGA_CLI=${OMEGA_BIN:-$(command -v omega || true)}
if [ -z "$OMEGA_CLI" ] && [ -x "$OMEGA_REPO_ROOT/target/release/omega" ]; then
    OMEGA_CLI="$OMEGA_REPO_ROOT/target/release/omega"
fi
if [ -z "$OMEGA_CLI" ] && [ -x "$OMEGA_REPO_ROOT/target/release/omega.exe" ]; then
    OMEGA_CLI="$OMEGA_REPO_ROOT/target/release/omega.exe"
fi
[ -n "$OMEGA_CLI" ] || {
    echo "Beta encoding theory: skipped (omega absent)"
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

if [ "$MODE" = "--full-subject" ] || [ "$MODE" = "--produce-request" ] || [ "$MODE" = "--mutations-self-test" ]; then
    require_beta_encoding_theory_identity
    require_gamma_evaluator_identity
else
    require_seed_execution_host "Beta encoding theory"
fi

ENCODING_TMP=$(mktemp -d)
trap 'rm -rf -- "$ENCODING_TMP"' EXIT HUP INT TERM

GATE_BUILD_DIR="$ENCODING_TMP/gate-build"
GATE_BUILD_HOST=$(to_host_path "$GATE_BUILD_DIR")
GATE_MANIFEST_HOST=$(to_host_path "$GATE_DIR/runner/build.omg")
if ! "$OMEGA_CLI" build --build-dir "$GATE_BUILD_HOST" "$GATE_MANIFEST_HOST" >/dev/null 2>&1; then
    "$OMEGA_CLI" build --no-opt --build-dir "$GATE_BUILD_HOST" "$GATE_MANIFEST_HOST" >/dev/null
fi
GATE_EXE="$GATE_BUILD_DIR/omega-program"
if [ -x "$GATE_BUILD_DIR/omega-program.exe" ]; then
    GATE_EXE="$GATE_BUILD_DIR/omega-program.exe"
fi

GIT_CLI=${GIT_BIN:-$(command -v git || true)}
if [ "$MODE" = "--full-subject" ] || [ "$MODE" = "--produce-request" ] || [ "$MODE" = "--mutations-self-test" ] || [ "$MODE" = "--mutations" ]; then
    [ -n "$GIT_CLI" ] || {
        echo "Beta encoding theory: git is required for full-subject and mutation modes" >&2
        exit 1
    }
    GIT_HOST=$(to_host_path "$GIT_CLI")
    REPO_HOST=$(to_host_path "$OMEGA_REPO_ROOT")
    if [ "$MODE" = "--full-subject" ]; then
        trap '' PIPE
        "$GATE_EXE" --full-subject "$GIT_HOST" "$REPO_HOST"
        exit $?
    fi
    if [ "$MODE" = "--produce-request" ]; then
        trap '' PIPE
        "$GATE_EXE" --produce-request "$GIT_HOST" "$REPO_HOST" "$(to_host_path "$ENCODING_OUT")"
        exit $?
    fi
    if [ "$MODE" = "--mutations-self-test" ]; then
        trap '' PIPE
        "$GATE_EXE" --mutations-self-test "$GIT_HOST" "$REPO_HOST"
        exit $?
    fi
fi

# The bound member closures are checked against their audited records; the
# bound prefix entries — this gate's producer entry and the shared
# derivation-checking diagnostic entry — pack on top of those bound members.
require_beta_encoding_theory_identity
require_beta_encoding_producer_entry_identity
bootstrap_xtask source-closure \
    "$OMEGA_PATH_BETA_ENCODING_SOURCES" \
    "$ENCODING_TMP/producer.gamma" --prefix "$GATE_DIR/main.gamma"
require_derivation_checker_identity
require_derivation_checking_entry_identity
bootstrap_xtask source-closure \
    "$OMEGA_PATH_DERIVATION_CHECKER_SOURCES" \
    "$ENCODING_TMP/checker.gamma" \
    --prefix "$OMEGA_PATH_DERIVATION_CHECKING_ENTRY"
materialize_gamma_evaluator "$ENCODING_TMP/gamma.tape" >/dev/null
OMEGA_ALPHA_SEED=$(to_host_path "$OMEGA_PATH_ALPHA/$ALPHA_SEED")
export OMEGA_ALPHA_SEED

PREPARED_HOST=$(to_host_path "$ENCODING_TMP")
GATE_HOST=$(to_host_path "$GATE_DIR")
CHECKING_DIR=$(CDPATH= cd -- "$(dirname -- "$OMEGA_PATH_DERIVATION_CHECKING_ENTRY")" && pwd -P)
CHECKING_HOST=$(to_host_path "$CHECKING_DIR")

case "$MODE" in
    --gate)
        trap '' PIPE
        "$GATE_EXE" --gate "$PREPARED_HOST" "$GATE_HOST" "$CHECKING_HOST"
        ;;
    --subject-shape)
        trap '' PIPE
        "$GATE_EXE" --subject-shape "$PREPARED_HOST" "$GATE_HOST" "$CHECKING_HOST" \
            "$(to_host_path "$OMEGA_PATH_GAMMA_EVALUATOR_SOURCE")" \
            "$(to_host_path "$ENCODING_TMP/gamma.tape")"
        ;;
    --counter-cost)
        trap '' PIPE
        "$GATE_EXE" --counter-cost "$PREPARED_HOST" "$GATE_HOST" "$CHECKING_HOST" \
            "$(to_host_path "$OMEGA_PATH_GAMMA_EVALUATOR_SOURCE")"
        ;;
    --mutations)
        trap '' PIPE
        "$GATE_EXE" --mutations "$PREPARED_HOST" "$GATE_HOST" "$CHECKING_HOST" \
            "$GIT_HOST" "$REPO_HOST"
        ;;
esac
