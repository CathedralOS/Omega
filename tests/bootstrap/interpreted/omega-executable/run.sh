#!/usr/bin/env sh
set -eu

GATE_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
GATE_ENVS="alpha/seed_env.sh beta/artifact_env.sh delta/compiler_env.sh epsilon/evaluator_env.sh omega/compiler_env.sh"
. "$GATE_DIR/../../support/gate_env.sh"

# --identity is a lone flag: it materializes every bound artifact and checks
# every wrapper-side identity without executing the seed, so a host
# with the materializer and a SHA-256 tool can check the
# gate's non-executing surface. Every other argument belongs to the Omega
# gate binary (`tests/bootstrap/interpreted/omega-executable/cli/build.omg`) and
# passes through unchanged; the default run still requires a seed host.
IDENTITY_ONLY=0
if [ "$#" -eq 1 ] && [ "$1" = --identity ]; then
    IDENTITY_ONLY=1
fi

if [ "$IDENTITY_ONLY" = 0 ]; then
    require_seed_execution_host "Omega executable"
    export ALPHA_SEED ALPHA_SEED_SHA256
fi

OUTPUT_DIR=${OMEGA_EXECUTABLE_BUILD_DIR:-"$OMEGA_REPO_ROOT/build/omega-executable"}
mkdir -p "$OUTPUT_DIR"
# Bound materializers refuse before writing when the canonical entry,
# manifest, members, packed closure, or composed record differ from the
# audited edge records.
materialize_delta_compiler "$OUTPUT_DIR/delta_compiler.gamma"
materialize_delta_support "$OUTPUT_DIR/support.bin"
materialize_epsilon_evaluator "$OUTPUT_DIR/epsilon_compiler.delta"
materialize_omega_compiler "$OUTPUT_DIR/omega_compiler.epsilon"
require_omega_executable_entries_identity
require_beta_compiler_identity
if [ "$IDENTITY_ONLY" = 1 ]; then
    materialize_gamma_evaluator "$OUTPUT_DIR/evaluator.exe" >/dev/null
    # The executing path delegates its remaining pins to the Omega gate binary; this leg
    # covers the execution-adapter record through its shared env-file
    # identity instead.
    require_epsilon_execution_driver_identity
    echo "Omega executable: identity legs green; execution legs need a seed host"
    exit 0
fi
# Start from the audited Alpha container and admitted Beta tape. Successor
# execution uses the constructed bytes, with every native status checked by
# set -e before comparison or publication as the next executable.
materialize_beta_compiler "$OUTPUT_DIR/beta-seed.exe" >/dev/null
"$OUTPUT_DIR/beta-seed.exe" < "$OMEGA_PATH_BETA_COMPILER_SOURCE" > "$OUTPUT_DIR/beta.tape"
cmp "$OUTPUT_DIR/beta.tape" "$OMEGA_PATH_BETA_COMPILER_TAPE"
stamp_seed "$OUTPUT_DIR/beta.tape" "$OMEGA_PATH_ALPHA/$ALPHA_SEED" "$OUTPUT_DIR/beta.exe" >/dev/null
require_gamma_evaluator_identity
"$OUTPUT_DIR/beta.exe" < "$OMEGA_PATH_GAMMA_EVALUATOR_SOURCE" > "$OUTPUT_DIR/gamma.tape"
cmp "$OUTPUT_DIR/gamma.tape" "$OMEGA_PATH_GAMMA_EVALUATOR_TAPE"
stamp_seed "$OUTPUT_DIR/gamma.tape" "$OMEGA_PATH_ALPHA/$ALPHA_SEED" "$OUTPUT_DIR/evaluator.exe" >/dev/null
echo "Beta self-reconstruction and Gamma source construction: byte-exact"
# Native Omega gate executable receives host paths, including any path options supplied by the caller.
GATE_BIN=$(ensure_bootstrap_tool omega_executable "$GATE_DIR/cli") || exit $?
OMEGA_BOOTSTRAP_ROUTE_BIN=$(ensure_bootstrap_tool bootstrap_route "$OMEGA_REPO_ROOT/tests/bootstrap/route/cli") || exit $?
OMEGA_DEPLOYMENT_COMPILER_BIN=$(ensure_bootstrap_tool deployment_compiler "$OMEGA_REPO_ROOT/tests/bootstrap/independent/epsilon/deployment_compiler/cli") || exit $?
export OMEGA_BOOTSTRAP_ROUTE_BIN OMEGA_DEPLOYMENT_COMPILER_BIN
if [ "$(uname -s)" = Linux ]; then
    OMEGA_LINUX_IMAGE_COMPILER_BIN=$(ensure_bootstrap_tool linux_image_compiler "$OMEGA_REPO_ROOT/tests/bootstrap/independent/native/linux_image_compiler") || exit $?
    export OMEGA_LINUX_IMAGE_COMPILER_BIN
fi
OUTPUT_DIR_ARG=$OUTPUT_DIR
DRIVER_ARG=$OMEGA_PATH_EPSILON_EXECUTION_DRIVER
if command -v cygpath >/dev/null 2>&1; then
    OUTPUT_DIR_ARG=$(cygpath -w "$OUTPUT_DIR_ARG")
    DRIVER_ARG=$(cygpath -w "$DRIVER_ARG")
    ARG_COUNT=$#
    ARG_POS=1
    WAIT_FOR_PATH=0
    while [ "$ARG_POS" -le "$ARG_COUNT" ]; do
        CURRENT_ARG=$1
        shift
        if [ "$WAIT_FOR_PATH" = 1 ]; then
            CURRENT_ARG=$(cygpath -w "$CURRENT_ARG")
            WAIT_FOR_PATH=0
        else
            case "$CURRENT_ARG" in
                --fixed-point-request|--source|--receipt-cache|--emit-inputs)
                    WAIT_FOR_PATH=1
                    ;;
            esac
        fi
        set -- "$@" "$CURRENT_ARG"
        ARG_POS=$((ARG_POS + 1))
    done
fi
exec "$GATE_BIN" "$OUTPUT_DIR_ARG" "$DRIVER_ARG" "$@"
