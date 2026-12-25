#!/usr/bin/env sh
# Materialize the selected Beta-authored Gamma evaluator.
# Source tools/bootstrap/paths.sh first.

[ -n "${OMEGA_PATH_GAMMA_EVALUATOR_SOURCE:-}" ] && [ -n "${OMEGA_PATH_ALPHA:-}" ] || {
  echo "Gamma evaluator: source tools/bootstrap/paths.sh first" >&2
  return 2 2>/dev/null || exit 2
}

. "$OMEGA_REPO_ROOT/tools/bootstrap/beta/artifact_env.sh"

# The composed Delta record binds the result of compiling the Beta source.
GAMMA_EVALUATOR_SOURCE_SIZE=48303
GAMMA_EVALUATOR_SOURCE_SHA256=a588fd718cd1f86a97f55e2f83368b80c5063f233296b091ec7c1561c768a5a6
GAMMA_EVALUATOR_TAPE_SIZE=8447
GAMMA_EVALUATOR_TAPE_SHA256=b2d35f99f8886985306dba1c5bc5309fb2c389b1c80b1fe79b79ed69f7042a0a

require_gamma_evaluator_identity() {
  require_bound_identity "gamma_evaluator.beta" "$OMEGA_PATH_GAMMA_EVALUATOR_SOURCE" \
    "$GAMMA_EVALUATOR_SOURCE_SIZE" "$GAMMA_EVALUATOR_SOURCE_SHA256" \
    "bootstrap/gamma/interpreter/EVALUATOR_PROFILE.md"
}

# The caller owns the output directory and its intermediate tapes.
materialize_gamma_evaluator() (
  dest=$1
  work=$(dirname "$dest") || exit $?
  require_gamma_evaluator_identity || exit $?
  materialize_beta_compiler "$work/beta-seed.exe" || exit $?
  "$work/beta-seed.exe" < "$OMEGA_PATH_BETA_COMPILER_SOURCE" > "$work/beta.tape" || exit $?
  cmp "$work/beta.tape" "$OMEGA_PATH_BETA_COMPILER_TAPE" || exit $?
  stamp_seed "$work/beta.tape" "$OMEGA_PATH_ALPHA/$ALPHA_SEED" "$work/beta.exe" || exit $?
  "$work/beta.exe" < "$OMEGA_PATH_GAMMA_EVALUATOR_SOURCE" > "$work/gamma.tape" || exit $?
  require_bound_identity "gamma.tape" "$work/gamma.tape" \
    "$GAMMA_EVALUATOR_TAPE_SIZE" "$GAMMA_EVALUATOR_TAPE_SHA256" \
    "bootstrap/gamma/interpreter/EVALUATOR_PROFILE.md" || exit $?
  stamp_seed "$work/gamma.tape" "$OMEGA_PATH_ALPHA/$ALPHA_SEED" "$dest"
)
