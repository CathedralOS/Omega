#!/usr/bin/env sh
# Materialize the canonical Epsilon-written Omega compiler closure.
# Source tools/bootstrap/paths.sh first.

[ -n "${OMEGA_PATH_OMEGA_COMPILER_SOURCES:-}" ] && [ -n "${OMEGA_PATH_ALPHA:-}" ] || {
  echo "Omega compiler: source tools/bootstrap/paths.sh first" >&2
  return 2 2>/dev/null || exit 2
}

. "$OMEGA_REPO_ROOT/tools/bootstrap/alpha/seed_env.sh"

# Check the packed identity independently after xtask verifies the rows.
require_omega_compiler_identity() (
  {
    IFS= read -r header && read -r marker kind size digest
  } < "$OMEGA_PATH_OMEGA_COMPILER_SOURCES" || return 1
  [ "$header" = EpsilonSourceClosureV2 ] && [ "$marker" = "#" ] && [ "$kind" = packed ] || return 1
  require_packed_closure_identity "$OMEGA_PATH_OMEGA_COMPILER_SOURCES" compiler.epsilon \
    "$size" "$digest" \
    "$OMEGA_PATH_OMEGA_COMPILER_SOURCES" "canonical Omega compiler closure" "Omega compiler source closure"
)

# materialize_omega_compiler writes the packed compiler
# Epsilon source to DEST after the bound identity check. source-closure
# checks every member row and writes atomically; a changed member refuses
# before DEST is written.
materialize_omega_compiler() {
  OMEGA_COMPILER_DEST=$1
  require_omega_compiler_identity || return $?
  bootstrap_xtask source-closure \
    "$OMEGA_PATH_OMEGA_COMPILER_SOURCES" "$OMEGA_COMPILER_DEST"
}

require_omega_executable_entries() (
  for entry in main.epsilon main_compiler_request.epsilon matrix/controls.epsilon \
    matrix/controls_b.epsilon matrix/controls_c.epsilon matrix/controls_d.epsilon \
    matrix/controls_e.epsilon matrix/controls_f.epsilon matrix/controls_g.epsilon \
    matrix/controls_h.epsilon matrix/controls_i.epsilon matrix/controls_j.epsilon
  do
    path=$OMEGA_PATH_OMEGA_EXECUTABLE_ENTRIES/$entry
    [ -f "$path" ] && [ -s "$path" ] && [ ! -L "$path" ] || {
      echo "missing or misplaced executable entry: $path" >&2
      return 1
    }
  done
)
