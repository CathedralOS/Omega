#!/usr/bin/env sh
# Materialize the canonical Gamma-authored Delta compiler closure.
# Source tools/bootstrap/paths.sh first.

[ -n "${OMEGA_PATH_DELTA_COMPILER_SOURCES:-}" ] && [ -n "${OMEGA_PATH_ALPHA:-}" ] || {
  echo "Delta compiler: source tools/bootstrap/paths.sh first" >&2
  return 2 2>/dev/null || exit 2
}

. "$OMEGA_REPO_ROOT/tools/bootstrap/gamma/evaluator_env.sh"

# Bind both source inventories and the composed compiler and support bytes.
DELTA_COMPILER_ENTRY_SIZE=792
DELTA_COMPILER_ENTRY_SHA256=caaccc0f930aed311572dbcfa8ed66eae46ac279d42c85bbf6d2e249e46abcfd
DELTA_COMPILER_MANIFEST_SIZE=2841
DELTA_COMPILER_MANIFEST_SHA256=1f128ad76795d53e725d6016d7b08e9484f76f38d27c600edd1c9ecc78f8f291
DELTA_COMPILER_COMPOSED_SIZE=298
DELTA_COMPILER_COMPOSED_SHA256=5540aa06b7ac0a22ff52d9d9512540d6ad26a28ca95dbc32947acf7d8ffde289
DELTA_COMPILER_PACKED_SIZE=153076
DELTA_COMPILER_PACKED_SHA256=44e0b1624e481806d63ce11566e52e884bee9ff78341d701aaf958c915e6eb51
DELTA_COMPILER_SUPPORT_MANIFEST_SIZE=210
DELTA_COMPILER_SUPPORT_MANIFEST_SHA256=24b359a9cd924f0aaee340cc776f1525787f4f2395c4ee893cd7d21c0288bf0d
DELTA_COMPILER_SUPPORT_PACKED_SIZE=4303
DELTA_COMPILER_SUPPORT_PACKED_SHA256=72301f6d74beea9d6a3a0a86fe96eb90aae7571126474a7b3018eca0bfff5cc8

require_delta_compiler_identity() {
  require_bound_identity "delta_compiler.gamma" \
    "$OMEGA_PATH_DELTA_COMPILER_SOURCE" \
    "$DELTA_COMPILER_ENTRY_SIZE" "$DELTA_COMPILER_ENTRY_SHA256" \
    "bootstrap/delta/compiler/README.md" || return $?
  require_bound_identity "implementation.gamma.sources" \
    "$OMEGA_PATH_DELTA_COMPILER_SOURCES" \
    "$DELTA_COMPILER_MANIFEST_SIZE" "$DELTA_COMPILER_MANIFEST_SHA256" \
    "bootstrap/delta/compiler/README.md" || return $?
  require_bound_identity "support.gamma.sources" \
    "$OMEGA_PATH_DELTA_COMPILER_SUPPORT_SOURCES" \
    "$DELTA_COMPILER_SUPPORT_MANIFEST_SIZE" \
    "$DELTA_COMPILER_SUPPORT_MANIFEST_SHA256" \
    "bootstrap/delta/compiler/README.md" || return $?
  require_bound_identity "delta_compiler.composed" \
    "$OMEGA_PATH_DELTA_COMPILER_COMPOSED" \
    "$DELTA_COMPILER_COMPOSED_SIZE" "$DELTA_COMPILER_COMPOSED_SHA256" \
    "bootstrap/delta/compiler/README.md" || return $?
  DELTA_COMPOSED_EXPECTED="GammaComposedV2
evaluator-sha256 $GAMMA_EVALUATOR_TAPE_SHA256
source-sha256 $DELTA_COMPILER_PACKED_SHA256
source-length $DELTA_COMPILER_PACKED_SIZE
support-sha256 $DELTA_COMPILER_SUPPORT_PACKED_SHA256
support-length $DELTA_COMPILER_SUPPORT_PACKED_SIZE"
  [ "$(cat "$OMEGA_PATH_DELTA_COMPILER_COMPOSED")" = "$DELTA_COMPOSED_EXPECTED" ] || {
    echo "bootstrap artifact: delta_compiler.composed does not bind the selected evaluator, packed closure, and packed support section (bootstrap/gamma/interpreter/COMPOSED_ARTIFACT.md)" >&2
    return 3
  }
  DELTA_IDENTITY_TMP=$(mktemp -d)
  bootstrap_xtask source-closure \
    "$OMEGA_PATH_DELTA_COMPILER_SOURCES" "$DELTA_IDENTITY_TMP/compiler.gamma" \
    --prefix "$OMEGA_PATH_DELTA_COMPILER_SOURCE" || {
      DELTA_IDENTITY_RC=$?
      rm -rf -- "$DELTA_IDENTITY_TMP"
      return "$DELTA_IDENTITY_RC"
    }
  bootstrap_xtask source-closure \
    "$OMEGA_PATH_DELTA_COMPILER_SUPPORT_SOURCES" \
    "$DELTA_IDENTITY_TMP/support.bin" || {
      DELTA_IDENTITY_RC=$?
      rm -rf -- "$DELTA_IDENTITY_TMP"
      return "$DELTA_IDENTITY_RC"
    }
  require_bound_identity "canonical Delta closure" \
    "$DELTA_IDENTITY_TMP/compiler.gamma" \
    "$DELTA_COMPILER_PACKED_SIZE" "$DELTA_COMPILER_PACKED_SHA256" \
    "bootstrap/delta/compiler/delta_compiler.composed" || {
      DELTA_IDENTITY_RC=$?
      rm -rf -- "$DELTA_IDENTITY_TMP"
      return "$DELTA_IDENTITY_RC"
    }
  require_bound_identity "canonical Delta support section" \
    "$DELTA_IDENTITY_TMP/support.bin" \
    "$DELTA_COMPILER_SUPPORT_PACKED_SIZE" \
    "$DELTA_COMPILER_SUPPORT_PACKED_SHA256" \
    "bootstrap/delta/compiler/delta_compiler.composed"
  DELTA_IDENTITY_RC=$?
  rm -rf -- "$DELTA_IDENTITY_TMP"
  return "$DELTA_IDENTITY_RC"
}

# materialize_delta_compiler DEST : write the canonical entry-plus-member
# Gamma source to DEST after the bound identity check. source-closure
# checks every member row and writes atomically; a changed member refuses
# before DEST is written.
materialize_delta_compiler() {
  DELTA_COMPILER_DEST=$1
  require_delta_compiler_identity || return $?
  bootstrap_xtask source-closure \
    "$OMEGA_PATH_DELTA_COMPILER_SOURCES" "$DELTA_COMPILER_DEST" \
    --prefix "$OMEGA_PATH_DELTA_COMPILER_SOURCE"
}

# materialize_delta_support DEST : write the packed bound support section to
# DEST after the same bound identity check. The sealed input of every Delta
# compiler invocation is the edge payload followed by these exact bytes.
materialize_delta_support() {
  DELTA_SUPPORT_DEST=$1
  require_delta_compiler_identity || return $?
  bootstrap_xtask source-closure \
    "$OMEGA_PATH_DELTA_COMPILER_SUPPORT_SOURCES" "$DELTA_SUPPORT_DEST"
}
