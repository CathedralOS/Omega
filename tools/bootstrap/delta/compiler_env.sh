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
DELTA_COMPILER_MANIFEST_SHA256=94e105ad16fc6808c1ee56ab41de3d2a93c8857fdd13ce8eb8e86a6a0b95a9e6
DELTA_COMPILER_COMPOSED_SIZE=298
DELTA_COMPILER_COMPOSED_SHA256=8447f8de5620e4523450aa44704db478408766ce6b06bfcbbe780c4347e4d2fb
DELTA_COMPILER_PACKED_SIZE=153076
DELTA_COMPILER_PACKED_SHA256=4cb0cc4b61d92a02de2a3c536223004a5659f29c872f8863b86c6f320484ce5d
DELTA_COMPILER_SUPPORT_MANIFEST_SIZE=210
DELTA_COMPILER_SUPPORT_MANIFEST_SHA256=fd5d270d1060724161d0cc962b12a6915aa48b9913541d6a851a4d9b7d091903
DELTA_COMPILER_SUPPORT_PACKED_SIZE=4303
DELTA_COMPILER_SUPPORT_PACKED_SHA256=c382183292f8a4df1cbb7f03f029c466706571c57adf5a7c495cd77090a2b1b1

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
