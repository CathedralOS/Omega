#!/usr/bin/env sh
# Local trust check for the host's Alpha seed, end to end:
#   provenance  - reproduce the three seeds from their audited sources
#   container   - validate each immutable native image and its identity
#   behavior    - it realizes SEMANTICS.md (conformance.sh, every opcode + edge);
#   reconstruction - the VM reproduces the admitted Beta compiler tape.
# Run after touching a seed; this is the per-platform acceptance gate.
# `--edge` omits the native-source provenance rebuild. The direct compiler
# chain starts from the already selected/audited seed and needs behavior plus
# exact Beta compiler construction; rebuilding the native container is a separate
# supply-chain diagnostic, not another compiler-correctness premise.
OMEGA_GATE_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
GATE_DIR=${OMEGA_REPO_ROOT:-$OMEGA_GATE_DIR}
GATE_ENVS=alpha/seed_env.sh
. "$OMEGA_GATE_DIR/../support/gate_env.sh" || exit $?
rc=0

ALPHA_VERIFY_MODE=full
if [ "$#" -gt 1 ]; then
  echo "usage: $0 [--edge]" >&2
  exit 2
fi
if [ "$#" -eq 1 ]; then
  [ "$1" = --edge ] || {
    echo "usage: $0 [--edge]" >&2
    exit 2
  }
  ALPHA_VERIFY_MODE=edge
fi

if [ "$ALPHA_VERIFY_MODE" = full ]; then
  echo "--- provenance (supply-chain diagnostic) ---"
  # Each leg records whether it actually ran a comparison so the summary can
  # say when the diagnostic degraded to the --edge surface instead of silently
  # claiming provenance evidence that no host toolchain produced.
  provenance_ran=0
  provenance_skipped=0
  # LLVM emits a deterministic UUID and ad-hoc signature. The output
  # basename is the signing identifier. Compare every byte on any host.
  if command -v llvm-mc >/dev/null && command -v ld64.lld >/dev/null; then
    provenance_ran=$((provenance_ran + 1))
    TMP=$(mktemp -d)
    if llvm-mc -triple=arm64-apple-macos11 -filetype=obj "$OMEGA_PATH_ALPHA/alpha_arm64_macos.s" -o "$TMP/mac.o" &&
       ld64.lld -arch arm64 -platform_version macos 11.0 11.0 -adhoc_codesign -o "$TMP/alpha_arm64_macos" "$TMP/mac.o" "$OMEGA_REPO_ROOT/tools/bootstrap/alpha/libSystem.tbd" &&
       cmp "$TMP/alpha_arm64_macos" "$OMEGA_PATH_ALPHA/alpha_arm64_macos"; then
      echo "provenance ✓ — alpha_arm64_macos reproduces from alpha_arm64_macos.s"
    else
      echo "provenance FAIL — check llvm-mc and ld64.lld (LLVM 19.1.7)"
      rc=1
    fi
    rm -rf "$TMP"
  else
    echo "provenance SKIP — LLVM llvm-mc or ld64.lld missing"
    provenance_skipped=$((provenance_skipped + 1))
  fi

  # The Windows forge can also run on any host.
  if [ -x "$OMEGA_XTASK_BIN" ]; then
    provenance_ran=$((provenance_ran + 1))
    if bootstrap_xtask alpha-forge \
        "$OMEGA_PATH_ALPHA/alpha_x64_windows.hex" --check \
        "$OMEGA_PATH_ALPHA/alpha_x64_windows.exe"; then
      echo "provenance ✓ — alpha_x64_windows.exe reproduces from alpha_x64_windows.hex (committed forge)"
    else
      echo "provenance FAIL — committed binary differs from a forge of its listing"; rc=1
    fi
  else
    echo "provenance MANUAL — audit $ALPHA_SEED against its .hex listing (committed forge needs the built xtask binary)"
    provenance_skipped=$((provenance_skipped + 1))
  fi

  # The third audited seed is a static ELF64 whose provenance is a byte-exact
  # GNU binutils rebuild of alpha_x64_linux.s (as --64 + ld -s --build-id=none).
  # That toolchain produces ELF only on Linux x86-64, so the clone check lives
  # there — the same shape as the macOS leg living under Xcode clang.
  if [ "$(uname -s)-$(uname -m)" = "Linux-x86_64" ]; then
    if command -v as >/dev/null 2>&1 && command -v ld >/dev/null 2>&1; then
      provenance_ran=$((provenance_ran + 1))
      TMP=$(mktemp -d)
      if as --64 -o "$TMP/a.o" "$OMEGA_PATH_ALPHA/alpha_x64_linux.s" 2>"$TMP/err" &&
         ld -s -o "$TMP/rebuilt" --build-id=none -e _start "$TMP/a.o" 2>>"$TMP/err"; then
        if cmp -s "$TMP/rebuilt" "$OMEGA_PATH_ALPHA/alpha_x64_linux"; then
          echo "provenance ✓ — alpha_x64_linux reproduces from alpha_x64_linux.s (GNU binutils)"
        else
          echo "provenance FAIL — committed alpha_x64_linux differs from a rebuild of its source"; rc=1
        fi
      else
        echo "provenance FAIL — alpha_x64_linux rebuild errored:"; sed 's/^/  /' "$TMP/err"; rc=1
      fi
      rm -rf "$TMP"
    else
      echo "provenance SKIP — GNU binutils as/ld not found for alpha_x64_linux rebuild"
      provenance_skipped=$((provenance_skipped + 1))
    fi
  fi
fi

# The container leg inspects the committed seeds' native structure, so it runs
# on any host where the Omega compiler is available, including ones that cannot execute a seed.
echo "--- container (all three seeds' native structure) ---"
if sh "$OMEGA_REPO_ROOT/tests/bootstrap/interpreted/alpha/container.sh"; then :; else rc=1; fi

# Seed-execution legs need a host that can run an audited Alpha container
# (seed_env.sh's ALPHA_SEED_EXECUTABLE). On any other host they refuse
# (exit 2 at the leaf gates), and the edge then reports unavailable rather
# than failed: no seed case ran, so none failed.
refused=0

echo "--- behavior (conformance) ---"
if [ "$ALPHA_SEED_EXECUTABLE" = 1 ]; then
  if sh "$OMEGA_REPO_ROOT/tests/bootstrap/interpreted/alpha/conformance.sh"; then :; else rc=1; fi
else
  echo "alpha conformance: requires macOS arm64, Linux x86-64, or Windows x64" >&2
  refused=1
fi

echo "--- reconstruction (trusted Beta compiler) ---"
if [ "$ALPHA_SEED_EXECUTABLE" = 1 ]; then
  if sh "$OMEGA_REPO_ROOT/tests/bootstrap/interpreted/beta/compiler/reconstruction.sh"; then :; else rc=1; fi
else
  echo "Beta compiler reconstruction: requires macOS arm64, Linux x86-64, or Windows x64" >&2
  refused=1
fi

echo "--- finite root audit (diagnostic decoder/correspondence) ---"
if ROOT_AUDIT_BIN=$(ensure_bootstrap_tool root_audit "$OMEGA_REPO_ROOT/tests/bootstrap/interpreted/beta/compiler/root_audit"); then
  if "$ROOT_AUDIT_BIN" --root "$OMEGA_REPO_ROOT"; then :; else rc=1; fi
else
  rc=1
fi

echo "--- shared hexadecimal prefix (strict grammar) ---"
if [ "$ALPHA_SEED_EXECUTABLE" = 1 ]; then
  if sh "$OMEGA_REPO_ROOT/tests/bootstrap/interpreted/beta/compiler/word-prefix.sh"; then :; else rc=1; fi
else
  echo "Beta word prefix: requires macOS arm64, Linux x86-64, or Windows x64" >&2
  refused=1
fi

echo ""
if [ $rc != 0 ]; then
  echo "alpha seed verification FAILED"
elif [ $refused != 0 ]; then
  echo "Alpha-to-Beta edge UNAVAILABLE — seed execution requires macOS arm64, Linux x86-64, or Windows x64"
  rc=2
elif [ "$ALPHA_VERIFY_MODE" = full ]; then
  if [ "$provenance_ran" -eq 0 ]; then
    echo "Alpha-to-Beta edge VERIFIED (behavior + exact Beta compiler construction; provenance diagnostic degraded — every leg skipped)"
  elif [ "$provenance_skipped" -ne 0 ]; then
    echo "Alpha-to-Beta edge VERIFIED (provenance diagnostic + behavior + Beta compiler construction; $provenance_skipped provenance leg(s) skipped)"
  else
    echo "Alpha-to-Beta edge VERIFIED (provenance diagnostic + behavior + Beta compiler construction)"
  fi
else
  echo "Alpha-to-Beta edge VERIFIED (behavior + exact Beta compiler construction; provenance diagnostic omitted)"
fi
exit $rc
