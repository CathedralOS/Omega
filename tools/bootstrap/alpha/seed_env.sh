#!/usr/bin/env sh
# Immutable seed identities from bootstrap/alpha/README.md.
ALPHA_SEED_ARM64_MACOS_SIZE=50592
ALPHA_SEED_ARM64_MACOS_SHA256=ce561026c470693ef5eb6b155b7ee343b5f1f5f078c9d76483989263ace2cb90
ALPHA_SEED_X64_WINDOWS_SIZE=5120
ALPHA_SEED_X64_WINDOWS_SHA256=18fac1182a2f86851a8b5fa5b2be159d42966c4f51806bc00384839535b06eba
ALPHA_SEED_X64_LINUX_SIZE=10528
ALPHA_SEED_X64_LINUX_SHA256=f282d7ad00162eb9139256c496e45280ea4f9af39eaaab627b0aa0c67614be5c

case "$(uname -s)-$(uname -m)" in
  Darwin-arm64)
    ALPHA_SEED=alpha_arm64_macos
    ALPHA_SEED_SIZE=$ALPHA_SEED_ARM64_MACOS_SIZE
    ALPHA_SEED_SHA256=$ALPHA_SEED_ARM64_MACOS_SHA256
    ;;
  Linux-x86_64)
    ALPHA_SEED=alpha_x64_linux
    ALPHA_SEED_SIZE=$ALPHA_SEED_X64_LINUX_SIZE
    ALPHA_SEED_SHA256=$ALPHA_SEED_X64_LINUX_SHA256
    ;;
  *)
    ALPHA_SEED=alpha_x64_windows.exe
    ALPHA_SEED_SIZE=$ALPHA_SEED_X64_WINDOWS_SIZE
    ALPHA_SEED_SHA256=$ALPHA_SEED_X64_WINDOWS_SHA256
    ;;
esac

# Seed-execution hosts: the OS/arch pairs that can exec an audited Alpha
# container — the arm64 Mach-O seed on macOS arm64, the static x86-64 ELF
# seed on Linux, and the PE32+ x64 seed under the Windows build shells. Every
# seed-executing gate reads this flag rather than repeating the uname match,
# so admitting a new audited container/host pair is one edit here, not a
# sweep across every gate.
ALPHA_SEED_EXECUTABLE=0
case "$(uname -s)-$(uname -m)" in
  Darwin-arm64|Linux-x86_64|MINGW*-x86_64|MSYS*-x86_64) ALPHA_SEED_EXECUTABLE=1 ;;
esac

# MSYS shells (Git Bash) normalize the raw process exit DWORD: the audited
# Trap's STATUS_ILLEGAL_INSTRUCTION (0xC000001D) still surfaces as SIGILL
# (132), but every other sign-bit-set code — including a halt whose register
# sign-extends into the DWORD — observes as 127, hiding the authored low byte.
# Seed-executing gates that pin byte-level exit expectations take the native
# subprocess route (tests/bootstrap/interpreted/alpha/native_exit) when this is 1 instead of
# reading $? directly.
ALPHA_SEED_EXIT_COLLAPSED=0
case "$(uname -s)" in
  MINGW*|MSYS*|CYGWIN*) ALPHA_SEED_EXIT_COLLAPSED=1 ;;
esac

# require_seed_execution_host LABEL : refuse a seed-executing gate on a host
# without an audited executable seed, under the gate's own name. Gates call
# this where a run would otherwise fail per case; on a supported host it
# returns quietly.
require_seed_execution_host() {
  if [ "$ALPHA_SEED_EXECUTABLE" = 1 ]; then
    return 0
  fi
  echo "$1: requires macOS arm64, Linux x86-64, or Windows x64" >&2
  exit 2
}

# bootstrap_sha256 FILE : print the lowercase hex SHA-256 of FILE using the
# host's standard digest tool (sha256sum on Linux and Git Bash, shasum on
# macOS, openssl, or certutil on Windows). Returns 2 when no route exists;
# identity then cannot be established and materialization refuses rather than
# skipping.
bootstrap_sha256() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -- "$1" | cut -d' ' -f1
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -- "$1" | cut -d' ' -f1
  elif command -v openssl >/dev/null 2>&1; then
    digest=$(openssl dgst -sha256 < "$1") || return 2
    printf '%s\n' "${digest##* }"
  elif command -v certutil >/dev/null 2>&1; then
    [ -f "$1" ] || return 2
    if [ ! -s "$1" ]; then
      printf '%s\n' "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    else
      raw=$(certutil -hashfile "$1" SHA256) || return 2
      digest=$(printf '%s\n' "$raw" | sed -n '2p' | tr -d ' \r\n' | tr 'A-F' 'a-f')
      case "$digest" in
        *[!0-9a-f]*) return 2 ;;
      esac
      [ "${#digest}" -eq 64 ] || return 2
      printf '%s\n' "$digest"
    fi
  else
    echo "bootstrap artifact: no SHA-256 tool (sha256sum, shasum, openssl, certutil) to bind identity" >&2
    return 2
  fi
}

# require_bound_identity LABEL FILE SIZE SHA256 RECORD : exact size then
# digest. RECORD names the audit document the caller's constants come from.
require_bound_identity() {
  [ -f "$2" ] || {
    echo "bootstrap artifact: missing $2" >&2
    return 2
  }
  BOUND_SIZE=$(wc -c < "$2" | tr -d ' ')
  [ "$BOUND_SIZE" = "$3" ] || {
    echo "bootstrap artifact: $1 is $BOUND_SIZE bytes; the audited subject is $3 ($5)" >&2
    return 3
  }
  BOUND_SHA256=$(bootstrap_sha256 "$2") || return $?
  [ "$BOUND_SHA256" = "$4" ] || {
    echo "bootstrap artifact: $1 SHA-256 $BOUND_SHA256 differs from the audited subject $4 ($5)" >&2
    return 3
  }
}

# require_packed_closure_identity MANIFEST BASENAME SIZE SHA256 RECORD
# PACKED_LABEL LABEL : repack and check every member on each call.
# Callers check the manifest first. Preserve the repack status through cleanup.
# Repacking needs the built xtask binary; without it the check refuses.
require_packed_closure_identity() {
  BOOTSTRAP_PACKED_CLOSURE_TMP=$(mktemp -d)
  bootstrap_xtask source-closure \
    "$1" "$BOOTSTRAP_PACKED_CLOSURE_TMP/$2" || {
      BOOTSTRAP_PACKED_CLOSURE_RC=$?
      rm -rf -- "$BOOTSTRAP_PACKED_CLOSURE_TMP"
      return "$BOOTSTRAP_PACKED_CLOSURE_RC"
    }
  require_bound_identity "$6" \
    "$BOOTSTRAP_PACKED_CLOSURE_TMP/$2" "$3" "$4" "$5"
  BOOTSTRAP_PACKED_CLOSURE_RC=$?
  rm -rf -- "$BOOTSTRAP_PACKED_CLOSURE_TMP"
  return "$BOOTSTRAP_PACKED_CLOSURE_RC"
}

require_alpha_seed_identity() {
  require_bound_identity "$ALPHA_SEED" "$1" \
    "$ALPHA_SEED_SIZE" "$ALPHA_SEED_SHA256" "bootstrap/alpha/README.md"
}

# Send the length without storing binary bytes in shell variables.
alpha_frame() (
  n=$(wc -c < "$1") || exit 1
  for byte in 0 1 2 3 4 5 6 7; do
    printf "$(printf '\\%03o' "$((n & 255))")" || exit 1
    n=$((n >> 8))
  done
  cat "$1"
)

# Guest stdin follows the last program byte on the same stream.
run_alpha() (
  seed=$OMEGA_PATH_ALPHA/$ALPHA_SEED
  require_alpha_seed_identity "$seed" || exit 1
  { alpha_frame "$1" && cat; } | "$seed"
)
