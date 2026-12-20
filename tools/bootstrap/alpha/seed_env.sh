#!/usr/bin/env sh
# Sourced by the bootstrap build scripts. Selects the per-platform alpha seed
# and the stamping mechanics, so one script set serves every host. The Linux
# x86-64 branch selects the audited static ELF seed (alpha_x64_linux, hole at
# file offset 12288, no signing); the remaining non-mac branch selects the
# hand-audited Windows flow (seed alpha_x64_windows.exe, hole at file offset
# 5120/5124, no signing).
#
# macOS arm64 differs in three ways, all OS-imposed: a Mach-O seed
# (alpha_arm64_macos), the hole at a different file offset, and a mandatory
# re-sign after stamping (dd invalidates the code signature; Apple Silicon
# refuses to exec an invalid one). AlphaBootstrapV5 gives all three containers
# one exact 16 MiB hole including the four-byte length.
ALPHA_SEED_HOLE_SIZE=16777216
ALPHA_MAX_RAW_TAPE_SIZE=16777212

# Bound audited seed identities. These are the same SHA-256 commitments as the
# bootstrap/alpha/README.md retention inventory; the byte sizes are recorded
# beside them. A digest here is an identity check that the container being
# stamped is the audited one; it is not a correctness proof of the VM. A
# rebuilt or re-signed container that differs by one byte is not the audited
# seed, and stamping refuses below rather than carrying it.
ALPHA_SEED_ARM64_MACOS_SIZE=16844016
ALPHA_SEED_ARM64_MACOS_SHA256=a8a198082d00458c2645ca388e07dc814166f4380f2a42104724e6185763624b
ALPHA_SEED_X64_WINDOWS_SIZE=16782336
ALPHA_SEED_X64_WINDOWS_SHA256=4bf1f4ebc5d5daf4f4ad5636d8778650c88bc439940223f143e072f8d657fe60
ALPHA_SEED_X64_LINUX_SIZE=16789856
ALPHA_SEED_X64_LINUX_SHA256=39ccffa0303d07c0c1fee7dc40ded00e0e667b311836cdbced2768f868b775b1

# Each container's stamping hole file offset, recorded beside the bound
# identities so non-host gates can address every container. The hole is the
# raw extent of the container's tape section (`.tape` in the PE32+ and the
# ELF64, `__tape` in the Mach-O); tests/bootstrap/interpreted/alpha/container.sh pins that equality,
# so a rebuilt or re-signed container that moved the section is refused here
# rather than stamped into the wrong bytes.
ALPHA_SEED_ARM64_MACOS_HOLE_OFF=32768
ALPHA_SEED_X64_WINDOWS_HOLE_OFF=5120
ALPHA_SEED_X64_LINUX_HOLE_OFF=12288

case "$(uname -s)-$(uname -m)" in
  Darwin-arm64)
    ALPHA_SEED=alpha_arm64_macos
    ALPHA_SEED_SIZE=$ALPHA_SEED_ARM64_MACOS_SIZE
    ALPHA_SEED_SHA256=$ALPHA_SEED_ARM64_MACOS_SHA256
    HOLE_OFF=$ALPHA_SEED_ARM64_MACOS_HOLE_OFF
    HOLE_SIZE=$ALPHA_SEED_HOLE_SIZE
    SEED_SIGN=1
    ;;
  Linux-x86_64)
    ALPHA_SEED=alpha_x64_linux
    ALPHA_SEED_SIZE=$ALPHA_SEED_X64_LINUX_SIZE
    ALPHA_SEED_SHA256=$ALPHA_SEED_X64_LINUX_SHA256
    HOLE_OFF=$ALPHA_SEED_X64_LINUX_HOLE_OFF
    HOLE_SIZE=$ALPHA_SEED_HOLE_SIZE
    SEED_SIGN=0
    ;;
  *)
    ALPHA_SEED=alpha_x64_windows.exe
    ALPHA_SEED_SIZE=$ALPHA_SEED_X64_WINDOWS_SIZE
    ALPHA_SEED_SHA256=$ALPHA_SEED_X64_WINDOWS_SHA256
    HOLE_OFF=$ALPHA_SEED_X64_WINDOWS_HOLE_OFF
    HOLE_SIZE=$ALPHA_SEED_HOLE_SIZE
    SEED_SIGN=0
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

# require_alpha_seed_identity SEED_BINARY : the container is exactly the
# audited seed selected above. stamp_seed runs it on every stamp, so every
# materialized artifact carries the audited VM rather than an assumed one.
require_alpha_seed_identity() {
  require_bound_identity "$ALPHA_SEED" "$1" \
    "$ALPHA_SEED_SIZE" "$ALPHA_SEED_SHA256" "bootstrap/alpha/README.md"
}

# stamp_seed TAPE SEED_BINARY OUT : copy SEED, memcpy [4-byte LE len][TAPE] into
# its hole, re-sign on macOS. The byte-identical content (modulo the macOS
# signature blob) is the bootstrap's reproducibility guarantee. SEED_BINARY
# must be the audited container; anything else refuses before OUT is written.
stamp_seed() {
  tape="$1"; seed="$2"; out="$3"
  [ -f "$tape" ] || {
    printf 'stamp_seed: missing tape %s\n' "$tape" >&2
    return 1
  }
  [ -f "$seed" ] || {
    printf 'stamp_seed: missing seed %s\n' "$seed" >&2
    return 1
  }
  require_alpha_seed_identity "$seed" || return $?
  L=$(wc -c < "$tape" | tr -d ' ')
  if [ "$L" -gt "$ALPHA_MAX_RAW_TAPE_SIZE" ]; then
    printf 'stamp_seed: tape (%s bytes) exceeds %s-byte AlphaBootstrapV5 raw maximum\n' \
      "$L" "$ALPHA_MAX_RAW_TAPE_SIZE" >&2
    return 1
  fi
  SEED_SIZE=$(wc -c < "$seed" | tr -d ' ')
  REQUIRED_SIZE=$((HOLE_OFF + ALPHA_SEED_HOLE_SIZE))
  if [ "$SEED_SIZE" -lt "$REQUIRED_SIZE" ]; then
    printf 'stamp_seed: seed container is %s bytes; profile requires at least %s\n' \
      "$SEED_SIZE" "$REQUIRED_SIZE" >&2
    return 1
  fi
  cp "$seed" "$out" || return $?
  if command -v dd >/dev/null 2>&1; then
    printf "$(printf '\\%03o\\%03o\\%03o\\%03o' $((L & 255)) $(((L >> 8) & 255)) $(((L >> 16) & 255)) $(((L >> 24) & 255)))" \
      | dd of="$out" bs=1 seek="$HOLE_OFF" conv=notrunc status=none || return $?
    # One output block spans the seed prefix and the four-byte length. Seeking
    # one block starts the tape at exactly that byte offset on every host.
    dd if="$tape" of="$out" bs=$((HOLE_OFF + 4)) seek=1 conv=notrunc status=none || return $?
  else
    # Minimal POSIX shells without dd (e.g. Windows MinGit) assemble the same
    # [seed prefix][u32le length][tape][seed suffix] image in place.
    {
      head -c "$HOLE_OFF" "$seed"
      printf "$(printf '\\%03o\\%03o\\%03o\\%03o' $((L & 255)) $(((L >> 8) & 255)) $(((L >> 16) & 255)) $(((L >> 24) & 255)))"
      cat "$tape"
      tail -c "+$((HOLE_OFF + 4 + L + 1))" "$seed"
    } > "$out" || return $?
  fi
  if [ "$SEED_SIGN" = 1 ]; then
    codesign -f -s - "$out" 2>/dev/null || return 1
  fi
  return 0
}

# tape_in_seed SEED_BINARY : extract the [len][tape] currently stamped in a seed's
# hole to stdout (signature-independent — the deterministic content to compare).
tape_in_seed() {
  [ -f "$1" ] || {
    printf 'tape_in_seed: missing seed %s\n' "$1" >&2
    return 1
  }
  SEED_SIZE=$(wc -c < "$1" | tr -d ' ')
  REQUIRED_SIZE=$((HOLE_OFF + ALPHA_SEED_HOLE_SIZE))
  if [ "$SEED_SIZE" -lt "$REQUIRED_SIZE" ]; then
    printf 'tape_in_seed: seed container is %s bytes; profile requires at least %s\n' \
      "$SEED_SIZE" "$REQUIRED_SIZE" >&2
    return 1
  fi
  if command -v od >/dev/null 2>&1; then
    L=$(od -An -tu4 -j "$HOLE_OFF" -N4 "$1" | tr -dc 0-9)
  elif command -v python3 >/dev/null 2>&1; then
    L=$(python3 -c 'import struct,sys; f=open(sys.argv[1],"rb"); f.seek(int(sys.argv[2])); print(struct.unpack("<I", f.read(4))[0])' "$1" "$HOLE_OFF")
  elif command -v python >/dev/null 2>&1; then
    L=$(python -c 'import struct,sys; f=open(sys.argv[1],"rb"); f.seek(int(sys.argv[2])); print(struct.unpack("<I", f.read(4))[0])' "$1" "$HOLE_OFF")
  else
    printf 'tape_in_seed: no od or python to read embedded length\n' >&2
    return 1
  fi
  if [ -z "$L" ] || [ "$L" -gt "$ALPHA_MAX_RAW_TAPE_SIZE" ]; then
    printf 'tape_in_seed: embedded length %s exceeds profile maximum %s\n' \
      "${L:-invalid}" "$ALPHA_MAX_RAW_TAPE_SIZE" >&2
    return 1
  fi
  if [ $((HOLE_OFF + 4 + L)) -gt "$SEED_SIZE" ]; then
    printf 'tape_in_seed: embedded length exceeds the physical container\n' >&2
    return 1
  fi
  if command -v dd >/dev/null 2>&1; then
    dd if="$1" bs=1 skip="$HOLE_OFF" count=$((L + 4)) status=none
  else
    tail -c "+$((HOLE_OFF + 1))" "$1" | head -c "$((L + 4))"
  fi
}

# resolve_omega_bin : locate the host omega CLI binary once for bootstrap tools.
resolve_omega_bin() {
  if [ -n "${OMEGA_BIN:-}" ] && [ -x "$OMEGA_BIN" ]; then
    printf '%s\n' "$OMEGA_BIN"
    return 0
  fi
  if [ -x "$OMEGA_REPO_ROOT/target/release/omega.exe" ]; then
    printf '%s\n' "$OMEGA_REPO_ROOT/target/release/omega.exe"
    return 0
  fi
  if [ -x "$OMEGA_REPO_ROOT/target/release/omega" ]; then
    printf '%s\n' "$OMEGA_REPO_ROOT/target/release/omega"
    return 0
  fi
  if command -v omega >/dev/null 2>&1; then
    command -v omega
    return 0
  fi
  echo "bootstrap tools: could not locate omega binary (set OMEGA_BIN or build target/release/omega)" >&2
  return 2
}

# ensure_bootstrap_tool TOOL_NAME PKG_DIR : build (and cache under
# build/bootstrap-tools/<TOOL_NAME>) a pure-Omega bootstrap test/gate binary and
# print its executable path on stdout.
ensure_bootstrap_tool() {
  TOOL_NAME=$1
  PKG_DIR=$2
  OUT_DIR="$OMEGA_REPO_ROOT/build/bootstrap-tools/$TOOL_NAME"
  case "$(uname -s)" in
    MINGW*|MSYS*|CYGWIN*) BIN_PATH="$OUT_DIR/omega-program.exe" ;;
    *) BIN_PATH="$OUT_DIR/omega-program" ;;
  esac
  NEEDS_BUILD=0
  if [ ! -x "$BIN_PATH" ] || [ "${OMEGA_BOOTSTRAP_FORCE_REBUILD:-0}" = 1 ]; then
    NEEDS_BUILD=1
  else
    for src in "$PKG_DIR"/*.omg "$PKG_DIR"/lib/*.omg; do
      if [ -f "$src" ] && [ "$src" -nt "$BIN_PATH" ]; then
        NEEDS_BUILD=1
        break
      fi
    done
  fi
  if [ "$NEEDS_BUILD" = 1 ]; then
    OMEGA_EXE=$(resolve_omega_bin) || return $?
    LIB_ROOT="${OMEGA_LIBRARY_ROOT:-$OMEGA_REPO_ROOT/source/library}"
    mkdir -p "$OUT_DIR"
    OMEGA_LIBRARY_ROOT="$LIB_ROOT" "$OMEGA_EXE" build --build-dir "$OUT_DIR" "$PKG_DIR/build.omg" >&2 || return $?
  fi
  [ -x "$BIN_PATH" ] || {
    echo "bootstrap tools: expected executable missing at $BIN_PATH" >&2
    return 1
  }
  printf '%s\n' "$BIN_PATH"
}
