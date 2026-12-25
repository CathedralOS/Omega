#!/usr/bin/env sh
# Verify each seed identity and reject embedded program sections.

TEST_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
GATE_DIR=$TEST_DIR
GATE_ENVS=alpha/seed_env.sh
. "$TEST_DIR/../../support/gate_env.sh" || exit $?

fail() {
  echo "FAIL $1" >&2
  exit 1
}

WIN_SEED="$OMEGA_PATH_ALPHA/alpha_x64_windows.exe"
MAC_SEED="$OMEGA_PATH_ALPHA/alpha_arm64_macos"
LIN_SEED="$OMEGA_PATH_ALPHA/alpha_x64_linux"
CONTAINER_BIN=$(ensure_bootstrap_tool container "$TEST_DIR/container") || exit $?
INVENTORY="bootstrap/alpha/README.md"

# The Linux seed's bound identity is parsed from the retention inventory;
# seed_env.sh now carries the third container's constants for host selection,
# so the hole offset cross-checks them rather than restating a literal.
LIN_ROW=$(grep -F '`alpha_x64_linux`' "$OMEGA_REPO_ROOT/$INVENTORY") ||
  fail "retention inventory lacks an alpha_x64_linux row"
LIN_SIZE=$(printf '%s\n' "$LIN_ROW" | sed -n 's/.*| *\([0-9,][0-9,]*\) *|.*/\1/p' | tr -d ',')
LIN_SHA=$(printf '%s\n' "$LIN_ROW" | sed -n 's/.*| *`\([0-9a-f]\{64\}\)` *|.*/\1/p')
[ -n "$LIN_SIZE" ] && [ -n "$LIN_SHA" ] ||
  fail "alpha_x64_linux inventory row is not parseable as '| name | bytes | sha256 |'"

echo "--- container identity (all seeds, every host) ---"
require_bound_identity "alpha_x64_windows.exe" "$WIN_SEED" \
  "$ALPHA_SEED_X64_WINDOWS_SIZE" "$ALPHA_SEED_X64_WINDOWS_SHA256" \
  "$INVENTORY" || fail "Windows container fails the bound identity"
require_bound_identity "alpha_arm64_macos" "$MAC_SEED" \
  "$ALPHA_SEED_ARM64_MACOS_SIZE" "$ALPHA_SEED_ARM64_MACOS_SHA256" \
  "$INVENTORY" || fail "macOS container fails the bound identity"
require_bound_identity "alpha_x64_linux" "$LIN_SEED" \
  "$LIN_SIZE" "$LIN_SHA" \
  "$INVENTORY" || fail "Linux container fails the bound identity"
echo "identity ✓ — all committed containers match the retention inventory"

for pair in windows:pe macos:macho linux:elf; do
  case "$pair" in
    windows:*) file=$WIN_SEED ;;
    macos:*) file=$MAC_SEED ;;
    linux:*) file=$LIN_SEED ;;
  esac
  "$CONTAINER_BIN" "$file" --format "${pair#*:}" || fail "$pair structure"
done
echo "All three seeds are native executables without embedded tape sections."
