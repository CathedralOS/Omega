# Shared environment preamble for the owner-local run.sh gates. The
# caller sets GATE_DIR to its own directory and GATE_ENVS to the
# space-separated rung environment files it needs, relative to
# tools/bootstrap (e.g. GATE_ENVS="delta/compiler_env.sh"); sourcing this file
# resolves the repository root, exposes paths.sh, and sources each rung env.
OMEGA_REPO_ROOT=$GATE_DIR
while [ ! -f "$OMEGA_REPO_ROOT/tools/bootstrap/paths.sh" ]; do
    _gate_parent=$(dirname -- "$OMEGA_REPO_ROOT") || return $?
    [ "$_gate_parent" != "$OMEGA_REPO_ROOT" ] || { echo "cannot locate tools/bootstrap/paths.sh" >&2; return 1; }
    OMEGA_REPO_ROOT=$_gate_parent
done
export OMEGA_REPO_ROOT
. "$OMEGA_REPO_ROOT/tools/bootstrap/paths.sh" || return $?
for _gate_env in $GATE_ENVS; do
    . "$OMEGA_REPO_ROOT/tools/bootstrap/$_gate_env" || return $?
done

# Install a `python3` PATH shim that rewrites every path-shaped argument to
# Windows form through cygpath, so a Windows Python on the MINGW/MSYS route
# consumes the caller's MSYS paths. Callers gate on `command -v cygpath`;
# POSIX hosts keep native paths untouched.
install_mingw_python3_shim() {
    _shim_dir=$1
    REAL_PYTHON3=$(command -v python3)
    mkdir -p "$_shim_dir"
    {
        printf '%s\n' '#!/usr/bin/env sh'
        printf '%s\n' 'n=$#'
        printf '%s\n' 'while [ "$n" -gt 0 ]; do'
        printf '%s\n' '    arg=$1; shift; n=$((n - 1))'
        printf '%s\n' '    case $arg in'
        printf '%s\n' '        -* | "") ;;'
        printf '%s\n' '        */* | *\\* | ?:*)'
        printf '%s\n' '            arg=$(cygpath -w "$arg" 2>/dev/null || printf "%s" "$arg") ;;'
        printf '%s\n' '    esac'
        printf '%s\n' '    set -- "$@" "$arg"'
        printf '%s\n' 'done'
        printf 'exec %s "$@"\n' "'$REAL_PYTHON3'"
    } > "$_shim_dir/python3"
    chmod +x "$_shim_dir/python3"
    PATH=$_shim_dir:$PATH
    export PATH
}

# Only test gates build host-side checkers with the installed Omega CLI.
# Seed stamping and compiler materialization must work without that CLI.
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

# A stamped tape may halt or trap before the bounds runner writes its
# input byte. Let the runner handle BrokenPipe and check the actual child
# result. Keep the signal disposition local to this invocation.
run_alpha_bounds() (
    trap '' PIPE
    exec "$@"
)

# All Alpha gates accept the same hexadecimal fixture grammar.
decode_hex_to_file() {
  out_file="$1"
  shift
  hex_compact=$(printf '%s' "$*" | tr -d ' \t\r\n')
  [ -n "$hex_compact" ] || return 1
  case "$hex_compact" in
    *[!0-9a-fA-F]*) return 1 ;;
  esac
  [ $((${#hex_compact} % 2)) -eq 0 ] || return 1
  if command -v xxd >/dev/null 2>&1; then
    printf '%s' "$hex_compact" | xxd -r -p > "$out_file"
  else
    octal=$(printf '%s\n' "$hex_compact" | fold -w 2 | while IFS= read -r byte_hex || [ -n "$byte_hex" ]; do
      printf '\\%03o' "0x$byte_hex"
    done)
    printf "$octal" > "$out_file"
  fi
}
