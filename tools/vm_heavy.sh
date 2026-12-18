#!/bin/sh

# Serializes heavy compiler, test, and batch jobs to one at a time per LAN VM:
#   vm-heavy <label> <command...>
#
# Before taking the atomic `mkdir` lock at `$HOME/omega-agent/heavy.lock`, we
# probe live processes (`tasklist` on Windows, `ps` on POSIX) for any active
# `cargo`, `rustc`, or `xtask` process so unguarded builds still block us. If
# the machine is busy or the lock already exists, we refuse with exit 75
# (`EX_TEMPFAIL`). Otherwise we record `<label>, since <MM-DD HH:MM>` in
# `heavy.lock/owner`, trap `EXIT` to remove the lock (converting `HUP`, `INT`,
# and `TERM` to exit 130 so the `EXIT` trap runs), and execute the command.

# Justification: stacked jobs repeatedly killed long compiler runs on
# 2026-11-09 (an out-of-memory kill and a blown 30-minute runner limit), so
# every heavy build, test run, or compiler batch on a LAN VM goes through this
# guard.

# Scope boundary: a job killed with `SIGKILL` cannot run the `EXIT` trap and
# leaves `$HOME/omega-agent/heavy.lock` behind; after verifying nothing is
# running, remove that directory by hand.
A=$HOME/omega-agent; L=$A/heavy.lock
if command -v tasklist > /dev/null 2>&1; then
  busy=$(tasklist 2> /dev/null | grep -i -E "^(cargo|rustc|xtask)" | head -1 | cut -c1-40)
else
  busy=$(ps -eo comm= | grep -E "^(cargo|rustc|xtask)" | head -1)
fi
if [ -n "$busy" ]; then
  echo "vm-heavy: refused, this machine is busy: $busy" >&2
  exit 75
fi
if ! mkdir "$L" 2> /dev/null; then
  echo "vm-heavy: refused, lock held by: $(cat "$L/owner" 2> /dev/null)" >&2
  exit 75
fi
label=$1; shift
echo "$label, since $(date '+%m-%d %H:%M')" > "$L/owner"
trap 'rm -rf "$L"' EXIT
trap 'exit 130' HUP INT TERM
"$@"
