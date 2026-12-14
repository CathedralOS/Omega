//! `cargo xtask vm`: run heavy jobs on LAN VMs under `vm-heavy`, watch them,
//! fetch their artifacts, and orchestrate optional measurement workflows.
//!
//! Heavy builds, test suites, complexity comparisons, status-page sweeps,
//! benchmarks, and compiler/Wasm qualification go to the LAN VMs
//! (`omega-linux`, `omega-win`, `omega-mac`, `omega-mac-intel`, and optional
//! guest VMs such as `omega-linux-arm64` and `omega-win-arm`) under
//! `~/omega-agent/bin/vm-heavy`, which allows one heavy job per machine.
//!
//! Core job commands:
//! - `start <host> <label> <script>` (or `-- <command> [<arg>...]`) copies the
//!   script to `~/omega-agent/jobs/<label>/job.sh` on the VM and starts it
//!   detached under `vm-heavy <label>` at the lowest operating-system priority,
//!   with output in `~/omega-agent/jobs/<label>/log`. It waits until `vm-heavy`
//!   takes the lock or refuses (exit 75).
//! - `status <host> [<label>]` reports one job (state, elapsed time, `test ...
//!   ok` and `test ... FAILED` counts, `DIVERGENCE` and `error` lines grouped
//!   by text, and the last lines of output), or, without a label, the lock
//!   holder and every job on the VM.
//! - `follow <host> <label>` streams the log until the job ends, then prints
//!   the status and exits with the job's exit code. Stopping `follow` leaves
//!   the job running.
//! - `fetch <host> <label> <remote-path> <local-path>` streams a single file or
//!   directory tree out of `~/omega-agent/jobs/<label>/` over `ssh <host> sh -s`
//!   using a binary-safe framed stream so Linux, macOS, and Windows MSYS VMs
//!   transfer artifacts uniformly without `scp` shell-quoting hazards.
//!
//! Local orchestration commands (see [`orchestrate`]):
//! - `complexity`: advisory Psi work comparison on the local Linux VM.
//! - `status-refresh`: parallel `sample-gate` across LAN VMs + local `status-pack`.
//! - `bench-refresh`: `bench all` on a dedicated target VM + local JSON update & validation.
//! - `qualify`: remote `mbx xtask qualify` (+ `wasm_compare_tests` for Wasm targets).
//!
//! Every remote step is a POSIX shell script sent on the stdin of
//! `ssh <host> sh -s`, so nothing is quoted through the remote login shell
//! (`cmd.exe` on `omega-win`). On Windows the job is started through
//! `Win32_Process.Create`, because Windows OpenSSH ends the processes of a
//! session when it closes.

mod orchestrate;
#[cfg(test)]
mod tests;

use std::fs;
use std::io::Write;
use std::path::{Component, Path};
use std::process::{Command, Stdio};

const USAGE: &str = "\
usage: cargo xtask vm start <host> <label> <script>
       cargo xtask vm start <host> <label> -- <command> [<arg>...]
       cargo xtask vm status <host> [<label>] [--lines <n>]
       cargo xtask vm follow <host> <label> [--lines <n> | --all]
       cargo xtask vm fetch <host> <label> <remote-path> <local-path>
       cargo xtask vm complexity [options]
       cargo xtask vm status-refresh [options]
       cargo xtask vm bench-refresh --host <host> --data-file <path> [options]
       cargo xtask vm qualify [options]

<host> is an ssh destination such as omega-linux, omega-win, omega-mac, or omega-mac-intel.
<label> names the job and its folder, ~/omega-agent/jobs/<label>/ on the VM,
which holds job.sh, its output in log, and any produced files under artifacts/.
`start` runs the job under ~/omega-agent/bin/vm-heavy, which refuses (exit 75)
while another heavy job runs there. `status` without a label lists the lock
holder and every job. `follow` streams the log until the job ends and exits
with its exit code; stopping it leaves the job running. `fetch` downloads a
file or directory relative to ~/omega-agent/jobs/<label>/ to <local-path>.

Pass `--help` to `complexity`, `status-refresh`, `bench-refresh`, or `qualify`
for local LAN-VM orchestration options.";

/// How many lines of output `status` and `follow` show by default.
const DEFAULT_LINES: usize = 10;
/// How long `start` waits for `vm-heavy` to take the lock or refuse.
const START_WAIT_SECONDS: u32 = 60;

/// Shell functions every remote script starts with. `report` prints one job's
/// record: `key value` lines that `parse_reports` reads, and with `full`, a
/// `log` line followed by the whole log.
const REMOTE_PRELUDE: &str = r#"set -u
jobs="$HOME/omega-agent/jobs"
report() {
  d=$1
  printf 'label %s\n' "$(basename "$d")"
  printf 'path %s\n' "$d"
  printf 'now %s\n' "$(date +%s)"
  for f in started running exit; do
    if [ -s "$d/$f" ]; then
      value=$(cat "$d/$f" 2> /dev/null)
      if [ -n "$value" ]; then printf '%s %s\n' "$f" "$value"; fi
    fi
  done
  r=$(cat "$d/runner" 2> /dev/null) && [ -n "$r" ] && kill -0 "$r" 2> /dev/null && printf 'alive\n'
  if [ "$2" = full ]; then printf 'log\n'; cat "$d/log" 2> /dev/null; fi
  return 0
}
"#;

/// The job's runner on the VM, written beside `job.sh`. It runs the job under
/// `vm-heavy` and records when it started, when the lock was taken and how it
/// ended; its own pid tells `status` whether the job is still alive.
const RUNNER: &str = r#"#!/bin/sh
# Written by `cargo xtask vm start`: runs job.sh beside it under vm-heavy.
dir=$(cd "$(dirname "$0")" && pwd)
label=$(basename "$dir")
. "$dir/env"
ulimit -n 10240 2> /dev/null || ulimit -n 4096 2> /dev/null || true
echo $$ > "$dir/runner"
date +%s > "$dir/started"
cd "$HOME"
"$HOME/omega-agent/bin/vm-heavy" "$label" sh -c 'date +%s > "$1/running"; exec "$1/job.sh"' vm-job "$dir" > "$dir/log" 2>&1 < /dev/null
echo "$? $(date +%s)" > "$dir/exit"
"#;

pub(super) fn sh_quote(text: &str) -> String {
    format!("'{}'", text.replace('\'', r"'\''"))
}

/// A label becomes a folder name on both operating systems and appears in
/// shell scripts, so it is kept to letters, digits, `.`, `_` and `-`.
pub(super) fn validate_label(label: &str) -> Result<(), String> {
    let plain = label
        .chars()
        .all(|character| character.is_ascii_alphanumeric() || matches!(character, '.' | '_' | '-'));
    if label.is_empty() || !plain || label.starts_with(['.', '-']) {
        return Err(format!(
            "label `{label}` must be letters, digits, `.`, `_` or `-`, not starting with `.` or `-`"
        ));
    }
    Ok(())
}

/// A relative path transferred from a job folder or named under the repository
/// must never escape its root or carry control/Windows separator characters.
pub(super) fn validate_relative_path(path_text: &str) -> Result<(), String> {
    if path_text.is_empty()
        || path_text.starts_with('/')
        || path_text.contains('\\')
        || path_text
            .bytes()
            .any(|byte| byte == 0 || byte == b'\r' || byte == b'\n')
    {
        return Err(format!(
            "relative path `{path_text}` must be a non-empty POSIX relative path"
        ));
    }
    if path_text
        .split('/')
        .any(|segment| matches!(segment, "" | "." | ".."))
    {
        return Err(format!(
            "relative path `{path_text}` cannot contain empty, `.`, or `..` segments"
        ));
    }
    let path = Path::new(path_text);
    for component in path.components() {
        if !matches!(component, Component::Normal(_)) {
            return Err(format!(
                "relative path `{path_text}` cannot contain `.`, `..`, or root prefixes"
            ));
        }
    }
    Ok(())
}

/// The job script as it will run on the VM: LF line endings, a final line
/// break, and `#!/bin/sh` when it names no interpreter.
fn normalize_job(text: &str) -> String {
    let mut job = text.replace("\r\n", "\n");
    if !job.starts_with("#!") {
        job.insert_str(0, "#!/bin/sh\n");
    }
    if !job.ends_with('\n') {
        job.push('\n');
    }
    job
}

/// A job script that runs one command.
fn command_job(command: &[String]) -> String {
    let words: Vec<String> = command.iter().map(|word| sh_quote(word)).collect();
    format!(
        "#!/bin/sh\n# Written by `cargo xtask vm start`.\nexec {}\n",
        words.join(" ")
    )
}

/// A here-document delimiter that no line of `body` equals.
fn delimiter(body: &str) -> String {
    (0usize..)
        .map(|number| format!("OMEGA_VM_JOB_{number}"))
        .find(|candidate| !body.lines().any(|line| line == candidate))
        .expect("a body has finitely many lines")
}

fn heredoc(path: &str, body: &str) -> String {
    let end = delimiter(body);
    format!("cat > {path} <<'{end}'\n{body}{end}\n")
}

/// The remote script for `start`: refuse a label whose job is still alive,
/// write the job, its environment and its runner, launch the runner detached,
/// wait for `vm-heavy` to take the lock or refuse, and report.
fn start_script(label: &str, job: &str, mbx_version: Option<&str>) -> String {
    let mut script = String::from(REMOTE_PRELUDE);
    script.push_str(&format!("label={}\n", sh_quote(label)));
    script.push_str(
        r#"dir="$jobs/$label"
heavy="$HOME/omega-agent/bin/vm-heavy"
if [ ! -x "$heavy" ]; then
  echo "vm: $heavy is not installed; install it from tools/vm_heavy.sh" >&2
  exit 3
fi
r=$(cat "$dir/runner" 2> /dev/null)
if [ -n "$r" ] && [ ! -f "$dir/exit" ] && kill -0 "$r" 2> /dev/null; then
  echo "vm: job $label is still running here; follow it or choose another label" >&2
  exit 4
fi
rm -rf "$dir" && mkdir -p "$dir" || exit 1
"#,
    );
    script.push_str(&heredoc(r#""$dir/job.sh""#, job));
    script.push_str(&heredoc(r#""$dir/run.sh""#, RUNNER));
    // The job finds the pinned mbx the way the VM's hand-written jobs did.
    let mbx = match mbx_version {
        Some(version) => format!("\"$HOME/.cache/omega-mbx-bin/\"{}", sh_quote(version)),
        None => "\"\"".to_owned(),
    };
    script.push_str(&format!("mbx={mbx}\n"));
    script.push_str(&format!(
        r#"# MinGit on Windows has no chmod; MSYS runs a script by its #! line.
if command -v chmod > /dev/null 2>&1; then chmod +x "$dir/job.sh" "$dir/run.sh"; fi
q() {{ printf "'%s'" "$(printf '%s' "$1" | sed "s/'/'\\\\''/g")"; }}
path="$HOME/.cargo/bin:$PATH"
for extra in /opt/homebrew/bin /usr/local/bin "$HOME/.local/bin"; do
  if [ -d "$extra" ]; then path="$path:$extra"; fi
done
if [ -n "$mbx" ] && [ -d "$mbx" ]; then path="$mbx:$path"; fi
printf 'export HOME=%s\nexport PATH=%s\n' "$(q "$HOME")" "$(q "$path")" > "$dir/env"
case "$(uname -s)" in
  MINGW*|MSYS*|CYGWIN*)
    exe=$(cd /usr/bin && pwd -W | tr / '\\')\\sh.exe
    run=$(cd "$dir" && pwd -W)/run.sh
    case "$exe$run" in
      *" "*|*"'"*) echo "vm: cannot start $run with $exe: a path holds a space or quote" >&2; exit 1 ;;
    esac
    MSYS2_ARG_CONV_EXCL='*' powershell -NoProfile -NonInteractive -Command "\$s = New-CimInstance -ClassName Win32_ProcessStartup -ClientOnly -Property @{{ PriorityClass = [uint32]64 }}; \$r = Invoke-CimMethod -ClassName Win32_Process -MethodName Create -Arguments @{{ CommandLine = '$exe $run'; ProcessStartupInformation = \$s }}; exit \$r.ReturnValue" < /dev/null > /dev/null || {{ echo "vm: Win32_Process.Create could not start $run" >&2; exit 1; }}
    ;;
  *)
    if command -v setsid > /dev/null 2>&1; then detach=setsid; else detach=nohup; fi
    ( $detach nice -n 19 sh "$dir/run.sh" > /dev/null 2>&1 < /dev/null & )
    ;;
esac
i=0
while [ ! -f "$dir/running" ] && [ ! -f "$dir/exit" ] && [ $i -lt {START_WAIT_SECONDS} ]; do
  sleep 1
  i=$((i + 1))
done
report "$dir" full
"#
    ));
    script
}

/// The remote script for `status`: one job with its log, or every job's
/// record and the lock holder.
fn status_script(label: Option<&str>) -> String {
    let mut script = String::from(REMOTE_PRELUDE);
    match label {
        Some(label) => script.push_str(&format!(
            r#"dir="$jobs"/{quoted}
if [ ! -d "$dir" ]; then echo "vm: no job {label} here (no $dir)" >&2; exit 3; fi
report "$dir" full
"#,
            quoted = sh_quote(label),
        )),
        None => script.push_str(
            r#"lock="$HOME/omega-agent/heavy.lock"
if [ -d "$lock" ]; then printf 'lock %s\n' "$(cat "$lock/owner" 2> /dev/null | tr -d '\r')"; else printf 'lock\n'; fi
for d in "$jobs"/*/; do
  if [ -d "$d" ]; then report "${d%/}" brief; fi
done
"#,
        ),
    }
    script
}

/// The remote script for `follow`: stream the log until the runner ends.
/// `tail -f` stops when its reader goes away, so the loop ends with it.
fn follow_script(label: &str, lines: Option<usize>) -> String {
    let from = lines.map_or_else(|| "+1".to_owned(), |count| count.to_string());
    format!(
        r#"{REMOTE_PRELUDE}dir="$jobs"/{quoted}
if [ ! -f "$dir/log" ]; then echo "vm: no job {label} here (no $dir/log)" >&2; exit 3; fi
r=$(cat "$dir/runner" 2> /dev/null)
tail -n {from} -f "$dir/log" &
t=$!
while [ ! -f "$dir/exit" ] && kill -0 "$r" 2> /dev/null && kill -0 "$t" 2> /dev/null; do
  sleep 2
done
sleep 2
kill "$t" 2> /dev/null
wait "$t" 2> /dev/null
exit 0
"#,
        quoted = sh_quote(label),
    )
}

/// The remote script for `wait_for_job(..., stream_log = false)`: wait quietly
/// until the runner records an exit status or dies without streaming its log.
fn wait_quiet_script(label: &str) -> String {
    format!(
        r#"{REMOTE_PRELUDE}dir="$jobs"/{quoted}
if [ ! -d "$dir" ]; then echo "vm: no job {label} here (no $dir)" >&2; exit 3; fi
r=$(cat "$dir/runner" 2> /dev/null)
while [ ! -f "$dir/exit" ] && [ -n "$r" ] && kill -0 "$r" 2> /dev/null; do
  sleep 2
done
report "$dir" brief
"#,
        quoted = sh_quote(label),
    )
}

/// The remote script for `fetch`: emits a portable, binary-safe framed byte
/// stream for either a single file or every regular file under a directory
/// inside `~/omega-agent/jobs/<label>/<remote_rel>`.
fn fetch_script(label: &str, remote_rel: &str) -> String {
    format!(
        r#"set -eu
target="$HOME/omega-agent/jobs"/{label_quoted}/{path_quoted}
if [ -f "$target" ]; then
  size=$(wc -c < "$target" | tr -d ' \t\r\n')
  printf 'TYPE file\nSIZE %s\n' "$size"
  cat "$target"
elif [ -d "$target" ]; then
  printf 'TYPE dir\n'
  cd "$target"
  find . -type f | LC_ALL=C sort | while IFS= read -r rel; do
    rel=${{rel#./}}
    size=$(wc -c < "$rel" | tr -d ' \t\r\n')
    printf 'FILE %s\nSIZE %s\n' "$rel" "$size"
    cat "$rel"
  done
else
  echo "vm: no file or directory at $target" >&2
  exit 3
fi
"#,
        label_quoted = sh_quote(label),
        path_quoted = sh_quote(remote_rel),
    )
}

/// Summary of files written by [`fetch_path`].
#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct FetchSummary {
    pub(super) file_count: usize,
    pub(super) byte_count: usize,
}

fn read_header_line<'bytes>(cursor: &mut &'bytes [u8]) -> Result<&'bytes str, String> {
    let Some(newline_index) = cursor.iter().position(|byte| *byte == b'\n') else {
        return Err("truncated fetch header from VM".to_owned());
    };
    let raw_line = &cursor[..newline_index];
    *cursor = &cursor[newline_index + 1..];
    let text = std::str::from_utf8(raw_line)
        .map_err(|error| format!("non-UTF-8 fetch header from VM: {error}"))?;
    Ok(text.trim_end_matches('\r'))
}

fn read_sized_payload<'bytes>(cursor: &mut &'bytes [u8]) -> Result<&'bytes [u8], String> {
    let size_line = read_header_line(cursor)?;
    let size_text = size_line
        .strip_prefix("SIZE ")
        .ok_or_else(|| format!("expected `SIZE <bytes>` header, got `{size_line}`"))?;
    let byte_count: usize = size_text
        .trim()
        .parse()
        .map_err(|_| format!("invalid byte count `{size_text}` in fetch stream"))?;
    if cursor.len() < byte_count {
        return Err(format!(
            "truncated fetch payload: expected {byte_count} bytes, got {}",
            cursor.len()
        ));
    }
    let payload = &cursor[..byte_count];
    *cursor = &cursor[byte_count..];
    Ok(payload)
}

/// Unpack the framed byte stream produced by [`fetch_script`] onto disk at
/// `local_path`. Every relative path in a directory stream is validated against
/// path traversal before writing.
pub(super) fn unpack_fetch_stream(bytes: &[u8], local_path: &Path) -> Result<FetchSummary, String> {
    let mut cursor = bytes;
    let header = read_header_line(&mut cursor)?;
    match header {
        "TYPE file" => {
            let payload = read_sized_payload(&mut cursor)?;
            if !cursor.is_empty() {
                return Err(format!(
                    "unexpected {} trailing byte(s) in file fetch stream",
                    cursor.len()
                ));
            }
            if let Some(parent) = local_path
                .parent()
                .filter(|directory| !directory.as_os_str().is_empty())
            {
                fs::create_dir_all(parent)
                    .map_err(|error| format!("create {}: {error}", parent.display()))?;
            }
            fs::write(local_path, payload)
                .map_err(|error| format!("write {}: {error}", local_path.display()))?;
            Ok(FetchSummary {
                file_count: 1,
                byte_count: payload.len(),
            })
        }
        "TYPE dir" => {
            fs::create_dir_all(local_path)
                .map_err(|error| format!("create {}: {error}", local_path.display()))?;
            let mut summary = FetchSummary::default();
            while !cursor.is_empty() {
                let file_line = read_header_line(&mut cursor)?;
                let relative_path = file_line
                    .strip_prefix("FILE ")
                    .ok_or_else(|| format!("expected `FILE <path>` header, got `{file_line}`"))?;
                validate_relative_path(relative_path)?;
                let payload = read_sized_payload(&mut cursor)?;
                let destination = local_path.join(relative_path);
                if let Some(parent) = destination
                    .parent()
                    .filter(|directory| !directory.as_os_str().is_empty())
                {
                    fs::create_dir_all(parent)
                        .map_err(|error| format!("create {}: {error}", parent.display()))?;
                }
                fs::write(&destination, payload)
                    .map_err(|error| format!("write {}: {error}", destination.display()))?;
                summary.file_count += 1;
                summary.byte_count += payload.len();
            }
            Ok(summary)
        }
        other => Err(format!("unexpected fetch stream header `{other}`")),
    }
}

/// One job as its folder on the VM describes it. Times are the VM's clock.
#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Report {
    label: String,
    path: String,
    now: u64,
    started: Option<u64>,
    /// When `vm-heavy` took the lock and started the job.
    running: Option<u64>,
    /// The runner's exit code and when it ended.
    exit: Option<(i32, u64)>,
    alive: bool,
    log: Option<String>,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum State {
    /// The runner is alive but `vm-heavy` has not decided yet.
    Starting,
    Running,
    /// `vm-heavy` refused: another heavy job holds the machine.
    Refused,
    Finished(i32),
    /// No exit record and no live runner: the VM restarted or the runner was
    /// killed outright.
    Lost,
}

impl Report {
    pub(super) fn state(&self) -> State {
        match self.exit {
            Some((75, _)) if self.running.is_none() => State::Refused,
            Some((code, _)) => State::Finished(code),
            None if !self.alive => State::Lost,
            None if self.running.is_some() => State::Running,
            None => State::Starting,
        }
    }

    /// Seconds the job has run, or ran: from the lock (or the runner's start)
    /// to its end or to now.
    fn elapsed(&self) -> Option<u64> {
        let from = self.running.or(self.started)?;
        let to = self.exit.map_or(self.now, |(_, ended)| ended);
        Some(to.saturating_sub(from))
    }
}

fn parse_number(key: &str, value: &str) -> Result<u64, String> {
    value
        .trim()
        .parse()
        .map_err(|_| format!("bad `{key}` value `{value}` from the VM"))
}

/// Reads the records `report` prints, after an optional `lock` line. A record
/// starts at its `label` line; a `log` line makes the rest of the text that
/// record's log.
fn parse_reports(text: &str) -> Result<(Option<String>, Vec<Report>), String> {
    let mut lock = None;
    let mut reports: Vec<Report> = Vec::new();
    let mut rest = text;
    while !rest.is_empty() {
        let (line, after) = rest.split_once('\n').unwrap_or((rest, ""));
        rest = after;
        let line = line.trim_end_matches('\r');
        let (key, value) = line.split_once(' ').unwrap_or((line, ""));
        if key == "lock" {
            lock = Some(value.trim().to_owned()).filter(|owner| !owner.is_empty());
            continue;
        }
        if key == "label" {
            reports.push(Report {
                label: value.to_owned(),
                ..Report::default()
            });
            continue;
        }
        let Some(report) = reports.last_mut() else {
            return Err(format!("unexpected line `{line}` from the VM"));
        };
        match key {
            "path" => value.clone_into(&mut report.path),
            "now" => report.now = parse_number(key, value)?,
            "started" => {
                if !value.trim().is_empty() {
                    report.started = Some(parse_number(key, value)?);
                }
            }
            "running" => {
                if !value.trim().is_empty() {
                    report.running = Some(parse_number(key, value)?);
                }
            }
            "exit" => {
                let trimmed = value.trim();
                if !trimmed.is_empty() {
                    let (code_text, ended) = match trimmed.split_once(' ') {
                        Some((code_text, ended_text)) => {
                            (code_text, parse_number(key, ended_text)?)
                        }
                        // Older hand-written VM jobs recorded only the exit code without a timestamp.
                        None => (trimmed, report.now),
                    };
                    let code = code_text
                        .parse()
                        .map_err(|_| format!("bad exit code `{code_text}` from the VM"))?;
                    report.exit = Some((code, ended));
                }
            }
            "alive" => report.alive = true,
            "log" => {
                report.log = Some(rest.to_owned());
                rest = "";
            }
            _ => return Err(format!("unexpected line `{line}` from the VM")),
        }
    }
    Ok((lock, reports))
}

/// Lines with the same text, counted, in the order each first appeared.
#[derive(Debug, Default, PartialEq, Eq)]
struct Grouped {
    lines: Vec<(String, usize)>,
}

impl Grouped {
    fn add(&mut self, line: &str) {
        match self.lines.iter_mut().find(|(text, _)| text == line) {
            Some((_, count)) => *count += 1,
            None => self.lines.push((line.to_owned(), 1)),
        }
    }

    fn total(&self) -> usize {
        self.lines.iter().map(|(_, count)| count).sum()
    }
}

/// What a job's log says so far.
#[derive(Debug, Default, PartialEq, Eq)]
struct LogSummary {
    passed: usize,
    ignored: usize,
    /// The names of the tests that printed `... FAILED`, in log order.
    failed: Vec<String>,
    divergences: Grouped,
    errors: Grouped,
}

/// The text a terminal would show for one logged line: a carriage return
/// inside a line rewrote it, so only the part after the last one counts.
fn shown(line: &str) -> &str {
    let line = line.trim_end_matches('\r');
    line.rsplit('\r').next().unwrap_or(line)
}

fn summarize(log: &str) -> LogSummary {
    let mut summary = LogSummary::default();
    for line in log.lines().map(shown) {
        if let Some(test) = line.strip_prefix("test ") {
            if test.ends_with(" ... ok") {
                summary.passed += 1;
            } else if let Some(name) = test.strip_suffix(" ... FAILED") {
                summary.failed.push(name.to_owned());
            } else if test.contains(" ... ignored") {
                summary.ignored += 1;
            }
        }
        if line.contains("DIVERGENCE") {
            summary.divergences.add(line.trim());
        }
        if line.starts_with("error:") || line.starts_with("error[") {
            summary.errors.add(line);
        }
    }
    summary
}

fn duration(seconds: u64) -> String {
    let (hours, minutes, seconds) = (seconds / 3600, seconds / 60 % 60, seconds % 60);
    if hours > 0 {
        format!("{hours}h {minutes:02}m {seconds:02}s")
    } else if minutes > 0 {
        format!("{minutes}m {seconds:02}s")
    } else {
        format!("{seconds}s")
    }
}

/// One line saying what the job is doing and for how long.
fn headline(host: &str, report: &Report) -> String {
    let elapsed = report.elapsed().map(duration);
    let state = match report.state() {
        State::Starting => "starting: vm-heavy has not taken the lock yet".to_owned(),
        State::Running => match elapsed {
            Some(elapsed) => format!("running for {elapsed}"),
            None => "running".to_owned(),
        },
        State::Refused => "refused by vm-heavy: another heavy job holds this machine".to_owned(),
        State::Finished(code) => {
            let ago = report
                .exit
                .map(|(_, ended)| duration(report.now.saturating_sub(ended)))
                .unwrap_or_default();
            let outcome = if code == 0 { "finished" } else { "failed" };
            match elapsed {
                Some(elapsed) => format!("{outcome}, exit {code}, after {elapsed}, {ago} ago"),
                None => format!("{outcome}, exit {code}, {ago} ago"),
            }
        }
        State::Lost => match elapsed {
            Some(elapsed) => format!(
                "lost after {elapsed}: its runner is gone without an exit record (VM restart or kill?)"
            ),
            None => {
                "lost: its runner is gone without an exit record (VM restart or kill?)".to_owned()
            }
        },
    };
    format!("{host} {}: {state}", report.label)
}

fn render_group(output: &mut String, title: &str, group: &Grouped) {
    if group.lines.is_empty() {
        return;
    }
    output.push_str(&format!("  {title}: {}\n", group.total()));
    for (line, count) in &group.lines {
        if *count == 1 {
            output.push_str(&format!("    {line}\n"));
        } else {
            output.push_str(&format!("    {count}x {line}\n"));
        }
    }
}

/// The full `status` of one job.
fn render(host: &str, report: &Report, lines: usize) -> String {
    let mut output = headline(host, report);
    output.push('\n');
    let log = report.log.as_deref().unwrap_or("");
    let summary = summarize(log);
    output.push_str(&format!(
        "  tests: {} ok, {} FAILED, {} ignored\n",
        summary.passed,
        summary.failed.len(),
        summary.ignored
    ));
    if !summary.failed.is_empty() {
        output.push_str("  FAILED:\n");
        for name in &summary.failed {
            output.push_str(&format!("    {name}\n"));
        }
    }
    render_group(&mut output, "DIVERGENCE lines", &summary.divergences);
    render_group(&mut output, "error lines", &summary.errors);
    let all: Vec<&str> = log.lines().map(shown).collect();
    let tail = &all[all.len().saturating_sub(lines)..];
    if tail.is_empty() {
        output.push_str(&format!(
            "  log: {}/log ({} lines)\n",
            report.path,
            all.len()
        ));
    } else {
        output.push_str(&format!(
            "  last {} of {} lines of {}/log:\n",
            tail.len(),
            all.len(),
            report.path
        ));
    }
    for line in tail {
        output.push_str(&format!("    {line}\n"));
    }
    output
}

/// `status` without a label: the lock holder, then one line per job.
fn render_list(host: &str, lock: Option<&str>, reports: &[Report]) -> String {
    let mut output = match lock {
        Some(owner) => format!("{host}: heavy lock held by {owner}\n"),
        None => format!("{host}: heavy lock free\n"),
    };
    if reports.is_empty() {
        output.push_str("  no jobs in ~/omega-agent/jobs\n");
    }
    for report in reports {
        output.push_str(&format!("  {}\n", headline(host, report)));
    }
    output
}

/// Runs a script on the host through `ssh <host> sh -s`, returning raw stdout
/// bytes when `capture` is true. Stderr always passes through so remote
/// refusals read as the script wrote them.
fn remote_bytes(host: &str, script: &str, capture: bool) -> Result<Vec<u8>, u8> {
    let mut child = Command::new("ssh")
        .args([
            "-o",
            "BatchMode=yes",
            "-o",
            "ConnectTimeout=15",
            "-o",
            "LogLevel=ERROR",
            host,
            "sh",
            "-s",
        ])
        .stdin(Stdio::piped())
        .stdout(if capture {
            Stdio::piped()
        } else {
            Stdio::inherit()
        })
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|error| fail(format!("cannot start ssh {host}: {error}")))?;
    let mut stdin = child.stdin.take().expect("stdin was piped");
    let (write_result, output_result) = std::thread::scope(|scope| {
        let writer = scope.spawn(move || {
            let result = stdin.write_all(script.as_bytes());
            drop(stdin);
            result
        });
        let output = child.wait_with_output();
        let write = writer
            .join()
            .unwrap_or_else(|_| Err(std::io::Error::other("ssh stdin writer thread panicked")));
        (write, output)
    });
    let output = output_result.map_err(|error| fail(format!("{host}: ssh failed: {error}")))?;
    if let Err(error) = write_result
        && output.status.success()
    {
        return Err(fail(format!("{host}: cannot send the script: {error}")));
    }
    match output.status.code() {
        Some(0) => Ok(output.stdout),
        Some(255) => Err(fail(format!("ssh {host} failed (exit 255)"))),
        code => Err(exit_code(code.unwrap_or(1))),
    }
}

/// Runs a script on the host through `ssh <host> sh -s` and decodes stdout as
/// UTF-8 text.
fn remote(host: &str, script: &str, capture: bool) -> Result<String, u8> {
    let bytes = remote_bytes(host, script, capture)?;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

/// A process exit code for this command: the job's own, or 1 when it does
/// not fit.
pub(super) fn exit_code(code: i32) -> u8 {
    u8::try_from(code)
        .ok()
        .filter(|&value| value != 0)
        .unwrap_or(1)
}

fn one_report(host: &str, text: &str) -> Result<Report, String> {
    let (_, mut reports) = parse_reports(text)?;
    match reports.len() {
        1 => Ok(reports.remove(0)),
        count => Err(format!("{host}: expected one job record, got {count}")),
    }
}

fn mbx_version() -> Option<String> {
    let root = crate::repo_root().ok()?;
    let text = fs::read_to_string(root.join("tools").join("mbx-version")).ok()?;
    Some(text.trim().to_owned()).filter(|version| !version.is_empty())
}

pub(super) fn start_job_script(host: &str, label: &str, raw_job: &str) -> Result<Report, u8> {
    validate_label(label).map_err(fail)?;
    let job = normalize_job(raw_job);
    let script = start_script(label, &job, mbx_version().as_deref());
    let text = remote(host, &script, true)?;
    let report = one_report(host, &text).map_err(fail)?;
    print!("{}", render(host, &report, DEFAULT_LINES));
    Ok(report)
}

pub(super) fn wait_for_job(host: &str, label: &str, stream_log: bool) -> Result<Report, u8> {
    validate_label(label).map_err(fail)?;
    if stream_log {
        eprintln!("vm: following {label} on {host}; stopping this leaves the job running");
        remote(host, &follow_script(label, Some(DEFAULT_LINES)), false)?;
    } else {
        eprintln!("vm: waiting for {label} on {host}...");
        let _ = remote(host, &wait_quiet_script(label), true)?;
    }
    let text = remote(host, &status_script(Some(label)), true)?;
    let report = one_report(host, &text).map_err(fail)?;
    println!();
    print!("{}", render(host, &report, 0));
    Ok(report)
}

pub(super) fn fetch_path(
    host: &str,
    label: &str,
    remote_rel: &str,
    local_path: &Path,
) -> Result<FetchSummary, u8> {
    validate_label(label).map_err(fail)?;
    validate_relative_path(remote_rel).map_err(fail)?;
    let bytes = remote_bytes(host, &fetch_script(label, remote_rel), true)?;
    unpack_fetch_stream(&bytes, local_path).map_err(fail)
}

fn start(args: &[String]) -> Result<(), u8> {
    let (host, label, job) = match args {
        [host, label, dash, command @ ..] if dash == "--" && !command.is_empty() => {
            (host, label, command_job(command))
        }
        [host, label, script] if !script.starts_with('-') => {
            let text = fs::read_to_string(Path::new(script))
                .map_err(|error| fail(format!("cannot read {script}: {error}")))?;
            (host, label, normalize_job(&text))
        }
        _ => return Err(usage_error()),
    };
    let report = start_job_script(host, label, &job)?;
    match report.state() {
        State::Refused => Err(75),
        State::Finished(0) => Ok(()),
        State::Finished(code) => Err(exit_code(code)),
        State::Lost => Err(1),
        State::Starting | State::Running => {
            println!("  watch it: mbx xtask vm status {host} {label}");
            println!("        or: mbx xtask vm follow {host} {label}");
            Ok(())
        }
    }
}

/// Reads `--lines <n>` (and, for `follow`, `--all`) beside the positional
/// arguments. `None` lines means the whole log.
fn parse_view(args: &[String], allow_all: bool) -> Result<(Vec<&String>, Option<usize>), u8> {
    let mut positional = Vec::new();
    let mut lines = Some(DEFAULT_LINES);
    let mut iterator = args.iter();
    while let Some(arg) = iterator.next() {
        match arg.as_str() {
            "--lines" => {
                lines = Some(
                    iterator
                        .next()
                        .and_then(|count| count.parse().ok())
                        .ok_or_else(usage_error)?,
                );
            }
            "--all" if allow_all => lines = None,
            flag if flag.starts_with('-') => return Err(usage_error()),
            _ => positional.push(arg),
        }
    }
    Ok((positional, lines))
}

fn status(args: &[String]) -> Result<(), u8> {
    let (positional, lines) = parse_view(args, false)?;
    let lines = lines.unwrap_or(DEFAULT_LINES);
    let (host, label) = match positional.as_slice() {
        [host] => (*host, None),
        [host, label] => (*host, Some(label.as_str())),
        _ => return Err(usage_error()),
    };
    if let Some(label) = label {
        validate_label(label).map_err(fail)?;
    }
    let text = remote(host, &status_script(label), true)?;
    let rendered = match label {
        Some(_) => render(host, &one_report(host, &text).map_err(fail)?, lines),
        None => {
            let (lock, reports) = parse_reports(&text).map_err(fail)?;
            render_list(host, lock.as_deref(), &reports)
        }
    };
    crate::write_status(|out| out.write_all(rendered.as_bytes()))
}

fn follow(args: &[String]) -> Result<(), u8> {
    let (positional, lines) = parse_view(args, true)?;
    let [host, label] = positional.as_slice() else {
        return Err(usage_error());
    };
    validate_label(label).map_err(fail)?;
    eprintln!("vm: following {label} on {host}; stopping this leaves the job running");
    remote(host, &follow_script(label, lines), false)?;
    let text = remote(host, &status_script(Some(label)), true)?;
    let report = one_report(host, &text).map_err(fail)?;
    println!();
    print!("{}", render(host, &report, 0));
    match report.state() {
        State::Finished(0) => Ok(()),
        State::Finished(code) => Err(exit_code(code)),
        State::Refused => Err(75),
        // `follow` returns once the runner ends; a runner that is still
        // alive means the ssh session ended first.
        State::Lost | State::Starting | State::Running => Err(1),
    }
}

fn fetch(args: &[String]) -> Result<(), u8> {
    let [host, label, remote_rel, local_destination] = args else {
        return Err(usage_error());
    };
    let local_path = Path::new(local_destination);
    let summary = fetch_path(host, label, remote_rel, local_path)?;
    println!(
        "vm fetch: saved {} file(s) ({} bytes) from {host}:{label}/{remote_rel} to {}",
        summary.file_count,
        summary.byte_count,
        local_path.display()
    );
    Ok(())
}

pub(super) fn fail(error: String) -> u8 {
    eprintln!("vm: {error}");
    1
}

fn usage_error() -> u8 {
    eprintln!("{USAGE}");
    2
}

pub(crate) fn run(args: &[String]) -> Result<(), u8> {
    match args.first().map(String::as_str) {
        Some("start") => start(&args[1..]),
        Some("status") => status(&args[1..]),
        Some("follow") => follow(&args[1..]),
        Some("fetch") => fetch(&args[1..]),
        Some("complexity") => orchestrate::run_complexity(&args[1..]),
        Some("status-refresh") => orchestrate::run_status_refresh(&args[1..]),
        Some("bench-refresh") => orchestrate::run_bench_refresh(&args[1..]),
        Some("qualify") => orchestrate::run_qualify(&args[1..]),
        Some("-h" | "--help" | "help") => {
            println!("{USAGE}");
            Ok(())
        }
        _ => Err(usage_error()),
    }
}
