//! Local orchestration over Omega's LAN VMs (`mbx xtask vm <workflow>`).
//!
//! Omega executes heavy compiler work on dedicated LAN VMs (`omega-linux`,
//! `omega-win`, `omega-mac`, and optional guest VMs) under
//! `~/omega-agent/bin/vm-heavy` rather than on GitHub Actions self-hosted
//! runners. This module provides the missing local orchestration layer that
//! prepares clean commit-pinned worktrees on those VMs, runs each measurement
//! or qualification workflow inside one `vm-heavy` lock hold, fetches the
//! resulting reports back locally over `ssh <host> sh -s`, and updates
//! published dashboard data ready for `.github/workflows/pages.yml`:
//!
//! - `complexity`: runs the bounded advisory Psi work comparison on the local
//!   Linux VM (`omega-linux` by default), using strictly the reviewed base
//!   compiler and library, fetches `summary.md` plus per-entry diagnostics,
//!   and optionally comments on a pull request via `gh pr comment`.
//! - `status-refresh`: dispatches `mbx xtask sample-gate --out ...` at one
//!   pinned commit across LAN VMs in parallel, fetches every host JSON report,
//!   and packs `wiki/status/status.json` locally via `mbx xtask status-pack`.
//! - `bench-refresh`: builds release `omega` and runs `mbx xtask bench all` on
//!   a dedicated target VM, fetches the updated host JSON into
//!   `wiki/benchmarks/data/`, and runs `mbx xtask bench validate` locally.
//! - `qualify`: runs `mbx xtask qualify` (and `wasm_compare_tests` for Wasm
//!   targets, replacing the retired self-hosted Wasm workflow) on a LAN VM and
//!   fetches the qualification summary and evidence bundle locally.
//!
//! Every orchestrated job works inside a dedicated warm worktree under
//! `~/omega-agent/worktrees/` on the target VM so the VM's primary checkout
//! stays untouched while Cargo's `target/` cache stays warm across runs.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::Value;

use crate::repository::git;
use crate::{bench, repo_root, samples, status};

use super::{
    Report, State, exit_code, fail, fetch_path, sh_quote, start_job_script, validate_label,
    validate_relative_path, wait_for_job,
};

const DEFAULT_COMPLEXITY_HOST: &str = "omega-linux";
const DEFAULT_COMPLEXITY_TARGET: &str = "linux_x86_64";
const DEFAULT_COMPLEXITY_ANALYSIS_LIMIT: u64 = 250_000;
const DEFAULT_COMPLEXITY_TIMEOUT_SECONDS: u64 = 90;
const DEFAULT_WASM_HOST: &str = "omega-linux";
const DEFAULT_STATUS_HOSTS: &[&str] = &["omega-linux", "omega-win", "omega-mac"];
/// Bound concurrent `sample-gate` workers on 11-16 GiB LAN VMs so unfiltered
/// sweeps do not trigger OOM kills when all host cores are active.
const DEFAULT_STATUS_JOBS: usize = 4;

const COMPLEXITY_TRAVERSAL_PROJECT: &str =
    "source-rust/application/tests/fixtures/complexity/valid/traversal";
const COMPLEXITY_FIXED_MACHINES: &[&str] = &["pairs", "repeated", "escape_lines", "runner", "main"];

/// Default portable samples for `wasm32_wasi` qualification (preserved from
/// the retired `.github/workflows/wasm-qualification.yml` workflow).
const DEFAULT_WASM32_WASI_SAMPLES: &str = "\
samples/programs/algorithms/record_range_search,\
samples/programs/arithmetic/invalid_fixed_limb_bignum,\
samples/programs/arithmetic/wrapping_collatz_max,\
samples/programs/basics/standalone,\
samples/programs/collections/segmented_packet_checksum,\
samples/programs/scientific/w100/nf02_numeric_accuracy_policy/error_budget,\
samples/programs/scientific/w100/nf09_dot_scaled_norm_axpy/ordinary,\
samples/programs/systems/round_robin_jobs,\
samples/programs/text/byte_pattern_search";

const DEFAULT_WASM_OTHER_SAMPLES: &str = "samples/programs/arithmetic/invalid_fixed_limb_bignum";

const COMPLEXITY_USAGE: &str = "\
usage: mbx xtask vm complexity [options]

Run the advisory Psi work comparison on a LAN Linux VM under vm-heavy,
fetch the Markdown summary and per-entry artifacts locally, and optionally
post the summary to a pull request.

options:
  --host <host>             SSH destination (default: omega-linux)
  --pr <number>             Resolve base/head SHAs and fetch ref from GitHub PR
  --base <rev>              Base revision (default: origin/main when --pr omitted)
  --head <rev>              Candidate revision (default: HEAD when --pr omitted)
  --fetch-ref <refspec>     Extra origin refspec to fetch on the VM for head
  --target <target>         Complexity target profile (default: linux_x86_64)
  --analysis-limit <steps>  Per-entry step budget (default: 250000)
  --entry-timeout <sec>     Per-entry timeout in seconds (default: 90)
  --out <dir>               Local directory for fetched artifacts
  --label <label>           VM job label (default: complexity-<short-head>)
  --repo <path>             Explicit Omega git checkout path on the VM
  --post-comment            Post summary.md to --pr via `gh pr comment`
  --no-follow               Start detached on the VM and exit immediately";

const STATUS_REFRESH_USAGE: &str = "\
usage: mbx xtask vm status-refresh [options]

Run `mbx xtask sample-gate --out ...` at one pinned commit across LAN VMs in
parallel under vm-heavy, fetch all host reports, and pack `status.json` locally.

options:
  --host <host>             LAN VM host (repeatable; default: omega-linux, omega-win, omega-mac)
  --commit <rev>            Pinned commit to measure (default: origin/main)
  --out <path>              Output snapshot path (default: wiki/status/status.json)
  --artifacts <dir>         Local directory for fetched host JSON reports
  --profile <dev|release>   Compiler profile passed to status-pack (default: dev)
  --filter <fragments>      Optional sample-gate --filter (for bounded smoke runs)
  --check-only              Pass --check-only to sample-gate
  --source-only             Pass --source-only to sample-gate
  --jobs <n>                Pass --jobs <n> to sample-gate (default: 4)
  --release-url <url>       Pass --release-url to status-pack
  --repo-checks-passed      Pass --repo-checks-passed to status-pack
  --allow-dirty             Pass --allow-dirty to status-pack
  --repo <host=path>        Override Omega git checkout path on one VM (repeatable)
  --label-prefix <prefix>   Job label prefix (default: status-<short-commit>)
  --no-pack                 Fetch host JSON reports without running status-pack
  --no-follow               Start jobs detached on every host and exit immediately";

const BENCH_REFRESH_USAGE: &str = "\
usage: mbx xtask vm bench-refresh --host <host> --data-file <path> [options]

Build release `omega` and run `mbx xtask bench all` on a dedicated LAN target VM
under vm-heavy, fetch the updated host JSON into the local checkout, and validate.

options:
  --host <host>             Dedicated LAN target VM (required)
  --data-file <path>        Repo-relative host JSON under wiki/benchmarks/data/ (required)
  --commit <rev>            Pinned commit to measure (default: origin/main)
  --runs <1..15>            Suite/pillar repetitions forwarded to `bench all`
  --runtime-runs <1..15>    Runtime repetitions forwarded to `bench all`
  --only <name>             Workload filter forwarded to `bench all`
  --skip-pillars            Pass --skip-pillars to `bench all`
  --build-rust-lexer        Pass --build-rust-lexer to `bench all` (default unless --skip-rust-lexer)
  --skip-rust-lexer         Pass --skip-rust-lexer to `bench all`
  --skip-build              Reuse existing VM release binary (requires --build-wall-s)
  --build-wall-s <sec>      Explicit release build wall seconds
  --artifacts <dir>         Local directory for raw bench-out artifacts
  --label <label>           VM job label (default: bench-<short-commit>)
  --repo <path>             Explicit Omega git checkout path on the VM
  --no-validate             Skip local `mbx xtask bench validate`
  --no-follow               Start detached on the VM and exit immediately";

const QUALIFY_USAGE: &str = "\
usage: mbx xtask vm qualify [options]

Run `mbx xtask qualify` (and `wasm_compare_tests` for Wasm targets) on a LAN VM
under vm-heavy and fetch the qualification summary and evidence locally.

options:
  --host <host>             LAN VM host (default: omega-linux for wasm* targets; required otherwise)
  --target <target>         Qualification target (default: host native target)
  --samples <paths>         Comma-separated exact samples/... paths (defaulted for wasm* targets)
  --commit <rev>            Pinned commit to qualify (default: origin/main)
  --wasm-suite              Run `wasmtime` check + `wasm_compare_tests` (default for wasm* targets)
  --skip-wasm-suite         Skip `wasm_compare_tests` on wasm* targets
  --full-evidence           Fetch the entire qualify/ directory instead of summary JSONs
  --out <dir>               Local directory for fetched qualification files
  --label <label>           VM job label (default: qualify-<target>-<short-commit>)
  --repo <path>             Explicit Omega git checkout path on the VM
  --no-follow               Start detached on the VM and exit immediately";

/// Shared POSIX shell helpers embedded in every orchestrated VM job script:
/// locates the VM's Omega checkout, fetches a commit if absent, and resets a
/// persistent warm worktree under `~/omega-agent/worktrees/<slot>` while
/// keeping Cargo's gitignored `target/` directory intact.
pub(super) fn remote_workspace_prelude(explicit_repo: Option<&str>) -> String {
    let repo_value = explicit_repo
        .map(sh_quote)
        .unwrap_or_else(|| "''".to_owned());
    format!(
        r#"#!/bin/sh
set -eu
job_dir=$(cd "$(dirname "$0")" && pwd)
artifacts="$job_dir/artifacts"
rm -rf "$artifacts"
mkdir -p "$artifacts"

explicit_repo={repo_value}
repo=''
if [ -n "$explicit_repo" ]; then
  repo="$explicit_repo"
elif [ -n "${{OMEGA_VM_REPO:-}}" ] && [ -d "$OMEGA_VM_REPO/.git" ]; then
  repo="$OMEGA_VM_REPO"
else
  agent_parent=$(dirname "$(cd "$HOME/omega-agent" && pwd -P)")
  for candidate in "$HOME/Omega" "$agent_parent/Omega" "$HOME/Development/Omega"; do
    if [ -d "$candidate/.git" ]; then
      repo="$candidate"
      break
    fi
  done
fi
if [ -z "$repo" ] || [ ! -d "$repo/.git" ]; then
  echo "vm-orchestrate: cannot locate Omega git checkout on this VM (pass --repo or set OMEGA_VM_REPO)" >&2
  exit 3
fi

ensure_commit() {{
  target_commit=$1
  extra_ref=$2
  if git -C "$repo" cat-file -e "${{target_commit}}^{{commit}}" 2>/dev/null; then
    return 0
  fi
  if [ -n "$extra_ref" ]; then
    git -C "$repo" fetch --quiet origin "$extra_ref" 2>/dev/null || true
  fi
  if ! git -C "$repo" cat-file -e "${{target_commit}}^{{commit}}" 2>/dev/null; then
    git -C "$repo" fetch --quiet origin "$target_commit" 2>/dev/null || git -C "$repo" fetch --quiet origin main
  fi
  if ! git -C "$repo" cat-file -e "${{target_commit}}^{{commit}}" 2>/dev/null; then
    echo "vm-orchestrate: commit $target_commit is not reachable from origin in $repo" >&2
    exit 3
  fi
}}

prepare_worktree() {{
  slot_name=$1
  target_commit=$2
  worktree_dir="$HOME/omega-agent/worktrees/$slot_name"
  mkdir -p "$HOME/omega-agent/worktrees"
  if [ -e "$worktree_dir/.git" ]; then
    git -C "$worktree_dir" checkout --detach --force "$target_commit"
    git -C "$worktree_dir" clean -fd
    git -C "$worktree_dir" clean -fdx -- samples
  else
    rm -rf "$worktree_dir"
    git -C "$repo" worktree prune 2>/dev/null || true
    git -C "$repo" worktree add --detach "$worktree_dir" "$target_commit"
  fi
  actual_commit=$(git -C "$worktree_dir" rev-parse HEAD)
  if [ "$actual_commit" != "$target_commit" ]; then
    echo "vm-orchestrate: worktree $worktree_dir is at $actual_commit, expected $target_commit" >&2
    exit 3
  fi
}}
"#
    )
}

fn short_sha(commit: &str) -> &str {
    &commit[..commit.len().min(11)]
}

fn resolve_local_commit(root: &Path, revision: &str) -> Result<String, String> {
    let spec = format!("{revision}^{{commit}}");
    let resolved = git(root, &["rev-parse", "--verify", &spec])?;
    let trimmed = resolved.trim();
    if trimmed.len() < 7 || !trimmed.bytes().all(|byte| byte.is_ascii_hexdigit()) {
        return Err(format!("could not resolve `{revision}` to a commit SHA"));
    }
    Ok(trimmed.to_owned())
}

fn resolve_pr_commits(root: &Path, pr_number: u64) -> Result<(String, String, String), String> {
    let output = Command::new("gh")
        .args([
            "pr",
            "view",
            &pr_number.to_string(),
            "--json",
            "baseRefOid,headRefOid",
        ])
        .current_dir(root)
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("cannot run `gh pr view {pr_number}`: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "`gh pr view {pr_number}` failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    let parsed: Value = serde_json::from_slice(&output.stdout)
        .map_err(|error| format!("invalid JSON from `gh pr view {pr_number}`: {error}"))?;
    let base = parsed["baseRefOid"]
        .as_str()
        .filter(|value| !value.is_empty())
        .ok_or_else(|| format!("PR #{pr_number} JSON missing baseRefOid"))?
        .to_owned();
    let head = parsed["headRefOid"]
        .as_str()
        .filter(|value| !value.is_empty())
        .ok_or_else(|| format!("PR #{pr_number} JSON missing headRefOid"))?
        .to_owned();
    let fetch_ref = format!("refs/pull/{pr_number}/head");
    Ok((base, head, fetch_ref))
}

fn sanitize_label_fragment(text: &str) -> String {
    let mut sanitized = String::with_capacity(text.len());
    for character in text.chars() {
        if character.is_ascii_alphanumeric() || matches!(character, '.' | '_' | '-') {
            sanitized.push(character);
        } else {
            sanitized.push('-');
        }
    }
    let trimmed = sanitized.trim_start_matches(['.', '-']);
    if trimmed.is_empty() {
        "job".to_owned()
    } else {
        trimmed.to_owned()
    }
}

fn resolve_output_path(root: &Path, path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        root.join(path)
    }
}

/// Classify one `omega source complexity --compare` exit code and stdout
/// identically to the retired `.github/workflows/complexity.yml` contract.
/// Arbitrary diagnostics are never interpolated into Markdown.
#[cfg_attr(not(test), allow(dead_code))]
pub(super) fn classify_complexity_outcome(code: i32, stdout: &str) -> &'static str {
    let last_line = stdout
        .lines()
        .next_back()
        .unwrap_or("")
        .trim_end_matches('\r');
    match (code, last_line) {
        (0, "Unchanged advisory evidence") => "Unchanged",
        (1, "Review required · work ceiling increased") => "Increased",
        (1, "Review required · work ceiling decreased") => "Decreased",
        (1, "Review required · incomplete analysis") => "Incomplete",
        (1, "Review required · numeric coverage changed") => "Coverage changed",
        (1, "Review required · entry, attribution or expression changed") => "Evidence changed",
        (75, _) => "Runner busy",
        (124 | 137, _) => "Timed out",
        _ => "Unavailable",
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct ComplexityOptions {
    pub(super) host: String,
    pub(super) pr_number: Option<u64>,
    pub(super) base_rev: Option<String>,
    pub(super) head_rev: Option<String>,
    pub(super) fetch_ref: Option<String>,
    pub(super) target: String,
    pub(super) analysis_limit: u64,
    pub(super) entry_timeout_seconds: u64,
    pub(super) out_dir: Option<PathBuf>,
    pub(super) label: Option<String>,
    pub(super) remote_repo: Option<String>,
    pub(super) post_comment: bool,
    pub(super) no_follow: bool,
}

impl Default for ComplexityOptions {
    fn default() -> Self {
        Self {
            host: DEFAULT_COMPLEXITY_HOST.to_owned(),
            pr_number: None,
            base_rev: None,
            head_rev: None,
            fetch_ref: None,
            target: DEFAULT_COMPLEXITY_TARGET.to_owned(),
            analysis_limit: DEFAULT_COMPLEXITY_ANALYSIS_LIMIT,
            entry_timeout_seconds: DEFAULT_COMPLEXITY_TIMEOUT_SECONDS,
            out_dir: None,
            label: None,
            remote_repo: None,
            post_comment: false,
            no_follow: false,
        }
    }
}

pub(super) fn parse_complexity_args(args: &[String]) -> Result<Option<ComplexityOptions>, String> {
    let mut options = ComplexityOptions::default();
    let mut argument_index = 0;
    while argument_index < args.len() {
        let flag = args[argument_index].as_str();
        let next_value = |index: &mut usize, name: &str| -> Result<String, String> {
            *index += 1;
            args.get(*index)
                .cloned()
                .ok_or_else(|| format!("{name} requires a value"))
        };
        match flag {
            "-h" | "--help" => return Ok(None),
            "--host" => options.host = next_value(&mut argument_index, flag)?,
            "--pr" => {
                let raw = next_value(&mut argument_index, flag)?;
                options.pr_number = Some(
                    raw.parse::<u64>()
                        .map_err(|_| format!("invalid --pr number `{raw}`"))?,
                );
            }
            "--base" => options.base_rev = Some(next_value(&mut argument_index, flag)?),
            "--head" => options.head_rev = Some(next_value(&mut argument_index, flag)?),
            "--fetch-ref" => options.fetch_ref = Some(next_value(&mut argument_index, flag)?),
            "--target" => options.target = next_value(&mut argument_index, flag)?,
            "--analysis-limit" => {
                let raw = next_value(&mut argument_index, flag)?;
                options.analysis_limit = raw
                    .parse::<u64>()
                    .ok()
                    .filter(|value| *value > 0)
                    .ok_or_else(|| format!("invalid --analysis-limit `{raw}`"))?;
            }
            "--entry-timeout" => {
                let raw = next_value(&mut argument_index, flag)?;
                options.entry_timeout_seconds = raw
                    .parse::<u64>()
                    .ok()
                    .filter(|value| *value > 0)
                    .ok_or_else(|| format!("invalid --entry-timeout `{raw}`"))?;
            }
            "--out" => {
                options.out_dir = Some(PathBuf::from(next_value(&mut argument_index, flag)?))
            }
            "--label" => options.label = Some(next_value(&mut argument_index, flag)?),
            "--repo" => options.remote_repo = Some(next_value(&mut argument_index, flag)?),
            "--post-comment" => options.post_comment = true,
            "--no-follow" => options.no_follow = true,
            other => return Err(format!("unknown option `{other}`\n\n{COMPLEXITY_USAGE}")),
        }
        argument_index += 1;
    }
    if options.post_comment && options.pr_number.is_none() {
        return Err("--post-comment requires --pr <number>".to_owned());
    }
    if options.post_comment && options.no_follow {
        return Err("--post-comment cannot be combined with --no-follow".to_owned());
    }
    Ok(Some(options))
}

/// Builds the POSIX shell job script that runs the advisory Psi work
/// comparison on the target VM using strictly the reviewed base compiler and
/// base standard library.
pub(super) fn complexity_job_script(
    base_sha: &str,
    head_sha: &str,
    fetch_ref: Option<&str>,
    target: &str,
    analysis_limit: u64,
    entry_timeout_seconds: u64,
    explicit_repo: Option<&str>,
) -> String {
    let mut script = remote_workspace_prelude(explicit_repo);
    let fixed_entries = COMPLEXITY_FIXED_MACHINES
        .iter()
        .map(|machine| format!("{COMPLEXITY_TRAVERSAL_PROJECT}:{machine}"))
        .collect::<Vec<_>>()
        .join("\n");
    let fetch_ref_quoted = fetch_ref.map(sh_quote).unwrap_or_else(|| "''".to_owned());
    script.push_str(&format!(
        r#"base_sha={base_quoted}
head_sha={head_quoted}
fetch_ref={fetch_ref_quoted}
target_profile={target_quoted}
analysis_limit={analysis_limit}
entry_timeout={entry_timeout_seconds}

ensure_commit "$base_sha" ''
ensure_commit "$head_sha" "$fetch_ref"
prepare_worktree complexity-base "$base_sha"
prepare_worktree complexity-head "$head_sha"

base_wt="$HOME/omega-agent/worktrees/complexity-base"
head_wt="$HOME/omega-agent/worktrees/complexity-head"

(
  cd "$base_wt"
  mbx build --release --locked -p omega < /dev/null
)

omega_bin="$base_wt/target/release/omega"
if [ -x "${{omega_bin}}.exe" ]; then
  omega_bin="${{omega_bin}}.exe"
fi
export OMEGA_LIBRARY_ROOT="$base_wt/source/library"
printf '%s\n%s\n' "$base_sha" "$head_sha" > "$artifacts/revisions"

summary="$artifacts/summary.md"
{{
  printf '%s\n' '### Advisory Psi work per invocation'
  printf 'Base analyzer and library %s. Candidate %s.\n' "$base_sha" "$head_sha"
  printf '%s, schedule 1, %s steps per entry, %s seconds per comparison.\n' "$target_profile" "$analysis_limit" "$entry_timeout"
  printf '%s\n' 'Five fixed entries plus up to three changed baseline samples at samples/programs/group/project. New or deeper projects are outside this report.'
  printf '%s\n' 'A dash means there is no numeric maximum. Compiler and library changes in the candidate are outside this comparison.'
  printf '%s\n' 'Ceilings are bounds. A change calls for review. See the evidence directory for expressions and diagnostics.'
  printf '\n'
  printf '%s\n' '| Project | Entry | Base maximum | Head maximum | Result |'
  printf '%s\n' '| --- | --- | ---: | ---: | --- |'
}} > "$summary"

is_plain_segment() {{
  case "$1" in
    ''|*[!a-zA-Z0-9_-]*) return 1 ;;
    *) return 0 ;;
  esac
}}

entries_file="$artifacts/entries.list"
cat > "$entries_file" <<'OMEGA_FIXED_ENTRIES'
{fixed_entries}
OMEGA_FIXED_ENTRIES

entry_count=5
for manifest in "$base_wt"/samples/programs/*/*/build.omg; do
  [ -f "$manifest" ] || continue
  project=${{manifest#"$base_wt"/}}
  project=${{project%/build.omg}}
  tail_path=${{project#samples/programs/}}
  group_name=${{tail_path%%/*}}
  project_name=${{tail_path#*/}}
  if [ "$group_name/$project_name" != "$tail_path" ]; then
    continue
  fi
  is_plain_segment "$group_name" || continue
  is_plain_segment "$project_name" || continue
  if ! diff -qr --no-dereference "$base_wt/$project" "$head_wt/$project" >/dev/null 2>&1; then
    printf '%s:default\n' "$project" >> "$entries_file"
    entry_count=$((entry_count + 1))
    if [ "$entry_count" -ge 8 ]; then
      break
    fi
  fi
done

run_bounded() {{
  seconds=$1
  shift
  if command -v timeout >/dev/null 2>&1; then
    timeout -k 5 "$seconds" "$@"
  else
    "$@"
  fi
}}

while IFS= read -r item; do
  [ -n "$item" ] || continue
  project=${{item%:*}}
  entry=${{item##*:}}
  safe_project=$(printf '%s' "$project" | tr '/' '_')
  file_prefix="$artifacts/${{safe_project}}-${{entry}}"
  code=0
  if [ "$entry" = default ]; then
    run_bounded "$entry_timeout" "$omega_bin" source complexity --target "$target_profile" \
      --analysis-limit "$analysis_limit" --compare "$base_wt/$project/build.omg" \
      "$head_wt/$project/build.omg" </dev/null >"$file_prefix.txt" 2>"$file_prefix.err" || code=$?
  else
    run_bounded "$entry_timeout" "$omega_bin" source complexity --target "$target_profile" \
      --analysis-limit "$analysis_limit" --machine "$entry" --compare "$base_wt/$project/build.omg" \
      "$head_wt/$project/build.omg" </dev/null >"$file_prefix.txt" 2>"$file_prefix.err" || code=$?
  fi
  printf '%s\n' "$code" > "$file_prefix.exit"
  last_line=$(tail -n 1 "$file_prefix.txt" 2>/dev/null | tr -d '\r')
  # Never interpolate arbitrary diagnostics into Markdown.
  case "$code:$last_line" in
    '0:Unchanged advisory evidence') result='Unchanged' ;;
    '1:Review required · work ceiling increased') result='Increased' ;;
    '1:Review required · work ceiling decreased') result='Decreased' ;;
    '1:Review required · incomplete analysis') result='Incomplete' ;;
    '1:Review required · numeric coverage changed') result='Coverage changed' ;;
    '1:Review required · entry, attribution or expression changed') result='Evidence changed' ;;
    75:*) result='Runner busy' ;;
    124:*|137:*) result='Timed out' ;;
    *) result='Unavailable' ;;
  esac
  before=''
  after=''
  if [ "$result" != 'Unavailable' ] && [ "$code" -le 1 ]; then
    before=$(sed -n '/^Baseline$/,/^Current$/s/^Work ceiling .* (at maxima: \([0-9]*\))$/\1/p' "$file_prefix.txt" | head -n 1)
    after=$(sed -n '/^Current$/,$s/^Work ceiling .* (at maxima: \([0-9]*\))$/\1/p' "$file_prefix.txt" | head -n 1)
  fi
  printf '| %s | %s | %s | %s | %s |\n' "$project" "$entry" "${{before:-—}}" "${{after:-—}}" "$result" >> "$summary"
done < "$entries_file"
"#,
        base_quoted = sh_quote(base_sha),
        head_quoted = sh_quote(head_sha),
        target_quoted = sh_quote(target),
    ));
    script
}

pub(super) fn run_complexity(args: &[String]) -> Result<(), u8> {
    let Some(options) = parse_complexity_args(args).map_err(fail)? else {
        println!("{COMPLEXITY_USAGE}");
        return Ok(());
    };
    let root = repo_root()?;
    let (base_sha, head_sha, fetch_ref) = if let Some(pr_number) = options.pr_number {
        let (pr_base, pr_head, pr_ref) = resolve_pr_commits(&root, pr_number).map_err(fail)?;
        let base = match &options.base_rev {
            Some(rev) => resolve_local_commit(&root, rev).map_err(fail)?,
            None => pr_base,
        };
        let head = match &options.head_rev {
            Some(rev) => resolve_local_commit(&root, rev).map_err(fail)?,
            None => pr_head,
        };
        let refspec = options.fetch_ref.clone().unwrap_or(pr_ref);
        (base, head, Some(refspec))
    } else {
        let base_spec = options.base_rev.as_deref().unwrap_or("origin/main");
        let head_spec = options.head_rev.as_deref().unwrap_or("HEAD");
        let base = resolve_local_commit(&root, base_spec).map_err(fail)?;
        let head = resolve_local_commit(&root, head_spec).map_err(fail)?;
        (base, head, options.fetch_ref.clone())
    };

    let label = options
        .label
        .unwrap_or_else(|| format!("complexity-{}", short_sha(&head_sha)));
    validate_label(&label).map_err(fail)?;

    let script = complexity_job_script(
        &base_sha,
        &head_sha,
        fetch_ref.as_deref(),
        &options.target,
        options.analysis_limit,
        options.entry_timeout_seconds,
        options.remote_repo.as_deref(),
    );

    let report = start_job_script(&options.host, &label, &script)?;
    if options.no_follow {
        return report_start_result(&options.host, &label, &report);
    }
    let final_report = finish_or_follow(&options.host, &label, report)?;
    ensure_finished_ok(&options.host, &label, &final_report)?;

    let out_dir = match &options.out_dir {
        Some(path) => resolve_output_path(&root, path),
        None => root.join("build/vm-reports").join(&label),
    };
    let summary = fetch_path(&options.host, &label, "artifacts", &out_dir)?;
    println!(
        "vm complexity: fetched {} file(s) ({} bytes) into {}",
        summary.file_count,
        summary.byte_count,
        out_dir.display()
    );
    let summary_md_path = out_dir.join("summary.md");
    let summary_markdown = fs::read_to_string(&summary_md_path).map_err(|error| {
        fail(format!(
            "cannot read {}: {error}",
            summary_md_path.display()
        ))
    })?;
    println!("\n{summary_markdown}");

    if options.post_comment
        && let Some(pr_number) = options.pr_number
    {
        let status = Command::new("gh")
            .args(["pr", "comment", &pr_number.to_string(), "--body-file"])
            .arg(&summary_md_path)
            .current_dir(&root)
            .stdin(Stdio::null())
            .status()
            .map_err(|error| fail(format!("cannot run `gh pr comment {pr_number}`: {error}")))?;
        if !status.success() {
            return Err(fail(format!(
                "`gh pr comment {pr_number}` failed with {status}"
            )));
        }
        println!("vm complexity: posted summary to PR #{pr_number}");
    }
    Ok(())
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct StatusRefreshOptions {
    pub(super) hosts: Vec<String>,
    pub(super) commit_rev: String,
    pub(super) out_path: PathBuf,
    pub(super) artifacts_dir: Option<PathBuf>,
    pub(super) profile: String,
    pub(super) filter: Option<String>,
    pub(super) check_only: bool,
    pub(super) source_only: bool,
    pub(super) jobs: usize,
    pub(super) release_url: Option<String>,
    pub(super) repo_checks_passed: bool,
    pub(super) allow_dirty: bool,
    pub(super) remote_repos: BTreeMap<String, String>,
    pub(super) label_prefix: Option<String>,
    pub(super) no_pack: bool,
    pub(super) no_follow: bool,
}

impl Default for StatusRefreshOptions {
    fn default() -> Self {
        Self {
            hosts: Vec::new(),
            commit_rev: "origin/main".to_owned(),
            out_path: PathBuf::from("wiki/status/status.json"),
            artifacts_dir: None,
            profile: "dev".to_owned(),
            filter: None,
            check_only: false,
            source_only: false,
            jobs: DEFAULT_STATUS_JOBS,
            release_url: None,
            repo_checks_passed: false,
            allow_dirty: false,
            remote_repos: BTreeMap::new(),
            label_prefix: None,
            no_pack: false,
            no_follow: false,
        }
    }
}

pub(super) fn parse_status_refresh_args(
    args: &[String],
) -> Result<Option<StatusRefreshOptions>, String> {
    let mut options = StatusRefreshOptions::default();
    let mut argument_index = 0;
    while argument_index < args.len() {
        let flag = args[argument_index].as_str();
        let next_value = |index: &mut usize, name: &str| -> Result<String, String> {
            *index += 1;
            args.get(*index)
                .cloned()
                .ok_or_else(|| format!("{name} requires a value"))
        };
        match flag {
            "-h" | "--help" => return Ok(None),
            "--host" => options.hosts.push(next_value(&mut argument_index, flag)?),
            "--commit" => options.commit_rev = next_value(&mut argument_index, flag)?,
            "--out" => options.out_path = PathBuf::from(next_value(&mut argument_index, flag)?),
            "--artifacts" => {
                options.artifacts_dir = Some(PathBuf::from(next_value(&mut argument_index, flag)?))
            }
            "--profile" => {
                let value = next_value(&mut argument_index, flag)?;
                if !matches!(value.as_str(), "dev" | "release") {
                    return Err(format!(
                        "--profile must be `dev` or `release`, got `{value}`"
                    ));
                }
                options.profile = value;
            }
            "--filter" => options.filter = Some(next_value(&mut argument_index, flag)?),
            "--check-only" => options.check_only = true,
            "--source-only" => options.source_only = true,
            "--jobs" => {
                let raw = next_value(&mut argument_index, flag)?;
                options.jobs = raw
                    .parse::<usize>()
                    .ok()
                    .filter(|value| *value > 0)
                    .ok_or_else(|| format!("invalid --jobs `{raw}`"))?;
            }
            "--release-url" => options.release_url = Some(next_value(&mut argument_index, flag)?),
            "--repo-checks-passed" => options.repo_checks_passed = true,
            "--allow-dirty" => options.allow_dirty = true,
            "--repo" => {
                let spec = next_value(&mut argument_index, flag)?;
                let (host, repo_path) = spec
                    .split_once('=')
                    .ok_or_else(|| format!("--repo expects <host=path>, got `{spec}`"))?;
                if host.is_empty() || repo_path.is_empty() {
                    return Err(format!("--repo expects <host=path>, got `{spec}`"));
                }
                options
                    .remote_repos
                    .insert(host.to_owned(), repo_path.to_owned());
            }
            "--label-prefix" => options.label_prefix = Some(next_value(&mut argument_index, flag)?),
            "--no-pack" => options.no_pack = true,
            "--no-follow" => options.no_follow = true,
            other => {
                return Err(format!(
                    "unknown option `{other}`\n\n{STATUS_REFRESH_USAGE}"
                ));
            }
        }
        argument_index += 1;
    }
    if options.check_only && options.source_only {
        return Err("select at most one of --check-only or --source-only".to_owned());
    }
    if options.hosts.is_empty() {
        options.hosts = DEFAULT_STATUS_HOSTS
            .iter()
            .map(|host| (*host).to_owned())
            .collect();
    }
    Ok(Some(options))
}

pub(super) fn status_refresh_job_script(
    commit_sha: &str,
    options: &StatusRefreshOptions,
    explicit_repo: Option<&str>,
) -> String {
    let mut script = remote_workspace_prelude(explicit_repo);
    let mut gate_args = vec![
        "mbx".to_owned(),
        "xtask".to_owned(),
        "sample-gate".to_owned(),
    ];
    if let Some(filter) = &options.filter {
        gate_args.push("--filter".to_owned());
        gate_args.push(sh_quote(filter));
    }
    if options.check_only {
        gate_args.push("--check-only".to_owned());
    }
    if options.source_only {
        gate_args.push("--source-only".to_owned());
    }
    gate_args.push("--jobs".to_owned());
    gate_args.push(options.jobs.to_string());
    gate_args.push("--out".to_owned());
    gate_args.push("\"$artifacts/sample-gate.json\"".to_owned());
    let gate_command = gate_args.join(" ");

    script.push_str(&format!(
        r#"commit_sha={commit_quoted}
ensure_commit "$commit_sha" ''
prepare_worktree orchestrator "$commit_sha"
worktree_dir="$HOME/omega-agent/worktrees/orchestrator"

cd "$worktree_dir"
code=0
{gate_command} </dev/null || code=$?
printf '%s\n' "$code" > "$artifacts/sample-gate.exit"
if [ -s "$artifacts/sample-gate.json" ] && [ "$code" -le 1 ]; then
  exit 0
fi
exit "$code"
"#,
        commit_quoted = sh_quote(commit_sha),
    ));
    script
}

pub(super) fn run_status_refresh(args: &[String]) -> Result<(), u8> {
    let Some(options) = parse_status_refresh_args(args).map_err(fail)? else {
        println!("{STATUS_REFRESH_USAGE}");
        return Ok(());
    };
    let root = repo_root()?;
    let commit_sha = resolve_local_commit(&root, &options.commit_rev).map_err(fail)?;
    let prefix = options
        .label_prefix
        .clone()
        .unwrap_or_else(|| format!("status-{}", short_sha(&commit_sha)));

    let mut host_jobs: Vec<(String, String, String)> = Vec::with_capacity(options.hosts.len());
    for host in &options.hosts {
        let label = format!("{prefix}-{}", sanitize_label_fragment(host));
        validate_label(&label).map_err(fail)?;
        let script = status_refresh_job_script(
            &commit_sha,
            &options,
            options.remote_repos.get(host).map(String::as_str),
        );
        host_jobs.push((host.clone(), label, script));
    }

    let started: Vec<(String, String, Result<Report, u8>)> = std::thread::scope(|scope| {
        let handles: Vec<_> = host_jobs
            .iter()
            .map(|(host, label, script)| {
                scope.spawn(move || {
                    (
                        host.clone(),
                        label.clone(),
                        start_job_script(host, label, script),
                    )
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| handle.join().expect("vm start thread panicked"))
            .collect()
    });

    let mut active_jobs = Vec::new();
    let mut start_failures = Vec::new();
    for (host, label, outcome) in started {
        match outcome {
            Ok(report) => {
                if options.no_follow {
                    if let Err(code) = report_start_result(&host, &label, &report) {
                        start_failures.push((host, code));
                    }
                } else {
                    active_jobs.push((host, label, report));
                }
            }
            Err(code) => start_failures.push((host, code)),
        }
    }
    if !start_failures.is_empty() {
        for (host, code) in &start_failures {
            eprintln!("vm status-refresh: {host} failed to start (exit {code})");
        }
        return Err(start_failures[0].1);
    }
    if options.no_follow {
        return Ok(());
    }

    let completed: Vec<(String, String, Result<Report, u8>)> = std::thread::scope(|scope| {
        let handles: Vec<_> = active_jobs
            .into_iter()
            .map(|(host, label, initial)| {
                scope.spawn(move || {
                    let result = match initial.state() {
                        State::Starting | State::Running => wait_for_job(&host, &label, false),
                        _ => Ok(initial),
                    };
                    (host, label, result)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| handle.join().expect("vm wait thread panicked"))
            .collect()
    });

    let artifacts_dir = match &options.artifacts_dir {
        Some(path) => resolve_output_path(&root, path),
        None => root
            .join("build/vm-reports")
            .join(format!("status-{}", short_sha(&commit_sha))),
    };
    fs::create_dir_all(&artifacts_dir).map_err(|error| {
        fail(format!(
            "cannot create {}: {error}",
            artifacts_dir.display()
        ))
    })?;

    let mut report_paths = Vec::new();
    for (host, label, result) in completed {
        let final_report = result?;
        ensure_finished_ok(&host, &label, &final_report)?;
        let local_report = artifacts_dir.join(format!(
            "{}-sample-gate.json",
            sanitize_label_fragment(&host)
        ));
        let summary = fetch_path(&host, &label, "artifacts/sample-gate.json", &local_report)?;
        println!(
            "vm status-refresh: fetched {} ({} bytes) from {host}",
            local_report.display(),
            summary.byte_count
        );
        report_paths.push(local_report);
    }

    if options.no_pack {
        println!(
            "vm status-refresh: collected {} host report(s) in {} (--no-pack)",
            report_paths.len(),
            artifacts_dir.display()
        );
        return Ok(());
    }

    let out_path = resolve_output_path(&root, &options.out_path);
    let mut pack_args = vec![
        "--out".to_owned(),
        out_path.display().to_string(),
        "--profile".to_owned(),
        options.profile.clone(),
    ];
    for report_path in &report_paths {
        pack_args.push("--sample-gate".to_owned());
        pack_args.push(report_path.display().to_string());
    }
    if let Some(release_url) = &options.release_url {
        pack_args.push("--release-url".to_owned());
        pack_args.push(release_url.clone());
    }
    if options.repo_checks_passed {
        pack_args.push("--repo-checks-passed".to_owned());
    }
    if options.allow_dirty {
        pack_args.push("--allow-dirty".to_owned());
    }
    status::run(&pack_args)?;
    println!(
        "vm status-refresh: updated {}. Commit and merge to main to publish via .github/workflows/pages.yml.",
        out_path.display()
    );
    Ok(())
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct BenchRefreshOptions {
    pub(super) host: String,
    pub(super) data_file: String,
    pub(super) commit_rev: String,
    pub(super) runs: Option<u64>,
    pub(super) runtime_runs: Option<u64>,
    pub(super) only: Option<String>,
    pub(super) skip_pillars: bool,
    pub(super) build_rust_lexer: bool,
    pub(super) skip_rust_lexer: bool,
    pub(super) skip_build: bool,
    pub(super) build_wall_s: Option<String>,
    pub(super) artifacts_dir: Option<PathBuf>,
    pub(super) label: Option<String>,
    pub(super) remote_repo: Option<String>,
    pub(super) no_validate: bool,
    pub(super) no_follow: bool,
}

pub(super) fn parse_bench_refresh_args(
    args: &[String],
) -> Result<Option<BenchRefreshOptions>, String> {
    let mut host = None;
    let mut data_file = None;
    let mut commit_rev = "origin/main".to_owned();
    let mut runs = None;
    let mut runtime_runs = None;
    let mut only = None;
    let mut skip_pillars = false;
    let mut explicit_build_rust_lexer = None;
    let mut skip_rust_lexer = false;
    let mut skip_build = false;
    let mut build_wall_s = None;
    let mut artifacts_dir = None;
    let mut label = None;
    let mut remote_repo = None;
    let mut no_validate = false;
    let mut no_follow = false;

    let mut argument_index = 0;
    while argument_index < args.len() {
        let flag = args[argument_index].as_str();
        let next_value = |index: &mut usize, name: &str| -> Result<String, String> {
            *index += 1;
            args.get(*index)
                .cloned()
                .ok_or_else(|| format!("{name} requires a value"))
        };
        match flag {
            "-h" | "--help" => return Ok(None),
            "--host" => host = Some(next_value(&mut argument_index, flag)?),
            "--data-file" => data_file = Some(next_value(&mut argument_index, flag)?),
            "--commit" => commit_rev = next_value(&mut argument_index, flag)?,
            "--runs" => {
                let raw = next_value(&mut argument_index, flag)?;
                runs = Some(
                    raw.parse::<u64>()
                        .ok()
                        .filter(|value| (1..=15).contains(value))
                        .ok_or_else(|| format!("invalid --runs `{raw}` (expected 1..=15)"))?,
                );
            }
            "--runtime-runs" => {
                let raw = next_value(&mut argument_index, flag)?;
                runtime_runs = Some(
                    raw.parse::<u64>()
                        .ok()
                        .filter(|value| (1..=15).contains(value))
                        .ok_or_else(|| {
                            format!("invalid --runtime-runs `{raw}` (expected 1..=15)")
                        })?,
                );
            }
            "--only" => only = Some(next_value(&mut argument_index, flag)?),
            "--skip-pillars" => skip_pillars = true,
            "--build-rust-lexer" => explicit_build_rust_lexer = Some(true),
            "--skip-rust-lexer" => skip_rust_lexer = true,
            "--skip-build" => skip_build = true,
            "--build-wall-s" => build_wall_s = Some(next_value(&mut argument_index, flag)?),
            "--artifacts" => {
                artifacts_dir = Some(PathBuf::from(next_value(&mut argument_index, flag)?))
            }
            "--label" => label = Some(next_value(&mut argument_index, flag)?),
            "--repo" => remote_repo = Some(next_value(&mut argument_index, flag)?),
            "--no-validate" => no_validate = true,
            "--no-follow" => no_follow = true,
            other => return Err(format!("unknown option `{other}`\n\n{BENCH_REFRESH_USAGE}")),
        }
        argument_index += 1;
    }

    let host = host.ok_or_else(|| format!("--host is required\n\n{BENCH_REFRESH_USAGE}"))?;
    let data_file =
        data_file.ok_or_else(|| format!("--data-file is required\n\n{BENCH_REFRESH_USAGE}"))?;
    validate_relative_path(&data_file)?;
    if skip_build && build_wall_s.is_none() {
        return Err("--skip-build requires --build-wall-s <sec>".to_owned());
    }
    let build_rust_lexer = if skip_rust_lexer {
        false
    } else {
        explicit_build_rust_lexer.unwrap_or(true)
    };
    Ok(Some(BenchRefreshOptions {
        host,
        data_file,
        commit_rev,
        runs,
        runtime_runs,
        only,
        skip_pillars,
        build_rust_lexer,
        skip_rust_lexer,
        skip_build,
        build_wall_s,
        artifacts_dir,
        label,
        remote_repo,
        no_validate,
        no_follow,
    }))
}

pub(super) fn bench_refresh_job_script(commit_sha: &str, options: &BenchRefreshOptions) -> String {
    let mut script = remote_workspace_prelude(options.remote_repo.as_deref());
    let mut bench_args = vec![
        "mbx".to_owned(),
        "xtask".to_owned(),
        "bench".to_owned(),
        "all".to_owned(),
        "--out-dir".to_owned(),
        "\"$artifacts/bench-out\"".to_owned(),
        "--data-file".to_owned(),
        sh_quote(&options.data_file),
        "--build-wall-s".to_owned(),
        "\"$build_wall_s\"".to_owned(),
    ];
    if let Some(runs) = options.runs {
        bench_args.push("--runs".to_owned());
        bench_args.push(runs.to_string());
    }
    if let Some(runtime_runs) = options.runtime_runs {
        bench_args.push("--runtime-runs".to_owned());
        bench_args.push(runtime_runs.to_string());
    }
    if let Some(only) = &options.only {
        bench_args.push("--only".to_owned());
        bench_args.push(sh_quote(only));
    }
    if options.skip_pillars {
        bench_args.push("--skip-pillars".to_owned());
    }
    if options.build_rust_lexer {
        bench_args.push("--build-rust-lexer".to_owned());
    }
    if options.skip_rust_lexer {
        bench_args.push("--skip-rust-lexer".to_owned());
    }
    let bench_command = bench_args.join(" ");

    let build_step = if options.skip_build {
        format!(
            "build_wall_s={}\n",
            sh_quote(options.build_wall_s.as_deref().unwrap_or("0"))
        )
    } else if let Some(explicit_wall) = &options.build_wall_s {
        format!(
            "mbx build --release --locked -p omega </dev/null\nbuild_wall_s={}\n",
            sh_quote(explicit_wall)
        )
    } else {
        r#"build_start=$(date +%s)
mbx build --release --locked -p omega </dev/null
build_end=$(date +%s)
build_wall_s=$((build_end - build_start))
"#
        .to_owned()
    };

    script.push_str(&format!(
        r#"commit_sha={commit_quoted}
data_file={data_file_quoted}
ensure_commit "$commit_sha" ''
prepare_worktree orchestrator "$commit_sha"
worktree_dir="$HOME/omega-agent/worktrees/orchestrator"

cd "$worktree_dir"
{build_step}{bench_command} </dev/null
cp "$worktree_dir/$data_file" "$artifacts/host.json"
"#,
        commit_quoted = sh_quote(commit_sha),
        data_file_quoted = sh_quote(&options.data_file),
    ));
    script
}

pub(super) fn run_bench_refresh(args: &[String]) -> Result<(), u8> {
    let Some(options) = parse_bench_refresh_args(args).map_err(fail)? else {
        println!("{BENCH_REFRESH_USAGE}");
        return Ok(());
    };
    let root = repo_root()?;
    let local_data_file = root.join(&options.data_file);
    if !local_data_file.is_file() {
        return Err(fail(format!(
            "data file {} does not exist in local checkout",
            local_data_file.display()
        )));
    }
    let commit_sha = resolve_local_commit(&root, &options.commit_rev).map_err(fail)?;
    let label = options
        .label
        .clone()
        .unwrap_or_else(|| format!("bench-{}", short_sha(&commit_sha)));
    validate_label(&label).map_err(fail)?;

    let script = bench_refresh_job_script(&commit_sha, &options);
    let report = start_job_script(&options.host, &label, &script)?;
    if options.no_follow {
        return report_start_result(&options.host, &label, &report);
    }
    let final_report = finish_or_follow(&options.host, &label, report)?;
    ensure_finished_ok(&options.host, &label, &final_report)?;

    let fetched_host = fetch_path(
        &options.host,
        &label,
        "artifacts/host.json",
        &local_data_file,
    )?;
    println!(
        "vm bench-refresh: updated {} ({} bytes) from {}",
        local_data_file.display(),
        fetched_host.byte_count,
        options.host
    );

    let artifacts_dir = match &options.artifacts_dir {
        Some(path) => resolve_output_path(&root, path),
        None => root.join("build/vm-reports").join(format!(
            "bench-{}-{}",
            sanitize_label_fragment(&options.host),
            short_sha(&commit_sha)
        )),
    };
    let raw_out = artifacts_dir.join("bench-out");
    let raw_summary = fetch_path(&options.host, &label, "artifacts/bench-out", &raw_out)?;
    println!(
        "vm bench-refresh: saved {} raw file(s) ({} bytes) in {}",
        raw_summary.file_count,
        raw_summary.byte_count,
        raw_out.display()
    );

    if !options.no_validate {
        bench::run(&["validate".to_owned()])?;
    }
    println!(
        "vm bench-refresh: commit and merge {} to main to publish via .github/workflows/pages.yml.",
        options.data_file
    );
    Ok(())
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct QualifyOptions {
    pub(super) host: String,
    pub(super) target: Option<String>,
    pub(super) samples: String,
    pub(super) commit_rev: String,
    pub(super) run_wasm_suite: bool,
    pub(super) full_evidence: bool,
    pub(super) out_dir: Option<PathBuf>,
    pub(super) label: Option<String>,
    pub(super) remote_repo: Option<String>,
    pub(super) no_follow: bool,
}

pub(super) fn default_wasm_samples(target: &str) -> &'static str {
    if target == "wasm32_wasi" {
        DEFAULT_WASM32_WASI_SAMPLES
    } else {
        DEFAULT_WASM_OTHER_SAMPLES
    }
}

pub(super) fn parse_qualify_args(args: &[String]) -> Result<Option<QualifyOptions>, String> {
    let mut host = None;
    let mut target = None;
    let mut samples_arg = None;
    let mut commit_rev = "origin/main".to_owned();
    let mut explicit_wasm_suite = None;
    let mut full_evidence = false;
    let mut out_dir = None;
    let mut label = None;
    let mut remote_repo = None;
    let mut no_follow = false;

    let mut argument_index = 0;
    while argument_index < args.len() {
        let flag = args[argument_index].as_str();
        let next_value = |index: &mut usize, name: &str| -> Result<String, String> {
            *index += 1;
            args.get(*index)
                .cloned()
                .ok_or_else(|| format!("{name} requires a value"))
        };
        match flag {
            "-h" | "--help" => return Ok(None),
            "--host" => host = Some(next_value(&mut argument_index, flag)?),
            "--target" => target = Some(next_value(&mut argument_index, flag)?),
            "--samples" => samples_arg = Some(next_value(&mut argument_index, flag)?),
            "--commit" => commit_rev = next_value(&mut argument_index, flag)?,
            "--wasm-suite" => explicit_wasm_suite = Some(true),
            "--skip-wasm-suite" => explicit_wasm_suite = Some(false),
            "--full-evidence" => full_evidence = true,
            "--out" => out_dir = Some(PathBuf::from(next_value(&mut argument_index, flag)?)),
            "--label" => label = Some(next_value(&mut argument_index, flag)?),
            "--repo" => remote_repo = Some(next_value(&mut argument_index, flag)?),
            "--no-follow" => no_follow = true,
            other => return Err(format!("unknown option `{other}`\n\n{QUALIFY_USAGE}")),
        }
        argument_index += 1;
    }

    let is_wasm = target.as_deref().is_some_and(samples::is_wasm_target);
    let host = match host {
        Some(value) => value,
        None if is_wasm => DEFAULT_WASM_HOST.to_owned(),
        None => {
            return Err(format!(
                "--host is required unless --target is a Wasm target\n\n{QUALIFY_USAGE}"
            ));
        }
    };
    let samples = match samples_arg {
        Some(value) => value,
        None if is_wasm => default_wasm_samples(target.as_deref().unwrap_or("")).to_owned(),
        None => {
            return Err(format!(
                "--samples is required for non-Wasm qualification\n\n{QUALIFY_USAGE}"
            ));
        }
    };
    let run_wasm_suite = explicit_wasm_suite.unwrap_or(is_wasm);
    Ok(Some(QualifyOptions {
        host,
        target,
        samples,
        commit_rev,
        run_wasm_suite,
        full_evidence,
        out_dir,
        label,
        remote_repo,
        no_follow,
    }))
}

pub(super) fn qualify_job_script(commit_sha: &str, options: &QualifyOptions) -> String {
    let mut script = remote_workspace_prelude(options.remote_repo.as_deref());
    let is_wasm = options
        .target
        .as_deref()
        .is_some_and(samples::is_wasm_target);
    let wasm_check = if is_wasm || options.run_wasm_suite {
        r#"if [ -n "${OMEGA_WASMTIME_BIN:-}" ]; then
  "$OMEGA_WASMTIME_BIN" --version
elif command -v wasmtime >/dev/null 2>&1; then
  wasmtime --version
elif [ -x /usr/local/bin/wasmtime ]; then
  /usr/local/bin/wasmtime --version
else
  echo "vm qualify: wasmtime not installed on VM" >&2
  exit 1
fi
"#
    } else {
        ""
    };
    let wasm_suite_step = if options.run_wasm_suite {
        "mbx test -p omega --test wasm_compare_tests </dev/null\n"
    } else {
        ""
    };
    let target_flag = match &options.target {
        Some(target) => format!(" --target {}", sh_quote(target)),
        None => String::new(),
    };

    script.push_str(&format!(
        r#"commit_sha={commit_quoted}
ensure_commit "$commit_sha" ''
prepare_worktree orchestrator "$commit_sha"
worktree_dir="$HOME/omega-agent/worktrees/orchestrator"

cd "$worktree_dir"
{wasm_check}{wasm_suite_step}mbx xtask qualify{target_flag} --samples {samples_quoted} --output "$artifacts/qualify" </dev/null
"#,
        commit_quoted = sh_quote(commit_sha),
        samples_quoted = sh_quote(&options.samples),
    ));
    script
}

pub(super) fn run_qualify(args: &[String]) -> Result<(), u8> {
    let Some(options) = parse_qualify_args(args).map_err(fail)? else {
        println!("{QUALIFY_USAGE}");
        return Ok(());
    };
    let root = repo_root()?;
    let commit_sha = resolve_local_commit(&root, &options.commit_rev).map_err(fail)?;
    let target_tag = options.target.as_deref().unwrap_or(&options.host);
    let label = options.label.clone().unwrap_or_else(|| {
        format!(
            "qualify-{}-{}",
            sanitize_label_fragment(target_tag),
            short_sha(&commit_sha)
        )
    });
    validate_label(&label).map_err(fail)?;

    let script = qualify_job_script(&commit_sha, &options);
    let report = start_job_script(&options.host, &label, &script)?;
    if options.no_follow {
        return report_start_result(&options.host, &label, &report);
    }
    let final_report = finish_or_follow(&options.host, &label, report)?;
    let job_outcome = ensure_finished_ok(&options.host, &label, &final_report);

    let out_dir = match &options.out_dir {
        Some(path) => resolve_output_path(&root, path),
        None => root.join("build/vm-reports").join(&label),
    };
    fs::create_dir_all(&out_dir)
        .map_err(|error| fail(format!("cannot create {}: {error}", out_dir.display())))?;

    if options.full_evidence {
        let fetched = fetch_path(&options.host, &label, "artifacts/qualify", &out_dir)?;
        println!(
            "vm qualify: fetched {} file(s) ({} bytes) into {}",
            fetched.file_count,
            fetched.byte_count,
            out_dir.display()
        );
    } else {
        for name in ["summary.json", "sample-rows.json", "request.json"] {
            let remote_rel = format!("artifacts/qualify/{name}");
            let local_file = out_dir.join(name);
            let _ = fetch_path(&options.host, &label, &remote_rel, &local_file);
        }
        println!(
            "vm qualify: saved qualification JSONs in {}",
            out_dir.display()
        );
    }
    let summary_path = out_dir.join("summary.json");
    if let Ok(summary_text) = fs::read_to_string(&summary_path) {
        println!("\n{summary_text}");
    }
    job_outcome
}

fn report_start_result(host: &str, label: &str, report: &Report) -> Result<(), u8> {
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

fn finish_or_follow(host: &str, label: &str, initial: Report) -> Result<Report, u8> {
    match initial.state() {
        State::Starting | State::Running => wait_for_job(host, label, true),
        _ => Ok(initial),
    }
}

fn ensure_finished_ok(host: &str, label: &str, report: &Report) -> Result<(), u8> {
    match report.state() {
        State::Finished(0) => Ok(()),
        State::Finished(code) => {
            eprintln!("vm: {host} {label} failed with exit {code}");
            Err(exit_code(code))
        }
        State::Refused => Err(75),
        State::Lost | State::Starting | State::Running => {
            eprintln!("vm: {host} {label} did not finish cleanly");
            Err(1)
        }
    }
}
