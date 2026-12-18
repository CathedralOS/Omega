/*
Session model-audit provenance from local agent transcripts (`cargo xtask provenance`).

We emit the single-line commit and pull-request trailer required by `check-rules`:
`Agent: <name> | Model: <model> | Effort: <effort> | Tokens: <in> in (<cached> cached), <out> out | Steps: <N> | Time: <duration> | Steers: <N>`

How we locate and aggregate a session:
  1. Windowing: by default we restrict counts to this worktree's persisted work
     interval (`work_interval::since_epoch`), not the latest remote-main commit,
     so checkpoints, rebases, and peer fetches cannot shift the window. Only
     explicit `--full-session` includes earlier activity.
  2. Harness selection: we check process environment variables first
     (`ANTIGRAVITY_CONVERSATION_ID` / `ANTIGRAVITY_AGENT`, `CLAUDECODE` /
     `CLAUDE_CODE_ENTRYPOINT`, `CODEX_THREAD_ID` / `CODEX_SANDBOX` / `CODEX_CI`)
     so concurrent sessions across harnesses never collide. From a standalone
     shell we fall back to the newest transcript across
     `~/.gemini/antigravity/brain`, `~/.claude/projects`, and `~/.codex/sessions`.
  3. Parsing:
     - Antigravity (`transcript.jsonl`): `<USER_SETTINGS_CHANGE>` blocks on
       `USER_INPUT` steps record `setting \`Model Selection\` from <old> to <model> (<effort>).`
       We scan only `type == "USER_INPUT"` so tool outputs (`GENERIC`) quoting
       earlier transcript lines never overwrite a newer model or effort change.
     - Claude Code (`*.jsonl` + `~/.claude/settings.json`): `api-request`
       entries record `params.model` and `params.output_config.effort`,
       `attachment` entries with `type == "model"` record `identity.modelId`,
       `assistant` messages record `message.model` and per-turn token usage
       (deduplicated by response ID because Claude Code writes one record per
       content block), and `CLAUDE_EFFORT` / `~/.claude/settings.json` supply
       the fallback effort.
     - Codex (`~/.codex/sessions/YYYY/MM/DD/rollout-*.jsonl`): `turn_context`
       entries record `payload.model` and `payload.effort` (or
       `payload.collaboration_mode.settings.reasoning_effort`), while
       `event_msg` entries with `payload.type == "token_count"` record per-step
       `last_token_usage`.
*/

/*
Why we read transcripts directly instead of trusting agent self-reports:
An LLM inside a coding harness frequently does not know which model ID or
reasoning-effort setting the host UI selected on its behalf, and manual CLI
overrides (`--model`, `--effort`) rot whenever the user switches models mid-run.
*/

/*
Scope boundary: fail closed rather than misattributing another agent's work.
Codex's `CODEX_THREAD_ID` selects its exact transcript (both filename suffix
and `session_meta.payload.id`), and Claude Code selects the transcript with an
in-flight `provenance` tool call for this checkout; missing or ambiguous
matches refuse with exit code 2. `--allow-unavailable` emits explicit
`unavailable` fields when an active Codex thread has no readable transcript; it
never selects another session or overrides a valid transcript.
*/

use std::fs;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use serde_json::Value;

use crate::repo_root;
use transcript::{Format, Transcript};

mod transcript;

#[derive(Debug, Default)]
struct SessionMetrics {
    agent: String,
    model: String,
    effort: String,
    input_tokens: u64,  // Total input tokens, including `cached_tokens`.
    cached_tokens: u64, // Subset of `input_tokens` served from prompt cache.
    output_tokens: u64,
    steps: u64,
    active_seconds: u64, // Sum of inter-step gaps capped at 300s to exclude idle pauses.
    steers: u64,         // User messages after the initial task prompt in the window.
}

fn home_dir() -> Option<PathBuf> {
    std::env::var_os("USERPROFILE")
        .or_else(|| std::env::var_os("HOME"))
        .map(PathBuf::from)
}

fn format_tokens(count: u64) -> String {
    if count >= 1_000_000 {
        format!("{:.2}M", count as f64 / 1_000_000.0)
    } else if count >= 1_000 {
        format!("{:.1}k", count as f64 / 1_000.0)
    } else {
        count.to_string()
    }
}

fn format_duration(seconds: u64) -> String {
    let mins = seconds / 60;
    let secs = seconds % 60;
    if mins >= 60 {
        let hours = mins / 60;
        let rem_mins = mins % 60;
        format!("{hours}h{rem_mins:02}m")
    } else if mins > 0 {
        format!("{mins}m{secs:02}s")
    } else {
        format!("{}s", secs.max(1))
    }
}

fn parse_iso_epoch(ts: &str) -> Option<i64> {
    if ts.len() < 19 {
        return None;
    }
    let year: i64 = ts.get(0..4)?.parse().ok()?;
    let month: i64 = ts.get(5..7)?.parse().ok()?;
    let day: i64 = ts.get(8..10)?.parse().ok()?;
    let hour: i64 = ts.get(11..13)?.parse().ok()?;
    let min: i64 = ts.get(14..16)?.parse().ok()?;
    let sec: i64 = ts.get(17..19)?.parse().ok()?;

    // Howard Hinnant's civil-to-days formula (March-based year) so we parse
    // ISO-8601 timestamps directly without a calendar crate.
    let y = year - if month <= 2 { 1 } else { 0 };
    let era = if y >= 0 { y } else { y - 399 } / 400;
    let yoe = y - era * 400;
    let m = month + if month > 2 { -3 } else { 9 };
    let doy = (153 * m + 2) / 5 + day - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days = era * 146097 + doe - 719468;
    let mut epoch = days * 86400 + hour * 3600 + min * 60 + sec;

    let tail = &ts[19..];
    if let Some(pos) = tail.rfind(['+', '-'])
        && pos > 0
        && let Some(off) = tail.get(pos..)
        && off.len() >= 6
    {
        let sign = if off.starts_with('+') { 1i64 } else { -1i64 };
        let oh: i64 = off.get(1..3).and_then(|s| s.parse().ok()).unwrap_or(0);
        let om: i64 = off.get(4..6).and_then(|s| s.parse().ok()).unwrap_or(0);
        epoch -= sign * (oh * 3600 + om * 60);
    }
    Some(epoch)
}

fn find_latest_antigravity_transcript(home: &Path) -> Option<(PathBuf, SystemTime)> {
    let brain = home.join(".gemini/antigravity/brain");
    let mut newest_user: Option<(PathBuf, SystemTime)> = None;
    let mut newest_any: Option<(PathBuf, SystemTime)> = None;
    for entry in fs::read_dir(brain).ok()?.flatten() {
        let candidate = entry.path().join(".system_generated/logs/transcript.jsonl");
        if let Ok(meta) = fs::metadata(&candidate)
            && let Ok(modified) = meta.modified()
        {
            if newest_any.as_ref().is_none_or(|(_, t)| modified > *t) {
                newest_any = Some((candidate.clone(), modified));
            }
            if let Ok(head) = fs::read_to_string(&candidate)
                && head
                    .lines()
                    .next()
                    .is_some_and(|l| l.contains("\"USER_INPUT\""))
                && newest_user.as_ref().is_none_or(|(_, t)| modified > *t)
            {
                newest_user = Some((candidate, modified));
            }
        }
    }
    newest_user.or(newest_any)
}

/// Newest main Claude Code conversation, for a standalone shell that no
/// harness identifies.
fn find_latest_claude_transcript(home: &Path) -> Option<(PathBuf, SystemTime)> {
    let projects = home.join(".claude/projects");
    let mut newest: Option<(PathBuf, SystemTime)> = None;
    for dir in fs::read_dir(projects).ok()?.flatten() {
        let Ok(entries) = fs::read_dir(dir.path()) else {
            continue;
        };
        for file in entries.flatten() {
            let path = file.path();
            if path.extension().and_then(|e| e.to_str()) == Some("jsonl")
                && let Ok(meta) = fs::metadata(&path)
                && let Ok(modified) = meta.modified()
                && newest.as_ref().is_none_or(|(_, t)| modified > *t)
            {
                newest = Some((path, modified));
            }
        }
    }
    newest
}

/// Claude Code keeps a session's main conversation at
/// `projects/<project>/<session>.jsonl` and every subagent or workflow agent it
/// starts below `projects/<project>/<session>/` (for example
/// `subagents/agent-<id>.jsonl`). All of them share one `CLAUDE_CODE_SESSION_ID`
/// and one process environment, so the environment cannot say which of them
/// ran this command. Without a session ID, only transcripts written in the
/// last hour can hold a command that is running now.
fn claude_candidate_transcripts(home: &Path, session_id: Option<&str>) -> Vec<PathBuf> {
    let projects = home.join(".claude/projects");
    let recent = SystemTime::now()
        .checked_sub(std::time::Duration::from_secs(3600))
        .unwrap_or(SystemTime::UNIX_EPOCH);
    let mut found = Vec::new();
    let mut stack = Vec::new();
    for project in fs::read_dir(&projects).into_iter().flatten().flatten() {
        let project = project.path();
        match session_id {
            Some(id) => {
                let main = project.join(format!("{id}.jsonl"));
                if main.is_file() {
                    found.push(main);
                }
                stack.push(project.join(id));
            }
            None => stack.push(project),
        }
    }
    while let Some(dir) = stack.pop() {
        for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("jsonl")
                && (session_id.is_some()
                    || fs::metadata(&path)
                        .and_then(|meta| meta.modified())
                        .is_ok_and(|modified| modified >= recent))
            {
                found.push(path);
            }
        }
    }
    found.sort();
    found
}

/// The command a Claude Code agent is running now, if it mentions
/// `provenance`. Claude Code writes each tool call to the agent's own
/// transcript before it runs the call and writes the result afterward, so the
/// transcript of the agent that invoked this tool is the one whose
/// `provenance` call has no result yet.
struct PendingCall {
    command: String,
    cwd: String,
}

fn claude_pending_provenance_call(path: &Path) -> Option<PendingCall> {
    let mut transcript = Transcript::open(path).ok()?;
    let mut pending: Option<(String, PendingCall)> = None;
    while let Some(val) = transcript.next_record().ok()? {
        let Some(blocks) = val["message"]["content"].as_array() else {
            continue;
        };
        for block in blocks {
            match (val["type"].as_str(), block["type"].as_str()) {
                (Some("assistant"), Some("tool_use")) => {
                    if let (Some(id), Some(command)) =
                        (block["id"].as_str(), block["input"]["command"].as_str())
                        && command.contains("provenance")
                    {
                        let call = PendingCall {
                            command: command.to_owned(),
                            cwd: val["cwd"].as_str().unwrap_or_default().to_owned(),
                        };
                        pending = Some((id.to_owned(), call));
                    }
                }
                (Some("user"), Some("tool_result"))
                    if pending
                        .as_ref()
                        .is_some_and(|(id, _)| block["tool_use_id"].as_str() == Some(id)) =>
                {
                    pending = None;
                }
                _ => {}
            }
        }
    }
    pending.map(|(_, call)| call)
}

/// The command's words with quotes removed but backslashes kept. POSIX
/// splitting treats `\` as an escape and turns a Windows path such as
/// `C:\Omega\.agents\worktree\worker-3`, written in a PowerShell or cmd call,
/// into `C:Omega.agentsworktreeworker-3`.
fn literal_words(command: &str) -> impl Iterator<Item = &str> {
    let mut quote = None;
    command
        .split(move |character: char| match quote {
            Some(open) if character == open => {
                quote = None;
                false
            }
            None if character == '"' || character == '\'' => {
                quote = Some(character);
                false
            }
            None => character.is_whitespace(),
            Some(_) => false,
        })
        .map(|word| word.trim_matches(|character| character == '"' || character == '\''))
        .filter(|word| !word.is_empty())
}

/// Pick the transcript of the agent running this command: the coordinator's
/// own conversation, or the subagent's when a subagent runs it. Several agents
/// running `provenance` at once are told apart by the checkout each one names.
/// Refuse rather than audit another agent's work.
fn select_claude_transcript(home: &Path, root: &Path) -> Result<PathBuf, String> {
    let session_id = std::env::var("CLAUDE_CODE_SESSION_ID")
        .ok()
        .filter(|id| !id.is_empty());
    let mut running: Vec<(PathBuf, PendingCall)> =
        claude_candidate_transcripts(home, session_id.as_deref())
            .into_iter()
            .filter_map(|path| claude_pending_provenance_call(&path).map(|call| (path, call)))
            .collect();
    if running.len() > 1 {
        let root_text = root.to_string_lossy();
        // Windows `canonicalize` adds a `\\?\` prefix the invocation directory
        // lacks, so compare a resolved path only with the resolved root.
        let canonical_root = root.canonicalize().ok();
        running.retain(|(_, call)| {
            let in_checkout = |path: &Path| {
                path.is_absolute()
                    && (path.starts_with(root)
                        || canonical_root.as_deref().is_some_and(|canonical_root| {
                            path.canonicalize()
                                .is_ok_and(|path| path.starts_with(canonical_root))
                        }))
            };
            call.command.contains(root_text.as_ref())
                || in_checkout(Path::new(&call.cwd))
                || shlex::split(&call.command)
                    .is_some_and(|words| words.iter().any(|word| in_checkout(Path::new(word))))
                || literal_words(&call.command).any(|word| in_checkout(Path::new(word)))
        });
    }
    let session = session_id
        .map(|id| format!("session {id}"))
        .unwrap_or_else(|| "any recent session".to_owned());
    match running.len() {
        1 => Ok(running.remove(0).0),
        0 => Err(format!(
            "no Claude Code transcript in {session} shows this `provenance` command running; pass --transcript <your transcript .jsonl> (a subagent's is under ~/.claude/projects/<project>/<session>/subagents/)"
        )),
        _ => Err(format!(
            "several Claude Code transcripts in {session} are running `provenance` in {}; pass --transcript <your transcript .jsonl>: {}",
            root.display(),
            running
                .iter()
                .map(|(path, _)| path.display().to_string())
                .collect::<Vec<_>>()
                .join(", ")
        )),
    }
}

/// Whether a Claude Code `user` record is a message a person typed, so it can
/// count as a steer. Claude Code writes many other things as `user` records:
/// - tool results (content blocks of type `tool_result`);
/// - a subagent's prompt and everything else in a subagent's or workflow
///   agent's transcript (`isSidechain: true`), which no person typed;
/// - harness-injected turns: task and background-job notifications, peer and
///   coordinator messages and scheduled check-ins carry an `origin` whose
///   `kind` is not `human` or a `promptSource` of `system`;
/// - meta, synthetic and compaction-summary records (`isMeta`,
///   `isSynthetic`, `isCompactSummary`, `isVisibleInTranscriptOnly`);
/// - harness text wrapped in its own tags (`<system-reminder>`,
///   `<task-notification>`, `<local-command-...>`, `<bash-stdout>`,
///   `<bash-stderr>`) and interrupt markers (`[Request interrupted ...`).
///
/// Everything else in the main transcript is a person's message.
fn claude_human_message(transcript_entry: &Value) -> bool {
    if transcript_entry["type"].as_str() != Some("user")
        || [
            "isSidechain",
            "isMeta",
            "isSynthetic",
            "isCompactSummary",
            "isVisibleInTranscriptOnly",
        ]
        .iter()
        .any(|flag| transcript_entry[*flag].as_bool() == Some(true))
        || transcript_entry["origin"]["kind"]
            .as_str()
            .is_some_and(|kind| kind != "human")
        || transcript_entry["promptSource"].as_str() == Some("system")
    {
        return false;
    }
    let content = &transcript_entry["message"]["content"];
    let text = match content {
        Value::String(text) => text.as_str(),
        Value::Array(blocks) => {
            if blocks
                .iter()
                .any(|block| block["type"].as_str() == Some("tool_result"))
            {
                return false;
            }
            let Some(text) = blocks.iter().find_map(|block| {
                (block["type"].as_str() == Some("text"))
                    .then(|| block["text"].as_str())
                    .flatten()
            }) else {
                return false;
            };
            text
        }
        _ => return false,
    };
    let text = text.trim_start();
    !text.is_empty()
        && ![
            "<system-reminder>",
            "<task-notification>",
            "<local-command-",
            "<bash-stdout>",
            "<bash-stderr>",
            "[Request interrupted",
        ]
        .iter()
        .any(|tag| text.starts_with(tag))
}

fn codex_filename_matches(path: &Path, thread_id: &str) -> bool {
    path.file_stem()
        .and_then(|name| name.to_str())
        .and_then(|name| name.strip_suffix(thread_id))
        .is_some_and(|prefix| prefix.ends_with('-'))
}

fn codex_header_matches(path: &Path, thread_id: &str) -> bool {
    let Ok(file) = fs::File::open(path) else {
        return false;
    };
    let Some(Ok(header)) = BufReader::new(file).lines().next() else {
        return false;
    };
    let Ok(header) = serde_json::from_str::<Value>(&header) else {
        return false;
    };
    header["type"].as_str() == Some("session_meta")
        && header["payload"]["id"].as_str() == Some(thread_id)
}

fn find_codex_transcript(home: &Path, thread_id: Option<&str>) -> Option<(PathBuf, SystemTime)> {
    let sessions = home.join(".codex/sessions");
    let mut newest: Option<(PathBuf, SystemTime)> = None;
    let mut stack = vec![sessions];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = fs::read_dir(dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let Ok(kind) = entry.file_type() else {
                continue;
            };
            if kind.is_dir() || (kind.is_symlink() && entry.path().is_dir()) {
                stack.push(entry.path());
                continue;
            }
            let name = entry.file_name();
            let name = Path::new(&name);
            if name.extension().and_then(|ext| ext.to_str()) != Some("jsonl")
                || thread_id.is_some_and(|id| !codex_filename_matches(name, id))
            {
                continue;
            }
            let path = entry.path();
            if thread_id.is_none_or(|id| codex_header_matches(&path, id))
                && let Ok(modified) = fs::metadata(&path).and_then(|meta| meta.modified())
                && newest.as_ref().is_none_or(|(_, t)| modified > *t)
            {
                newest = Some((path, modified));
            }
        }
    }
    newest
}

fn normalize_antigravity_model(raw: &str) -> (String, String) {
    let mut effort = "high".to_owned();
    let mut base = raw.trim().to_owned();
    if let Some((prefix, rest)) = base.rsplit_once('(')
        && let Some(level) = rest.strip_suffix(')')
    {
        effort = level.trim().to_ascii_lowercase();
        base = prefix.trim().to_owned();
    }
    (base, effort)
}

fn extract_antigravity_settings_model(content: &str) -> Option<(String, String)> {
    let mut result = None;
    let mut rest = content;
    while let Some(start) = rest.find("<USER_SETTINGS_CHANGE>") {
        let after_start = &rest[start + "<USER_SETTINGS_CHANGE>".len()..];
        let Some(end) = after_start.find("</USER_SETTINGS_CHANGE>") else {
            break;
        };
        let block = &after_start[..end];
        if let Some(idx) = block.find("setting `Model Selection` from ") {
            let after_from = &block[idx + "setting `Model Selection` from ".len()..];
            if let Some(to_idx) = after_from.find(" to ") {
                let after_to = &after_from[to_idx + 4..];
                if let Some(period) = after_to.find('.') {
                    result = Some(normalize_antigravity_model(&after_to[..period]));
                }
            }
        }
        rest = &after_start[end + "</USER_SETTINGS_CHANGE>".len()..];
    }
    result
}

fn parse_antigravity_transcript(path: &Path, since_epoch: Option<i64>) -> Option<SessionMetrics> {
    let mut transcript = Transcript::open(path).ok()?;
    let mut metrics = SessionMetrics {
        agent: "Antigravity".to_owned(),
        model: String::new(),
        effort: "high".to_owned(),
        ..SessionMetrics::default()
    };

    let mut window_user_inputs = 0u64;
    let mut prev_ts: Option<i64> = None;

    while let Some(val) = transcript.next_record().ok()? {
        if val["type"].as_str() == Some("USER_INPUT")
            && let Some(text) = val["content"].as_str()
            && let Some((m, e)) = extract_antigravity_settings_model(text)
        {
            metrics.model = m;
            metrics.effort = e;
        }

        let step_ts = val["created_at"].as_str().and_then(parse_iso_epoch);
        if since_epoch.is_some()
            && step_ts.is_none()
            && matches!(
                val["type"].as_str(),
                Some("PLANNER_RESPONSE" | "USER_INPUT")
            )
        {
            return None;
        }
        if let (Some(cutoff), Some(ts)) = (since_epoch, step_ts)
            && ts < cutoff
        {
            continue;
        }

        if let Some(ts) = step_ts {
            if let Some(prev) = prev_ts {
                let delta = (ts - prev).max(0) as u64;
                metrics.active_seconds += delta.min(300);
            }
            prev_ts = Some(ts);
        }

        match val["type"].as_str() {
            Some("USER_INPUT") => {
                window_user_inputs += 1;
            }
            Some("PLANNER_RESPONSE") => {
                metrics.steps += 1;
                let uncached = val["input_tokens"].as_u64().unwrap_or(0);
                let cached = val["cache_read_tokens"].as_u64().unwrap_or(0);
                let out = val["output_tokens"].as_u64().unwrap_or(0);
                metrics.input_tokens += uncached + cached;
                metrics.cached_tokens += cached;
                metrics.output_tokens += out;
            }
            _ => {}
        }
    }

    if transcript.format() != Some(Format::Antigravity)
        || (metrics.steps == 0 && since_epoch.is_some())
    {
        return None;
    }

    metrics.steers = window_user_inputs.saturating_sub(1);
    Some(metrics)
}

fn claude_settings_effort(home: Option<&Path>) -> Option<String> {
    let settings_path = home?.join(".claude/settings.json");
    let content = fs::read_to_string(settings_path).ok()?;
    let settings: Value = serde_json::from_str(&content).ok()?;
    settings["effortLevel"]
        .as_str()
        .map(|s| s.trim().to_ascii_lowercase())
}

fn parse_claude_transcript(
    path: &Path,
    home: Option<&Path>,
    since_epoch: Option<i64>,
) -> Option<SessionMetrics> {
    let mut transcript = Transcript::open(path).ok()?;
    // Claude Code exports the session's effort to its tools' environment;
    // `api-request` records, when present, still override it below.
    let default_effort = std::env::var("CLAUDE_EFFORT")
        .ok()
        .map(|effort| effort.trim().to_ascii_lowercase())
        .filter(|effort| !effort.is_empty())
        .or_else(|| claude_settings_effort(home))
        .unwrap_or_else(|| "high".to_owned());
    let mut metrics = SessionMetrics {
        agent: "Claude Code".to_owned(),
        model: String::new(),
        effort: default_effort,
        ..SessionMetrics::default()
    };
    let mut window_user_inputs = 0u64;
    let mut counted_responses = std::collections::HashSet::new();
    let mut prev_ts: Option<i64> = None;

    while let Some(val) = transcript.next_record().ok()? {
        if val["attachment"]["type"].as_str() == Some("model")
            && let Some(m) = val["attachment"]["identity"]["modelId"].as_str()
        {
            metrics.model = m.to_owned();
        }
        if val["type"].as_str() == Some("api-request") {
            if let Some(m) = val["params"]["model"].as_str() {
                metrics.model = m.to_owned();
            }
            if let Some(e) = val["params"]["output_config"]["effort"].as_str() {
                metrics.effort = e.trim().to_ascii_lowercase();
            }
        }

        let step_ts = val["timestamp"].as_str().and_then(parse_iso_epoch);
        if since_epoch.is_some()
            && step_ts.is_none()
            && matches!(val["type"].as_str(), Some("assistant" | "user"))
        {
            return None;
        }
        if let (Some(cutoff), Some(ts)) = (since_epoch, step_ts)
            && ts < cutoff
        {
            continue;
        }
        if let Some(ts) = step_ts {
            if let Some(prev) = prev_ts {
                let delta = (ts - prev).max(0) as u64;
                metrics.active_seconds += delta.min(300);
            }
            prev_ts = Some(ts);
        }
        if claude_human_message(&val) {
            window_user_inputs += 1;
        }
        if val["type"].as_str() == Some("assistant") {
            let msg = &val["message"];
            if let Some(m) = msg["model"].as_str() {
                metrics.model = m.to_owned();
            }
            // Claude Code writes one record per content block of a response
            // (thinking, text, each tool call), and every record repeats the
            // whole response's usage. Count each response once.
            let response = msg["id"].as_str().or_else(|| val["requestId"].as_str());
            if response.is_none_or(|id| counted_responses.insert(id.to_owned())) {
                let usage = &msg["usage"];
                let uncached = usage["input_tokens"].as_u64().unwrap_or(0)
                    + usage["cache_creation_input_tokens"].as_u64().unwrap_or(0);
                let cached = usage["cache_read_input_tokens"].as_u64().unwrap_or(0);
                let out = usage["output_tokens"].as_u64().unwrap_or(0);
                if uncached + cached + out > 0 {
                    metrics.steps += 1;
                    metrics.input_tokens += uncached + cached;
                    metrics.cached_tokens += cached;
                    metrics.output_tokens += out;
                }
            }
        }
    }

    if transcript.format() != Some(Format::Claude) || (metrics.steps == 0 && since_epoch.is_some())
    {
        return None;
    }

    // The first human message in the window gives the task; later ones steer.
    metrics.steers = window_user_inputs.saturating_sub(1);
    Some(metrics)
}

fn parse_codex_transcript(path: &Path, since_epoch: Option<i64>) -> Option<SessionMetrics> {
    let mut transcript = Transcript::open(path).ok()?;
    let mut metrics = SessionMetrics {
        agent: "Codex".to_owned(),
        model: String::new(),
        effort: "high".to_owned(),
        ..SessionMetrics::default()
    };
    let mut window_user_inputs = 0u64;
    let mut prev_ts: Option<i64> = None;

    while let Some(val) = transcript.next_record().ok()? {
        if val["type"].as_str() == Some("turn_context") {
            let payload = &val["payload"];
            if let Some(m) = payload["model"]
                .as_str()
                .or_else(|| payload["collaboration_mode"]["settings"]["model"].as_str())
            {
                metrics.model = m.to_owned();
            }
            if let Some(e) = payload["effort"]
                .as_str()
                .or_else(|| payload["collaboration_mode"]["settings"]["reasoning_effort"].as_str())
            {
                metrics.effort = e.trim().to_ascii_lowercase();
            }
        }

        let step_ts = val["timestamp"].as_str().and_then(parse_iso_epoch);
        if since_epoch.is_some()
            && step_ts.is_none()
            && val["type"].as_str() == Some("event_msg")
            && matches!(
                val["payload"]["type"].as_str(),
                Some("token_count" | "task_started" | "user_message")
            )
        {
            return None;
        }
        if let (Some(cutoff), Some(ts)) = (since_epoch, step_ts)
            && ts < cutoff
        {
            continue;
        }
        if let Some(ts) = step_ts {
            if let Some(prev) = prev_ts {
                let delta = (ts - prev).max(0) as u64;
                metrics.active_seconds += delta.min(300);
            }
            prev_ts = Some(ts);
        }

        if val["type"].as_str() == Some("event_msg") {
            let payload = &val["payload"];
            match payload["type"].as_str() {
                Some("task_started") | Some("user_message") => {
                    window_user_inputs += 1;
                }
                Some("token_count") => {
                    let usage = &payload["info"]["last_token_usage"];
                    let input = usage["input_tokens"].as_u64().unwrap_or(0);
                    let cached = usage["cached_input_tokens"].as_u64().unwrap_or(0);
                    let out = usage["output_tokens"].as_u64().unwrap_or(0);
                    if input + out > 0 {
                        metrics.steps += 1;
                        metrics.input_tokens += input;
                        metrics.cached_tokens += cached;
                        metrics.output_tokens += out;
                    }
                }
                _ => {}
            }
        }
    }

    if transcript.format() != Some(Format::Codex) || (metrics.steps == 0 && since_epoch.is_some()) {
        return None;
    }

    metrics.steers = window_user_inputs.saturating_sub(1);
    Some(metrics)
}

pub fn run(args: &[String]) -> Result<(), u8> {
    let mut agent_override: Option<String> = None;
    let mut model_override: Option<String> = None;
    let mut effort_override: Option<String> = None;
    let mut transcript_override: Option<PathBuf> = None;
    let mut full_session = false;
    let mut allow_unavailable = false;

    let mut argument_index = 0;
    while argument_index < args.len() {
        match args[argument_index].as_str() {
            "--agent" => {
                argument_index += 1;
                agent_override = args.get(argument_index).cloned();
            }
            "--model" => {
                argument_index += 1;
                model_override = args.get(argument_index).cloned();
            }
            "--effort" => {
                argument_index += 1;
                effort_override = args.get(argument_index).cloned();
            }
            "--transcript" => {
                argument_index += 1;
                transcript_override = args.get(argument_index).map(PathBuf::from);
            }
            "--allow-unavailable" => {
                allow_unavailable = true;
            }
            "--full-session" => {
                full_session = true;
            }
            "-h" | "--help" => {
                println!(
                    "usage: cargo xtask provenance [--agent <name>] [--model <model>] [--effort <effort>] [--transcript <path>] [--full-session] [--allow-unavailable]"
                );
                return Ok(());
            }
            other => {
                eprintln!("provenance: unknown argument `{other}`");
                return Err(2);
            }
        }
        argument_index += 1;
    }

    let root = repo_root()?;
    let since_epoch = if full_session {
        None
    } else {
        Some(crate::work_interval::since_epoch(&root).map_err(|error| {
            eprintln!("provenance: {error}");
            2
        })?)
    };
    let home = home_dir();

    let mut metrics = if let Some(path) = transcript_override {
        let metrics = match Format::detect(&path) {
            Some(Format::Antigravity) => parse_antigravity_transcript(&path, since_epoch),
            Some(Format::Claude) => parse_claude_transcript(&path, home.as_deref(), since_epoch),
            Some(Format::Codex) => parse_codex_transcript(&path, since_epoch),
            None => None,
        };
        let Some(metrics) = metrics else {
            eprintln!(
                "provenance: cannot read explicit transcript {}",
                path.display()
            );
            return Err(2);
        };
        metrics
    } else if let Some(conv_id) = std::env::var_os("ANTIGRAVITY_CONVERSATION_ID") {
        let app_dir = std::env::var_os("ANTIGRAVITY_APP_DATA_DIR")
            .map(PathBuf::from)
            .or_else(|| home.as_ref().map(|h| h.join(".gemini/antigravity")));
        app_dir
            .map(|dir| {
                dir.join("brain")
                    .join(conv_id)
                    .join(".system_generated/logs/transcript.jsonl")
            })
            .and_then(|path| parse_antigravity_transcript(&path, since_epoch))
            .unwrap_or_default()
    } else if std::env::var_os("ANTIGRAVITY_AGENT").is_some() {
        home.as_deref()
            .and_then(find_latest_antigravity_transcript)
            .and_then(|(path, _)| parse_antigravity_transcript(&path, since_epoch))
            .unwrap_or_default()
    } else if std::env::var_os("CLAUDECODE").is_some()
        || std::env::var_os("CLAUDE_CODE_ENTRYPOINT").is_some()
    {
        let selected = home
            .as_deref()
            .ok_or_else(|| "cannot find the home directory that holds ~/.claude".to_owned())
            .and_then(|home| select_claude_transcript(home, &root))
            .and_then(|path| {
                parse_claude_transcript(&path, home.as_deref(), since_epoch).ok_or_else(|| {
                    format!(
                        "{} has no measured activity in the current work interval; start the interval with `mbx xtask worktree begin` in this checkout, or pass --full-session for whole-transcript numbers",
                        path.display()
                    )
                })
            });
        match selected {
            Ok(metrics) => metrics,
            Err(error) => {
                eprintln!("provenance: {error}");
                return Err(2);
            }
        }
    } else if let Some(thread_id) = std::env::var_os("CODEX_THREAD_ID") {
        let Some(thread_id) = thread_id.to_str().filter(|thread_id| !thread_id.is_empty()) else {
            eprintln!("provenance: CODEX_THREAD_ID must be a nonempty Unicode thread ID");
            return Err(2);
        };
        let selected = home
            .as_deref()
            .and_then(|home| find_codex_transcript(home, Some(thread_id)))
            .ok_or_else(|| format!(
                "no transcript matches active Codex thread `{thread_id}`; use --transcript for an explicit audit"
            ))
            .and_then(|(path, _)| {
                parse_codex_transcript(&path, since_epoch).ok_or_else(|| {
                    format!("cannot read active Codex transcript {}", path.display())
                })
            });
        match selected {
            Ok(metrics) => metrics,
            Err(_) if allow_unavailable => {
                // The harness identifies Codex, but cannot supply measurements.
                // Keep that absence distinct from measured zeroes or manual overrides.
                println!(
                    "Agent: Codex | Model: unavailable | Effort: unavailable | Tokens: unavailable in (unavailable cached), unavailable out | Steps: unavailable | Time: unavailable | Steers: unavailable"
                );
                return Ok(());
            }
            Err(error) => {
                eprintln!("provenance: {error}");
                return Err(2);
            }
        }
    } else if std::env::var_os("CODEX_SANDBOX").is_some() || std::env::var_os("CODEX_CI").is_some()
    {
        home.as_deref()
            .and_then(|home| find_codex_transcript(home, None))
            .and_then(|(path, _)| parse_codex_transcript(&path, since_epoch))
            .unwrap_or_default()
    } else if let Some(ref home_path) = home {
        let mut candidates: Vec<(&str, PathBuf, SystemTime)> = Vec::new();
        if let Some((p, t)) = find_latest_antigravity_transcript(home_path) {
            candidates.push(("antigravity", p, t));
        }
        if let Some((p, t)) = find_latest_claude_transcript(home_path) {
            candidates.push(("claude", p, t));
        }
        if let Some((p, t)) = find_codex_transcript(home_path, None) {
            candidates.push(("codex", p, t));
        }
        candidates.sort_by_key(|a| std::cmp::Reverse(a.2));
        candidates
            .into_iter()
            .find_map(|(kind, path, _)| match kind {
                "antigravity" => parse_antigravity_transcript(&path, since_epoch),
                "claude" => parse_claude_transcript(&path, Some(home_path), since_epoch),
                "codex" => parse_codex_transcript(&path, since_epoch),
                _ => None,
            })
            .unwrap_or_default()
    } else {
        SessionMetrics::default()
    };

    if since_epoch.is_some() && metrics.steps == 0 {
        eprintln!(
            "provenance: no measured activity in the current work interval; full-session attribution requires explicit --full-session"
        );
        return Err(2);
    }
    if let Some(a) = agent_override {
        metrics.agent = a;
    }
    if let Some(m) = model_override {
        metrics.model = m;
    }
    if let Some(e) = effort_override {
        metrics.effort = e;
    }
    if metrics.agent.is_empty() {
        metrics.agent = "Antigravity".to_owned();
    }
    if metrics.model.is_empty() {
        metrics.model = "unknown".to_owned();
    }
    if metrics.effort.is_empty() {
        metrics.effort = "high".to_owned();
    }

    println!(
        "Agent: {} | Model: {} | Effort: {} | Tokens: {} in ({} cached), {} out | Steps: {} | Time: {} | Steers: {}",
        metrics.agent,
        metrics.model,
        metrics.effort,
        format_tokens(metrics.input_tokens),
        format_tokens(metrics.cached_tokens),
        format_tokens(metrics.output_tokens),
        metrics.steps.max(1),
        format_duration(metrics.active_seconds),
        metrics.steers,
    );
    Ok(())
}
