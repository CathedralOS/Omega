/*
Acquires an isolated worktree and runs `codex exec` with piped prompt input
(`mbx xtask codex-run`).

We parse and validate `--lane` (reusing `worktree::is_valid_topic_name`), load
the prompt from `--prompt` or `--prompt-file`, acquire a `worker-N` slot via
`worktree::acquire_for_topic`, fast-forward it to clean detached `origin/main`
under `repository::with_git_fetch`, spawn `codex exec ... -` with
`Stdio::piped()` stdin and inherited stdout/stderr, write the prompt bytes,
drop stdin immediately so `codex` sees EOF, print the `--output-last-message`
receipt, and clamp/propagate the child exit code.
*/

/*
Why a dedicated Rust subcommand instead of a shell pipeline: piping a prompt
into `codex exec -` from PowerShell or bash wrappers can leave stdin open
(hanging `codex exec` waiting for EOF) or break on platform-specific quoting.
Direct `Command` spawning writes raw bytes and closes the pipe handle
deterministically on both Windows and POSIX.
*/

use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

pub(crate) const DEFAULT_MODEL: &str = "gpt-6.3-astra";
pub(crate) const DEFAULT_EFFORT: &str = "high";
const CODEX_PROGRAM: &str = "codex";

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum PromptSource {
    Inline(String),
    File(PathBuf),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CodexRunOptions {
    pub(crate) lane: String, // Validated worktree topic label (`worktree::is_valid_topic_name`).
    pub(crate) prompt: PromptSource,
    pub(crate) model: String,
    pub(crate) effort: String, // ASCII `[A-Za-z0-9_-]+`; interpolated into `-c model_reasoning_effort="..."`.
    pub(crate) out_file: Option<PathBuf>, // Defaults to a temp file outside the worktree so `git status` stays clean.
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ParseOutcome {
    Help,
    Run(CodexRunOptions),
}

fn usage() -> &'static str {
    "\
usage: mbx xtask codex-run --lane <lane> (--prompt-file <path> | --prompt <text>) [--model <model>] [--effort <effort>] [--out-file <path>]

options:
  --lane <lane>           Worktree lane/topic label (lowercase letters, digits, hyphens)
  --prompt-file <path>    Read prompt text from a file (mutually exclusive with --prompt)
  --prompt <text>         Inline prompt text (mutually exclusive with --prompt-file)
  --model <model>         Codex model identifier (default: gpt-6.3-astra)
  --effort <effort>       Reasoning effort level (default: high)
  --out-file <path>       Path for `--output-last-message` (default: temp file outside worktree)"
}

fn is_valid_effort(effort: &str) -> bool {
    !effort.is_empty()
        && effort
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'_')
}

fn parse_flag_value<'a>(
    args: &'a [String],
    index: &mut usize,
    flag_name: &str,
    inline_value: Option<&'a str>,
) -> Result<&'a str, String> {
    if let Some(value) = inline_value {
        *index += 1;
        return Ok(value);
    }
    let Some(value) = args.get(*index + 1) else {
        return Err(format!("missing value for `{flag_name}`"));
    };
    *index += 2;
    Ok(value.as_str())
}

fn parse_args(args: &[String]) -> Result<ParseOutcome, String> {
    if args.is_empty() {
        return Err(usage().to_owned());
    }

    let mut lane: Option<String> = None;
    let mut prompt_text: Option<String> = None;
    let mut prompt_file: Option<PathBuf> = None;
    let mut model = DEFAULT_MODEL.to_owned();
    let mut effort = DEFAULT_EFFORT.to_owned();
    let mut out_file: Option<PathBuf> = None;

    let mut index = 0usize;
    while index < args.len() {
        let argument = args[index].as_str();
        if matches!(argument, "-h" | "--help" | "help") {
            return Ok(ParseOutcome::Help);
        }

        let (flag_name, inline_value) = match argument.split_once('=') {
            Some((name, value)) => (name, Some(value)),
            None => (argument, None),
        };

        match flag_name {
            "--lane" => {
                let value = parse_flag_value(args, &mut index, "--lane", inline_value)?;
                lane = Some(value.to_owned());
            }
            "--prompt" => {
                let value = parse_flag_value(args, &mut index, "--prompt", inline_value)?;
                prompt_text = Some(value.to_owned());
            }
            "--prompt-file" => {
                let value = parse_flag_value(args, &mut index, "--prompt-file", inline_value)?;
                if value.is_empty() {
                    return Err("`--prompt-file` cannot be empty".to_owned());
                }
                prompt_file = Some(PathBuf::from(value));
            }
            "--model" => {
                let value = parse_flag_value(args, &mut index, "--model", inline_value)?;
                if value.trim().is_empty() {
                    return Err("`--model` cannot be empty".to_owned());
                }
                model = value.to_owned();
            }
            "--effort" => {
                let value = parse_flag_value(args, &mut index, "--effort", inline_value)?;
                if !is_valid_effort(value) {
                    return Err(format!(
                        "invalid `--effort` `{value}`; use ASCII letters, digits, hyphens, or underscores"
                    ));
                }
                effort = value.to_owned();
            }
            "--out-file" => {
                let value = parse_flag_value(args, &mut index, "--out-file", inline_value)?;
                if value.is_empty() {
                    return Err("`--out-file` cannot be empty".to_owned());
                }
                out_file = Some(PathBuf::from(value));
            }
            other => {
                return Err(format!("unknown argument `{other}`\n\n{}", usage()));
            }
        }
    }

    let lane = lane.ok_or_else(|| format!("missing required `--lane`\n\n{}", usage()))?;
    if !crate::worktree::is_valid_topic_name(&lane) {
        return Err(format!(
            "invalid `--lane` `{lane}`; use lowercase letters, digits, and hyphens (e.g. `tooling-codex-run`)"
        ));
    }

    let prompt = match (prompt_text, prompt_file) {
        (Some(_), Some(_)) => {
            return Err("specify either `--prompt` or `--prompt-file`, not both".to_owned());
        }
        (None, None) => {
            return Err(format!(
                "missing required `--prompt` or `--prompt-file`\n\n{}",
                usage()
            ));
        }
        (Some(inline), None) => {
            if inline.is_empty() {
                return Err("`--prompt` cannot be empty".to_owned());
            }
            PromptSource::Inline(inline)
        }
        (None, Some(path)) => PromptSource::File(path),
    };

    Ok(ParseOutcome::Run(CodexRunOptions {
        lane,
        prompt,
        model,
        effort,
        out_file,
    }))
}

fn load_prompt_bytes(prompt: &PromptSource) -> Result<Vec<u8>, String> {
    match prompt {
        PromptSource::Inline(text) => Ok(text.as_bytes().to_vec()),
        PromptSource::File(path) => {
            let bytes = fs::read(path).map_err(|error| {
                format!("cannot read prompt file `{}`: {error}", path.display())
            })?;
            if bytes.is_empty() {
                return Err(format!("prompt file `{}` is empty", path.display()));
            }
            Ok(bytes)
        }
    }
}

fn resolve_out_file(options: &CodexRunOptions, process_id: u32) -> PathBuf {
    match &options.out_file {
        Some(path) => path.clone(),
        None => std::env::temp_dir().join(format!(
            "xtask-codex-run-{}-{process_id}.last-message.txt",
            options.lane
        )),
    }
}

pub(crate) fn build_codex_args(
    model: &str,
    effort: &str,
    worktree_path: &Path,
    out_file: &Path,
) -> Vec<OsString> {
    vec![
        OsString::from("exec"),
        OsString::from("-m"),
        OsString::from(model),
        OsString::from("-c"),
        OsString::from(format!("model_reasoning_effort=\"{effort}\"")),
        OsString::from("--dangerously-bypass-approvals-and-sandbox"),
        OsString::from("-C"),
        worktree_path.as_os_str().to_os_string(),
        OsString::from("--output-last-message"),
        out_file.as_os_str().to_os_string(),
        OsString::from("-"),
    ]
}

pub(crate) fn build_codex_command(
    program: &OsStr,
    model: &str,
    effort: &str,
    worktree_path: &Path,
    out_file: &Path,
) -> Command {
    let mut command = Command::new(program);
    command
        .args(build_codex_args(model, effort, worktree_path, out_file))
        .current_dir(worktree_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit());
    command
}

fn fast_forward_worktree_to_origin_main(worktree_path: &Path) -> Result<(), String> {
    let fetch_status = crate::repository::with_git_fetch(worktree_path, |command| {
        command.args(["origin", "main"]).status()
    })
    .map_err(|error| format!("cannot run `git fetch origin main`: {error}"))?;
    if !fetch_status.success() {
        return Err(format!(
            "`git fetch origin main` failed in `{}` with status {fetch_status}",
            worktree_path.display()
        ));
    }

    let checkout_status = Command::new("git")
        .args(["checkout", "--detach", "origin/main"])
        .current_dir(worktree_path)
        .stdin(Stdio::null())
        .status()
        .map_err(|error| format!("cannot run `git checkout --detach origin/main`: {error}"))?;
    if !checkout_status.success() {
        return Err(format!(
            "`git checkout --detach origin/main` failed in `{}` with status {checkout_status}",
            worktree_path.display()
        ));
    }
    Ok(())
}

fn spawn_and_feed_prompt(command: &mut Command, prompt_bytes: &[u8]) -> Result<i32, String> {
    let mut child = command
        .spawn()
        .map_err(|error| format!("cannot spawn `{CODEX_PROGRAM}`: {error}"))?;

    let mut write_error: Option<std::io::Error> = None;
    if let Some(mut child_stdin) = child.stdin.take() {
        if let Err(error) = child_stdin
            .write_all(prompt_bytes)
            .and_then(|()| child_stdin.flush())
            && error.kind() != ErrorKind::BrokenPipe
        {
            write_error = Some(error);
        }
        // Drop stdin immediately so `codex exec -` observes EOF without hanging.
        drop(child_stdin);
    }

    let exit_status = child
        .wait()
        .map_err(|error| format!("cannot wait for `{CODEX_PROGRAM}`: {error}"))?;
    if let Some(error) = write_error {
        return Err(format!(
            "failed writing prompt to `{CODEX_PROGRAM}` stdin: {error}"
        ));
    }

    Ok(exit_status.code().unwrap_or(1))
}

fn exit_code_to_result(exit_code: i32) -> Result<(), u8> {
    if exit_code == 0 {
        Ok(())
    } else {
        let clamped = u8::try_from(exit_code).unwrap_or(1).max(1);
        Err(clamped)
    }
}

fn print_receipt(worktree_path: &Path, out_file: &Path, exit_code: i32) {
    println!("codex-run: worktree={}", worktree_path.display());
    println!("codex-run: last-message={}", out_file.display());
    println!("codex-run: exit-code={exit_code}");
    match fs::read_to_string(out_file) {
        Ok(content) if !content.trim().is_empty() => {
            println!("--- last message ---");
            print!("{content}");
            if !content.ends_with('\n') {
                println!();
            }
            println!("--- end last message ---");
        }
        Ok(_) => {
            println!("codex-run: last-message file is empty");
        }
        Err(error) if error.kind() == ErrorKind::NotFound => {
            println!("codex-run: last-message file was not created");
        }
        Err(error) => {
            eprintln!(
                "codex-run: could not read last-message file `{}`: {error}",
                out_file.display()
            );
        }
    }
}

pub(crate) fn run(args: &[String]) -> Result<(), u8> {
    let options = match parse_args(args) {
        Ok(ParseOutcome::Help) => {
            println!("{}", usage());
            return Ok(());
        }
        Ok(ParseOutcome::Run(options)) => options,
        Err(message) => {
            eprintln!("codex-run: {message}");
            return Err(2);
        }
    };

    let prompt_bytes = match load_prompt_bytes(&options.prompt) {
        Ok(bytes) => bytes,
        Err(message) => {
            eprintln!("codex-run: {message}");
            return Err(2);
        }
    };

    let worktree_path = match crate::worktree::acquire_for_topic(&options.lane) {
        Ok(path) => path,
        Err(message) => {
            eprintln!("codex-run: {message}");
            return Err(1);
        }
    };

    if let Err(message) = fast_forward_worktree_to_origin_main(&worktree_path) {
        eprintln!("codex-run: {message}");
        return Err(1);
    }

    let out_file = resolve_out_file(&options, std::process::id());
    if let Some(parent_directory) = out_file.parent()
        && !parent_directory.as_os_str().is_empty()
        && let Err(error) = fs::create_dir_all(parent_directory)
    {
        eprintln!(
            "codex-run: cannot create output directory `{}`: {error}",
            parent_directory.display()
        );
        return Err(1);
    }

    let mut command = build_codex_command(
        OsStr::new(CODEX_PROGRAM),
        &options.model,
        &options.effort,
        &worktree_path,
        &out_file,
    );

    let exit_code = match spawn_and_feed_prompt(&mut command, &prompt_bytes) {
        Ok(code) => code,
        Err(message) => {
            eprintln!("codex-run: {message}");
            return Err(1);
        }
    };

    print_receipt(&worktree_path, &out_file, exit_code);
    exit_code_to_result(exit_code)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn strings(items: &[&str]) -> Vec<String> {
        items.iter().map(|item| (*item).to_owned()).collect()
    }

    #[test]
    fn parse_args_accepts_defaults_with_inline_prompt() {
        let parsed = parse_args(&strings(&[
            "--lane",
            "tooling-codex-run",
            "--prompt",
            "hello world",
        ]))
        .expect("valid inline prompt args should parse");

        assert_eq!(
            parsed,
            ParseOutcome::Run(CodexRunOptions {
                lane: "tooling-codex-run".to_owned(),
                prompt: PromptSource::Inline("hello world".to_owned()),
                model: DEFAULT_MODEL.to_owned(),
                effort: DEFAULT_EFFORT.to_owned(),
                out_file: None,
            })
        );
    }

    #[test]
    fn parse_args_accepts_prompt_file_and_overrides() {
        let parsed = parse_args(&strings(&[
            "--lane=psi-fix-thing",
            "--prompt-file",
            "prompts/task.md",
            "--model=gpt-6.3-astra",
            "--effort",
            "medium",
            "--out-file",
            "out/last-message.txt",
        ]))
        .expect("valid prompt-file args with overrides should parse");

        assert_eq!(
            parsed,
            ParseOutcome::Run(CodexRunOptions {
                lane: "psi-fix-thing".to_owned(),
                prompt: PromptSource::File(PathBuf::from("prompts/task.md")),
                model: "gpt-6.3-astra".to_owned(),
                effort: "medium".to_owned(),
                out_file: Some(PathBuf::from("out/last-message.txt")),
            })
        );
    }

    #[test]
    fn parse_args_handles_help_flag() {
        assert_eq!(
            parse_args(&strings(&["--help"])).expect("--help should succeed"),
            ParseOutcome::Help
        );
        assert_eq!(
            parse_args(&strings(&["-h"])).expect("-h should succeed"),
            ParseOutcome::Help
        );
    }

    #[test]
    fn parse_args_rejects_missing_or_conflicting_flags() {
        assert!(parse_args(&strings(&["--prompt", "hello"])).is_err());
        assert!(parse_args(&strings(&["--lane", "tooling-a"])).is_err());
        assert!(
            parse_args(&strings(&[
                "--lane",
                "tooling-a",
                "--prompt",
                "hello",
                "--prompt-file",
                "task.md",
            ]))
            .is_err()
        );
        assert!(parse_args(&strings(&["--lane", "Bad_Lane", "--prompt", "hello",])).is_err());
        assert!(
            parse_args(&strings(&[
                "--lane",
                "tooling-a",
                "--prompt",
                "hello",
                "--effort",
                "high\"injected",
            ]))
            .is_err()
        );
        assert!(parse_args(&strings(&["--lane", "tooling-a", "--prompt", "",])).is_err());
        assert!(
            parse_args(&strings(&[
                "--lane",
                "tooling-a",
                "--prompt",
                "hello",
                "--unknown",
            ]))
            .is_err()
        );
    }

    #[test]
    fn build_codex_command_populates_exact_arguments_and_cwd() {
        let worktree = Path::new("worktrees/worker-7");
        let out_file = Path::new("tmp/receipt.txt");
        let command = build_codex_command(
            OsStr::new("codex"),
            "gpt-6.3-astra",
            "high",
            worktree,
            out_file,
        );

        assert_eq!(command.get_program(), OsStr::new("codex"));
        assert_eq!(command.get_current_dir(), Some(worktree));

        let actual_args: Vec<OsString> = command.get_args().map(OsStr::to_os_string).collect();
        let expected_args: Vec<OsString> = vec![
            OsString::from("exec"),
            OsString::from("-m"),
            OsString::from("gpt-6.3-astra"),
            OsString::from("-c"),
            OsString::from("model_reasoning_effort=\"high\""),
            OsString::from("--dangerously-bypass-approvals-and-sandbox"),
            OsString::from("-C"),
            worktree.as_os_str().to_os_string(),
            OsString::from("--output-last-message"),
            out_file.as_os_str().to_os_string(),
            OsString::from("-"),
        ];
        assert_eq!(actual_args, expected_args);
    }

    #[test]
    fn resolve_out_file_prefers_explicit_path_and_falls_back_to_temp_dir() {
        let explicit = CodexRunOptions {
            lane: "tooling-codex".to_owned(),
            prompt: PromptSource::Inline("hi".to_owned()),
            model: DEFAULT_MODEL.to_owned(),
            effort: DEFAULT_EFFORT.to_owned(),
            out_file: Some(PathBuf::from("custom/receipt.txt")),
        };
        assert_eq!(
            resolve_out_file(&explicit, 42),
            PathBuf::from("custom/receipt.txt")
        );

        let defaulted = CodexRunOptions {
            out_file: None,
            ..explicit
        };
        let resolved = resolve_out_file(&defaulted, 42);
        assert_eq!(resolved.parent(), Some(std::env::temp_dir().as_path()));
        assert_eq!(
            resolved.file_name(),
            Some(OsStr::new(
                "xtask-codex-run-tooling-codex-42.last-message.txt"
            ))
        );
    }

    #[test]
    fn exit_code_to_result_propagates_zero_and_nonzero_cleanly() {
        assert_eq!(exit_code_to_result(0), Ok(()));
        assert_eq!(exit_code_to_result(1), Err(1));
        assert_eq!(exit_code_to_result(42), Err(42));
        assert_eq!(exit_code_to_result(256), Err(1));
        assert_eq!(exit_code_to_result(-1), Err(1));
    }
}
