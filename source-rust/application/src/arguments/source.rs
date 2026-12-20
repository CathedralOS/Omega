// Support submodule for `arguments`: parses `omega source` subcommands (`parse`, `format`, `analyze`, `complexity`, and `rewrite`).
use super::{Arguments, FormatInput, Invocation, RewriteSourceArguments, UsageError};
use compiler::SourceRewriteQuery;
use omega_source::RewriteRule;
use std::ffi::OsStr;
use std::path::PathBuf;

const PARSE: &str = "usage: omega source parse [--] <file>";
const FORMAT: &str = "usage: omega source format [--check] (--stdin | [--] <path>...)";
const SOURCE: &str = "usage: omega source parse [--] <file>\n       omega source format [--check] (--stdin | [--] <path>...)\n       omega source analyze (<root.omg> | --artifact <file>) [--target <name>] [--summary | --details | --finding <number>] [--timings] [--wire <new-file>] ...\n       omega source complexity [--compare <baseline.omg> [--measurements <file.tsv> [--baseline-binary <file> --candidate-binary <file>]]] [--helper <qualified>] [--machine <qualified>] [--target <name>] [--budget <units>] [--analysis-limit <steps>] <root.omg>\n       omega source rewrite <ExactRule>... [--target <name>] [--check] <root.omg>";
const REWRITE: &str = "usage: omega source rewrite <ExactRule>... [--target <name>] [--check] <root.omg>\n\nRegistered rules:\n  redundant-call-markers - remove redundant suspends/blocks call-site acknowledgements\n  redundant-terminates - remove unnecessary terminates? clauses on private terminating machines\n  redundant-effect-clauses - remove unnecessary crashes?/blocks?/suspends? clauses on private machines\n  redundant-invokes - remove unnecessary invokes clauses on private machines";

pub(super) fn parse(arguments: &mut Arguments) -> Result<Invocation, UsageError> {
    let action = arguments.next_argument();
    match action.as_deref().and_then(std::ffi::OsStr::to_str) {
        Some("parse") => parse_file(arguments),
        Some("format") => format_source(arguments),
        Some("analyze") => Ok(super::finish_subcommand(
            super::analyze::parse(arguments),
            super::analyze::USAGE,
            Invocation::Analyze,
        )?),
        Some("complexity") => Ok(super::finish_subcommand(
            complexity(arguments),
            "usage: omega source complexity [--compare <baseline.omg> [--measurements <file.tsv> [--baseline-binary <file> --candidate-binary <file>]]] [--helper <qualified>] [--machine <qualified>] [--target <name>] [--budget <units>] [--analysis-limit <steps>] <root.omg>",
            Invocation::Complexity,
        )?),
        Some("rewrite") => rewrite_source(arguments),
        Some("--help") => Ok(Invocation::Help(SOURCE)),
        Some(other) => Err(format!("unknown source command `{other}`\n{SOURCE}").into()),
        None => Err(format!("missing source command\n{SOURCE}").into()),
    }
}

pub(crate) struct ComplexityArguments {
    pub root_path: PathBuf,
    pub machine: Option<String>,
    pub target_name: Option<String>,
    pub budget: Option<u64>,
    pub measurements: Option<PathBuf>, // External TSV benchmark summary; requires `compare`.
    pub baseline_binary: Option<PathBuf>, // Must be paired with `candidate_binary` and `measurements`.
    pub candidate_binary: Option<PathBuf>, // Must be paired with `baseline_binary` and `measurements`.
    pub helper: Option<String>, // Qualified helper name; omits entry-point analysis when set.
    pub analysis_limit: Option<u64>,
    pub compare: Option<PathBuf>, // Baseline `<root.omg>` for side-by-side comparison.
}

fn complexity(arguments: &mut Arguments) -> Result<Option<ComplexityArguments>, String> {
    let mut root = None;
    let mut machine = None;
    let mut target = None;
    let mut budget = None;
    let mut measurements = None;
    let mut baseline_binary = None;
    let mut candidate_binary = None;
    let mut helper = None;
    let mut analysis_limit = None;
    let mut compare = None;
    while let Some(argument) = arguments.next_argument() {
        match argument.to_str() {
            Some("--help") => return Ok(None),
            Some("--measurements") => super::set_once(&mut measurements, "--measurements", || {
                super::take_value(arguments, "--measurements").map(PathBuf::from)
            })?,
            Some(flag @ ("--baseline-binary" | "--candidate-binary")) => {
                let slot = if flag == "--baseline-binary" {
                    &mut baseline_binary
                } else {
                    &mut candidate_binary
                };
                super::set_once(slot, flag, || {
                    super::take_value(arguments, flag).map(PathBuf::from)
                })?;
            }
            Some("--helper") => super::set_once(&mut helper, "--helper", || {
                super::take_text(arguments, "--helper")
            })?,
            Some("--compare") => super::set_once(&mut compare, "--compare", || {
                super::take_value(arguments, "--compare").map(PathBuf::from)
            })?,
            Some(flag @ ("--machine" | "--target")) => {
                let slot = if flag == "--machine" {
                    &mut machine
                } else {
                    &mut target
                };
                super::set_once(slot, flag, || super::take_text(arguments, flag))?;
            }
            Some(flag @ ("--budget" | "--analysis-limit")) => {
                let slot = if flag == "--budget" {
                    &mut budget
                } else {
                    &mut analysis_limit
                };
                super::set_once(slot, flag, || {
                    super::take_text(arguments, flag)?
                        .parse::<u64>()
                        .map_err(|_| format!("{flag} expects a nonnegative integer"))
                })?;
            }
            _ => super::positional(argument, &mut root, |path| Ok(PathBuf::from(path)))?,
        }
    }
    if baseline_binary.is_some() != candidate_binary.is_some() {
        return Err("--baseline-binary and --candidate-binary must be supplied together".into());
    }
    if baseline_binary.is_some() && measurements.is_none() {
        return Err("--baseline-binary and --candidate-binary require --measurements".into());
    }
    if measurements.is_some() && compare.is_none() {
        return Err("--measurements requires --compare".into());
    }
    Ok(Some(ComplexityArguments {
        measurements,
        baseline_binary,
        candidate_binary,
        root_path: root.ok_or("missing <root.omg>")?,
        machine,
        target_name: target,
        budget,
        helper,
        analysis_limit,
        compare,
    }))
}

// @Note: `rewrite`, `parse`, and `format` exit with code 2 on usage errors
// (distinct from exit 1 for `--check` findings and exit 200 for rewrite failures),
// unlike top-level commands that use `USAGE_ERROR_EXIT` (64).
fn rewrite_source(arguments: &mut Arguments) -> Result<Invocation, UsageError> {
    let usage = || UsageError {
        message: REWRITE.to_owned(),
        exit: 2,
    };
    let mut check = false;
    let mut target_name: Option<String> = None;
    // The last positional is always the root. Defer rule errors until option
    // scanning finishes so help and malformed flags retain their precedence.
    let mut root_path = None;
    let mut query = SourceRewriteQuery::default();
    let mut selection = Ok(());
    let mut saw_double_dash = false;

    while let Some(arg) = if saw_double_dash {
        arguments.next_value()
    } else {
        arguments.next_argument()
    } {
        if !saw_double_dash {
            match arg.to_str() {
                Some("--") => {
                    saw_double_dash = true;
                    continue;
                }
                Some("--help") => return Ok(Invocation::Help(REWRITE)),
                Some("--check") => {
                    if check {
                        return Err(usage());
                    }
                    check = true;
                    continue;
                }
                Some("--target") => {
                    if target_name.is_some() {
                        return Err(usage());
                    }
                    let Some(value) = arguments.next_value() else {
                        return Err(usage());
                    };
                    let Some(text) = value.to_str() else {
                        return Err(usage());
                    };
                    if text.is_empty() || text.starts_with('-') {
                        return Err(usage());
                    }
                    target_name = Some(text.to_owned());
                    continue;
                }
                Some(text) if text.starts_with('-') => return Err(usage()),
                None if arg.as_encoded_bytes().starts_with(b"-") => return Err(usage()),
                _ => {}
            }
        }
        if let Some(previous) = root_path.replace(arg) {
            selection = selection.and_then(|()| select_rewrite_rule(&mut query, &previous));
        }
    }

    selection?;
    if query == SourceRewriteQuery::default() {
        return Err(usage());
    }
    Ok(Invocation::RewriteSource(RewriteSourceArguments {
        query,
        root_path: PathBuf::from(root_path.ok_or_else(usage)?),
        target_name,
        check,
    }))
}

fn select_rewrite_rule(query: &mut SourceRewriteQuery, name: &OsStr) -> Result<(), UsageError> {
    let selected = match name.to_str().and_then(RewriteRule::from_name) {
        Some(RewriteRule::RedundantCallMarkers) => &mut query.redundant_call_markers,
        Some(RewriteRule::RedundantTerminates) => &mut query.redundant_terminates,
        Some(RewriteRule::RedundantEffectClauses) => &mut query.redundant_effect_clauses,
        Some(RewriteRule::RedundantInvokes) => &mut query.redundant_invokes,
        None => {
            return Err(UsageError {
                message: format!(
                    "unknown rewrite rule `{}`\n{REWRITE}",
                    name.to_string_lossy()
                ),
                exit: 2,
            });
        }
    };
    if *selected {
        return Err(UsageError {
            message: format!(
                "duplicate rewrite rule `{}`\n{REWRITE}",
                name.to_string_lossy()
            ),
            exit: 2,
        });
    }
    *selected = true;
    Ok(())
}

fn parse_file(arguments: &mut Arguments) -> Result<Invocation, UsageError> {
    let usage = || UsageError {
        message: PARSE.to_owned(),
        exit: 2,
    };
    let first = arguments.next_argument().ok_or_else(usage)?;
    match first.to_str() {
        Some("--") => {
            let path = arguments.next_value().ok_or_else(usage)?;
            if arguments.next_value().is_some() {
                return Err(usage());
            }
            return Ok(Invocation::ParseSource(path.into()));
        }
        Some("--help") => {
            if arguments.next_argument().is_some() {
                return Err(usage());
            }
            return Ok(Invocation::Help(PARSE));
        }
        Some(text) if text.starts_with('-') => return Err(usage()),
        None if first.as_encoded_bytes().starts_with(b"-") => return Err(usage()),
        _ => {}
    }
    if arguments.next_argument().is_some() {
        return Err(usage());
    }
    Ok(Invocation::ParseSource(first.into()))
}

fn format_source(arguments: &mut Arguments) -> Result<Invocation, UsageError> {
    let usage = || UsageError {
        message: FORMAT.to_owned(),
        exit: 2,
    };
    let mut check = false;
    let mut input = None;
    let mut saw_double_dash = false;

    while let Some(arg) = if saw_double_dash {
        arguments.next_value()
    } else {
        arguments.next_argument()
    } {
        if !saw_double_dash {
            match arg.to_str() {
                Some("--") => {
                    saw_double_dash = true;
                    continue;
                }
                Some("--help") => {
                    if check || input.is_some() || arguments.next_argument().is_some() {
                        return Err(usage());
                    }
                    return Ok(Invocation::Help(FORMAT));
                }
                Some("--check") => {
                    if check {
                        return Err(usage());
                    }
                    check = true;
                    continue;
                }
                Some("--stdin") => {
                    if input.is_some() {
                        return Err(usage());
                    }
                    input = Some(FormatInput::StandardInput);
                    continue;
                }
                Some(text) if text.starts_with('-') => return Err(usage()),
                None if arg.as_encoded_bytes().starts_with(b"-") => return Err(usage()),
                _ => {}
            }
        }
        match input.get_or_insert_with(|| {
            FormatInput::Paths(Vec::with_capacity(1 + arguments.remaining.len()))
        }) {
            FormatInput::Paths(paths) => paths.push(arg.into()),
            FormatInput::StandardInput => return Err(usage()),
        }
    }
    Ok(Invocation::FormatSource {
        input: input.ok_or_else(usage)?,
        check,
    })
}
