// Support submodule for `arguments`: parses `omega source analyze` options without involving ordinary compilation requests.
use super::{Arguments, parse_byte_limit, positional, set_flag, set_once, take_text, take_value};
use omega_source::analysis::Config;
use std::path::PathBuf;

pub(super) const USAGE: &str =
    "usage: omega source analyze (<root.omg> | --artifact <file>) [options]
  --target <name>                 Select the target layout (default host)
  --padding --sparse-access --allocations
                                  Combine rules or use --all (default)
  --min-padding <bytes>           Minimum saving per record (16)
  --min-padding-percent <0-100>   Minimum saving as a percentage (20)
  --min-element-size <bytes>      Minimum element size (64)
  --max-access-percent <0-100>    Maximum direct field storage (25)
  --min-allocation <bytes>        Positive values exclude unknown sizes (0)
  --summary | --details | --finding <number>
                                  Counts only, all evidence, or one finding
  --wire <new-file>               Save the complete binary report
  --timings                       Show stage progress, time and rule scratch on stderr
  --max-psi-input-bytes <bytes>   Limit --artifact input";

pub(crate) enum View {
    Brief,
    Summary,
    Details,
    Finding(usize), // 1-based finding index into the report.
}
pub(crate) enum Input {
    Source(PathBuf),
    Artifact(PathBuf, Option<u64>), // Saved `.psi` path and optional `--max-psi-input-bytes` cap.
}

pub(crate) struct Request {
    pub input: Input,
    pub target: Option<String>,
    pub config: Config,
    pub view: View,
    pub wire: Option<PathBuf>, // Optional output path for the binary analysis report (`--wire`).
    pub timings: bool,         // Emit per-stage progress and rule scratch telemetry to stderr.
}

fn number<Value: std::str::FromStr>(
    arguments: &mut Arguments,
    flag: &str,
) -> Result<Value, String> {
    take_text(arguments, flag)?
        .parse()
        .map_err(|_| format!("{flag} expects a nonnegative integer in range"))
}

fn threshold<Value: std::str::FromStr>(
    arguments: &mut Arguments,
    flag: &str,
    slot: &mut Option<Value>,
) -> Result<(), String> {
    set_once(slot, flag, || number(arguments, flag))
}

fn take_view(arguments: &mut Arguments, flag: &str, current: &View) -> Result<View, String> {
    match (current, flag) {
        (View::Brief, _) => {}
        (View::Summary, "--summary")
        | (View::Details, "--details")
        | (View::Finding(_), "--finding") => return Err(format!("duplicate {flag}")),
        _ => return Err("duplicate report view".into()),
    }
    match flag {
        "--summary" => Ok(View::Summary),
        "--details" => Ok(View::Details),
        _ => match number(arguments, flag)? {
            0 => Err("finding numbers start at 1".into()),
            index => Ok(View::Finding(index)),
        },
    }
}

pub(super) fn parse(arguments: &mut Arguments) -> Result<Option<Request>, String> {
    let mut config = Config {
        padding: false,
        sparse: false,
        allocations: false,
        ..Config::default()
    };
    let mut all_rules = false;
    let mut target = None;
    let mut view = View::Brief;
    let mut wire = None;
    let mut timings = false;
    let mut root = None;
    let mut artifact = None;
    let mut artifact_byte_limit = None;
    let mut minimum_padding = None;
    let mut minimum_padding_percent = None;
    let mut minimum_element_size = None;
    let mut maximum_access_percent = None;
    let mut minimum_allocation = None;
    while let Some(argument) = arguments.next_argument() {
        let flag = argument.to_str().unwrap_or_default();
        match flag {
            "--help" => return Ok(None),
            "--artifact" => set_once(&mut artifact, flag, || {
                take_value(arguments, flag).map(PathBuf::from)
            })?,
            "--max-psi-input-bytes" => parse_byte_limit(arguments, flag, &mut artifact_byte_limit)?,
            "--wire" => set_once(&mut wire, flag, || {
                take_value(arguments, flag).map(PathBuf::from)
            })?,
            "--timings" => set_flag(&mut timings, flag)?,
            "--target" => set_once(&mut target, flag, || take_text(arguments, flag))?,
            "--all" => set_flag(&mut all_rules, flag)?,
            "--padding" => set_flag(&mut config.padding, flag)?,
            "--sparse-access" => set_flag(&mut config.sparse, flag)?,
            "--allocations" => set_flag(&mut config.allocations, flag)?,
            "--min-padding" => threshold(arguments, flag, &mut minimum_padding)?,
            "--min-padding-percent" => threshold(arguments, flag, &mut minimum_padding_percent)?,
            "--min-element-size" => threshold(arguments, flag, &mut minimum_element_size)?,
            "--max-access-percent" => threshold(arguments, flag, &mut maximum_access_percent)?,
            "--min-allocation" => threshold(arguments, flag, &mut minimum_allocation)?,
            "--summary" | "--details" | "--finding" => view = take_view(arguments, flag, &view)?,
            _ => positional(argument, &mut root, |path| Ok(PathBuf::from(path)))?,
        }
    }
    // When no individual rule flag is given, enable all rules by default.
    // Mixing `--all` with individual rule flags is refused so the caller's
    // intent stays unambiguous.
    if !(config.padding || config.sparse || config.allocations) {
        config.padding = true;
        config.sparse = true;
        config.allocations = true;
    } else if all_rules {
        return Err("choose --all or individual rules".into());
    }
    config.min_padding = minimum_padding.unwrap_or(config.min_padding);
    config.min_padding_percent = minimum_padding_percent.unwrap_or(config.min_padding_percent);
    config.min_element_size = minimum_element_size.unwrap_or(config.min_element_size);
    config.max_access_percent = maximum_access_percent.unwrap_or(config.max_access_percent);
    config.min_allocation = minimum_allocation.unwrap_or(config.min_allocation);
    config.validate()?;
    let input = match (root, artifact) {
        (Some(path), None) if artifact_byte_limit.is_none() => Input::Source(path),
        (Some(_), None) => return Err("--max-psi-input-bytes requires --artifact".into()),
        (None, Some(path)) => Input::Artifact(path, artifact_byte_limit),
        _ => return Err("provide exactly one <root.omg> or --artifact <file>".into()),
    };
    Ok(Some(Request {
        input,
        target,
        config,
        view,
        wire,
        timings,
    }))
}
