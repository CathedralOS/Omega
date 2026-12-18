// Support submodule for `arguments`: parses `omega source analyze` options without involving ordinary compilation requests.
use super::{Arguments, parse_byte_limit, positional, set_once, take_text, take_value};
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

pub(super) fn parse(arguments: &mut Arguments) -> Result<Option<Request>, String> {
    let mut config = Config {
        padding: false,
        sparse: false,
        allocations: false,
        ..Config::default()
    };
    let mut all = false;
    let mut target = None;
    let mut view = None;
    let mut wire = None;
    let mut timings = false;
    let mut root = None;
    let mut artifact = None;
    let mut limit = None;
    let mut seen = Vec::new();
    while let Some(argument) = arguments.next_argument() {
        let flag = argument.to_str().unwrap_or_default();
        if flag.starts_with("--") {
            if seen.iter().any(|prior| prior == flag) {
                return Err(format!("duplicate {flag}"));
            }
            seen.push(flag.to_owned());
        }
        match flag {
            "--help" | "-h" => return Ok(None),
            "--artifact" => artifact = Some(PathBuf::from(take_value(arguments, flag)?)),
            "--max-psi-input-bytes" => parse_byte_limit(arguments, flag, &mut limit)?,
            "--wire" => wire = Some(PathBuf::from(take_value(arguments, flag)?)),
            "--timings" => timings = true,
            "--target" => target = Some(take_text(arguments, flag)?),
            "--all" => all = true,
            "--padding" => config.padding = true,
            "--sparse-access" => config.sparse = true,
            "--allocations" => config.allocations = true,
            "--min-padding" => config.min_padding = number(arguments, flag)?,
            "--min-padding-percent" => config.min_padding_percent = number(arguments, flag)?,
            "--min-element-size" => config.min_element_size = number(arguments, flag)?,
            "--max-access-percent" => config.max_access_percent = number(arguments, flag)?,
            "--min-allocation" => config.min_allocation = number(arguments, flag)?,
            "--summary" | "--details" | "--finding" => set_once(&mut view, "report view", || {
                Ok(match flag {
                    "--summary" => View::Summary,
                    "--details" => View::Details,
                    _ => {
                        let index: usize = number(arguments, flag)?;
                        if index == 0 {
                            return Err("finding numbers start at 1".into());
                        }
                        View::Finding(index)
                    }
                })
            })?,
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
    } else if all {
        return Err("choose --all or individual rules".into());
    }
    config.validate()?;
    let input = match (root, artifact) {
        (Some(path), None) if limit.is_none() => Input::Source(path),
        (Some(_), None) => return Err("--max-psi-input-bytes requires --artifact".into()),
        (None, Some(path)) => Input::Artifact(path, limit),
        _ => return Err("provide exactly one <root.omg> or --artifact <file>".into()),
    };
    Ok(Some(Request {
        input,
        target,
        config,
        view: view.unwrap_or(View::Brief),
        wire,
        timings,
    }))
}
