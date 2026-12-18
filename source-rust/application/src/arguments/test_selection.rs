// Support submodule for `arguments`: parses repeatable `--group`, `--tag`, and `--exclude-tag` test selectors and gates them on test mode.

use super::{Arguments, option_value};
use compiler::TestSelection;

// Deduplicate selector names in first-seen order so repeated flags do not run
// or report the same filter twice.
pub(super) fn push(
    selection: &mut TestSelection,
    flag: &str,
    arguments: &mut Arguments,
) -> Result<(), String> {
    let value = option_value(arguments)
        .and_then(|value| value.into_string().ok())
        .filter(|value| !value.is_empty())
        .ok_or_else(|| format!("{flag} requires a nonempty UTF-8 name"))?;
    let names = match flag {
        "--group" => &mut selection.groups,
        "--tag" => &mut selection.tags,
        "--exclude-tag" => &mut selection.excluded_tags,
        _ => unreachable!("only registered test selectors reach this parser"),
    };
    if !names.contains(&value) {
        names.push(value);
    }
    Ok(())
}

pub(super) fn finish(
    selection: TestSelection,
    enabled: bool,
    required_mode: &str,
) -> Result<Option<TestSelection>, String> {
    if !enabled && !selection.is_empty() {
        return Err(format!(
            "--group, --tag, and --exclude-tag require {required_mode}"
        ));
    }
    Ok(enabled.then_some(selection))
}
