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
    let selector_name = option_value(arguments)
        .and_then(|argument| argument.into_string().ok())
        .filter(|selector_name| !selector_name.is_empty())
        .ok_or_else(|| format!("{flag} requires a nonempty UTF-8 name"))?;
    let selector_names = match flag {
        "--group" => &mut selection.groups,
        "--tag" => &mut selection.tags,
        "--exclude-tag" => &mut selection.excluded_tags,
        _ => unreachable!("only registered test selectors reach this parser"),
    };
    if !selector_names.contains(&selector_name) {
        selector_names.push(selector_name);
    }
    Ok(())
}

pub(super) fn finish(
    selection: TestSelection,
    test_mode_enabled: bool,
    required_mode: &str,
) -> Result<Option<TestSelection>, String> {
    if !test_mode_enabled && !selection.is_empty() {
        return Err(format!(
            "--group, --tag, and --exclude-tag require {required_mode}"
        ));
    }
    Ok(test_mode_enabled.then_some(selection))
}
