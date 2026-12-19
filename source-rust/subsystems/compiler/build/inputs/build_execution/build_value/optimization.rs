// Builds zero-initialized `Build.optimizations` slots and decodes `OptimizationSelections` plus report requests for `build_value`.
//
// Slot encoding in `Optimizations.selected`:
// - `0` = untouched (default: enabled iff `optimization.is_default_enabled()`)
// - `1` = explicitly enabled (`Optimizations::enable`)
// - `2` = explicitly disabled (`Optimizations::disable` / `Optimizations::disable_all`)

use build_model::values::BuildTimeValue;
use optimization_selections::{Optimization, OptimizationSelections};

pub(super) fn initial_value() -> BuildTimeValue {
    BuildTimeValue::Struct {
        type_name: "Optimizations".to_owned(),
        fields: vec![
            ("human_report".to_owned(), BuildTimeValue::Int(0)),
            (
                "selected".to_owned(),
                BuildTimeValue::Array(vec![BuildTimeValue::Int(0); Optimization::ALL.len()]),
            ),
        ],
    }
}

pub(super) fn extract(
    value: &BuildTimeValue,
) -> Result<
    (
        OptimizationSelections,
        crate::optimization_requests::OptimizationReportRequest,
    ),
    String,
> {
    let BuildTimeValue::Struct { type_name, fields } = value else {
        return Err("Build.optimizations is not an Optimizations value".to_owned());
    };
    if type_name != "Optimizations" {
        return Err(format!(
            "Build.optimizations has type `{type_name}` instead of `Optimizations`"
        ));
    }
    let Some((_, report_count)) = fields.iter().find(|(field, _)| field == "human_report") else {
        return Err("Build.optimizations carries no `human_report` request counter".to_owned());
    };
    let BuildTimeValue::Int(report_count) = report_count else {
        return Err(format!(
            "Build.optimizations.human_report must be an integer counter, got {report_count:?}"
        ));
    };
    // Counters are `0` (off) or `1` (on); `> 1` and `< 0` fail closed so
    // duplicate or malformed enablement in `build.omg` cannot silently stick.
    let report = match *report_count {
        0 => crate::optimization_requests::OptimizationReportRequest::Suppressed,
        1 => crate::optimization_requests::OptimizationReportRequest::EmitHumanText,
        count if count > 1 => {
            return Err("optimization human report is requested more than once".to_owned());
        }
        count => {
            return Err(format!(
                "Build.optimizations.human_report has invalid negative request count {count}"
            ));
        }
    };
    let Some((_, counters)) = fields.iter().find(|(field, _)| field == "selected") else {
        return Err("Build.optimizations carries no `selected` counter array".to_owned());
    };
    let BuildTimeValue::Array(counters) = counters else {
        return Err(format!(
            "Build.optimizations.selected must be an array of counters, got {counters:?}"
        ));
    };
    if counters.len() != Optimization::ALL.len() {
        return Err(format!(
            "Build.optimizations.selected has {} counters, expected {}",
            counters.len(),
            Optimization::ALL.len()
        ));
    }
    let mut selected = Vec::new();
    for (optimization, value) in Optimization::ALL.into_iter().zip(counters) {
        let name = optimization.build_case_name();
        let BuildTimeValue::Int(count) = value else {
            return Err(format!(
                "Build.optimizations.selected counter for `{name}` must be an integer, got {value:?}"
            ));
        };
        match *count {
            0 => {
                if optimization.is_default_enabled() {
                    selected.push(optimization);
                }
            }
            1 => selected.push(optimization),
            2 => {}
            count if count > 2 => {
                return Err(format!(
                    "Build.optimizations.selected state for `{name}` has invalid value {count}"
                ));
            }
            count => {
                return Err(format!(
                    "Build.optimizations.selected counter for `{name}` has invalid negative count {count}"
                ));
            }
        }
    }
    Ok((
        OptimizationSelections::new(selected).map_err(|error| error.to_string())?,
        report,
    ))
}
