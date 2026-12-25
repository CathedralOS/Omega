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
        type_name: Box::from("Optimizations"),
        fields: vec![
            (Box::from("human_report"), BuildTimeValue::Int(0)),
            (
                Box::from("selected"),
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
    if type_name.as_ref() != "Optimizations" {
        return Err(format!(
            "Build.optimizations has type `{type_name}` instead of `Optimizations`"
        ));
    }
    let Some((_, report_count)) = fields
        .iter()
        .find(|(field, _)| field.as_ref() == "human_report")
    else {
        return Err("Build.optimizations carries no `human_report` request counter".to_owned());
    };
    let BuildTimeValue::Int(report_count) = report_count else {
        return Err(format!(
            "Build.optimizations.human_report must be an integer counter, got {report_count:?}"
        ));
    };
    // Only human_report counts requests. Rule slots store the last override.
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
    let Some((_, slots)) = fields
        .iter()
        .find(|(field, _)| field.as_ref() == "selected")
    else {
        return Err("Build.optimizations carries no `selected` slot array".to_owned());
    };
    let BuildTimeValue::Array(slots) = slots else {
        return Err(format!(
            "Build.optimizations.selected must be an array of slots, got {slots:?}"
        ));
    };
    if slots.len() != Optimization::ALL.len() {
        return Err(format!(
            "Build.optimizations.selected has {} slots, expected {}",
            slots.len(),
            Optimization::ALL.len()
        ));
    }
    // Each catalog entry has exactly one slot. Compact enabled entries in place.
    let mut selected = Optimization::ALL;
    let mut selected_count = 0;
    for (optimization, value) in Optimization::ALL.into_iter().zip(slots) {
        let name = optimization.build_case_name();
        let BuildTimeValue::Int(state) = value else {
            return Err(format!(
                "Build.optimizations.selected state for `{name}` must be an integer, got {value:?}"
            ));
        };
        let enabled = match *state {
            0 => optimization.is_default_enabled(),
            1 => true,
            2 => false,
            invalid => {
                return Err(format!(
                    "Build.optimizations.selected state for `{name}` has invalid value {invalid}"
                ));
            }
        };
        if enabled {
            selected[selected_count] = optimization;
            selected_count += 1;
        }
    }
    let selections = OptimizationSelections::new(selected[..selected_count].iter().copied())
        .map_err(|error| error.to_string())?;
    Ok((selections, report))
}
